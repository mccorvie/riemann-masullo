module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec5
public import RiemannMasullo.Ch03_IdelicZeta.Sec4

import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # Prescribing the two polar values with translated rational Gaussians -/

@[expose] public noncomputable section

namespace RiemannMasullo

open MeasureTheory NumberField Set
open scoped Classical NumberField.AdeleRing

set_option quotPrecheck false

local notation "RatTest" => SchwartzBruhat (Multiplicative 𝔸[ℚ])
local notation "zeroAdele" => Multiplicative.ofAdd (0 : 𝔸[ℚ])
local notation "cπ" => (Real.exp (-Real.pi) : ℂ)
local notation "thetaClass" => (LinearMap.ker (adelicThetaLinearMap ℚ)).mkQ

/-- Paper: Example 4.5.2.3, p. 234. Translate the real coordinate of the standard
rational adelic Gaussian by the center zero or one. -/
def ratShiftedAdelicGaussian (a : Fin 2) : RatTest :=
  letI := adeleGroupT2 ℚ
  letI := adeleGroupLocallyCompact ℚ
  schwartzBruhatTranslate (Multiplicative.ofAdd ((a.val, 0) : 𝔸[ℚ]))
    (adelicStandardGaussian (F := ℚ) 1)

/-- Paper: Example 4.5.2.3, p. 234. Each p-adic integer ring has mass one for
the local factor of the rational adelic self-dual additive measure. -/
theorem ratShiftedAdelicGaussian_padic_mass (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    finiteLocalAdditiveTamagawaMeasure ℚ v (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) = 1 := by
  have hd : differentIdeal ℤ (𝓞 ℚ) = 1 := by
    rw [Ideal.one_eq_top, ← Ideal.absNorm_eq_one_iff,
      NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ), NumberField.discr_rat]
    rfl
  have hv : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 ℚ)) = 0 := by
    rw [hd]
    exact multiplicity_eq_zero_of_not_dvd fun h ↦
      v.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h))
  rw [finiteLocalAdditiveTamagawaMeasure_integers, hv]
  simp

/-- Paper: Example 4.5.2.3, p. 234. The real factor is the shifted Gaussian and
the product of the finite integer indicators restricts to adeles integral at every prime. -/
theorem ratShiftedAdelicGaussian_apply (a : Fin 2) (x : 𝔸[ℚ]) :
    ratShiftedAdelicGaussian a (Multiplicative.ofAdd x) =
      (integralAdelesOutside ℚ ∅ : Set 𝔸[ℚ]).indicator
        (fun y ↦ (Real.exp (-Real.pi * (ratRealPart y - a.val) ^ 2) : ℂ)) x := by
  let t : 𝔸[ℚ] := (a.val, 0)
  have htranslate : ratShiftedAdelicGaussian a (Multiplicative.ofAdd x) =
      adelicStandardGaussian 1 (Multiplicative.ofAdd (x - t)) := by
    change adelicStandardGaussian 1 (Multiplicative.ofAdd (-t + x)) = _
    rw [add_comm (-t) x, ← sub_eq_add_neg]
  have hreal : ratRealPart (x - t) = ratRealPart x - a.val := by
    let e := InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
    change e (x.1 Rat.infinitePlace - (a.val : Rat.infinitePlace.Completion)) = _
    rw [map_sub, map_natCast]
    rfl
  have hfinite : (x - t).2 = x.2 := sub_zero _
  rw [htranslate, normalizedAdelicGaussian_apply, hfinite, Fintype.prod_unique,
    show (default : InfinitePlace ℚ) = Rat.infinitePlace from Subsingleton.elim _ _]
  simp only [infiniteStandardGaussian, infiniteStandardGaussianValue, Rat.isReal_infinitePlace,
    dite_true, InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
  split_ifs with hchar
  swap
  · exact (hchar rfl).elim
  rw [one_mul]
  change (Real.exp (-Real.pi * ratRealPart (x - t) ^ 2) : ℂ) * _ = _
  rw [hreal]
  let b (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : ℂ :=
    (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)).indicator (fun _ ↦ 1) (x.2 v)
  have hlocal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
      finiteStandardGaussian v (finitePlaceRestriction ℚ v (ideleClassNormTwist 1 0))
        (Multiplicative.ofAdd (x.2 v)) = b v := by
    have htriv (u : (v.adicCompletion ℚ)ˣ) :
        finitePlaceRestriction ℚ v (ideleClassNormTwist 1 0) u = 1 := by
      change (1 : ℂ) * _ ^ (0 : ℂ) = 1
      rw [Complex.cpow_zero, mul_one]
    rw [normalizedFiniteGaussian_apply, finiteLocalMultiplicativeTamagawaMeasure_integerUnits,
      ← finiteLocalAdditiveTamagawaMeasure_integers, ratShiftedAdelicGaussian_padic_mass]
    simp only [ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul, htriv, implies_true,
      ite_true, b]
  simp_rw [hlocal]
  by_cases hx : x ∈ integralAdelesOutside ℚ ∅
  · rw [indicator_of_mem hx, finprod_eq_one_of_forall_eq_one (fun v ↦
      indicator_of_mem ((mem_ratIntegralAdeles x).mp hx v) _), mul_one]
  · obtain ⟨v, hv⟩ := not_forall.mp (mt (mem_ratIntegralAdeles x).mpr hx)
    have hb : Function.HasFiniteMulSupport b := by
      apply Filter.eventually_cofinite.mp
      filter_upwards [x.2.property] with w hw
      exact indicator_of_mem hw _
    rw [indicator_of_notMem hx, finprod_eq_zero b v (indicator_of_notMem hv _) hb, mul_zero]

/-- Paper: Example 4.5.2.3, p. 234. Evaluation at the zero adele gives exp(−πa²). -/
theorem ratShiftedAdelicGaussian_zero (a : Fin 2) :
    ratShiftedAdelicGaussian a zeroAdele = (Real.exp (-Real.pi * (a.val : ℝ) ^ 2) : ℂ) := by
  have hzero : ratRealPart (0 : 𝔸[ℚ]) = 0 :=
    map_zero (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
  rw [ratShiftedAdelicGaussian_apply, indicator_of_mem (integralAdelesOutside ℚ ∅).zero_mem,
    hzero, zero_sub, neg_sq]

/-- Paper: Example 4.5.2.3, p. 234. Translation preserves the unit integral of the real Gaussian. -/
theorem ratShiftedAdelicGaussian_real_integral (a : Fin 2) :
    (∫ x : ℝ, Real.exp (-Real.pi * (x - a.val) ^ 2)) = 1 := by
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2)) (a.val : ℝ),
    integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]

open IsDedekindDomain InfinitePlace.Completion in
/-- Restricting to integral finite coordinates gives Lebesgue measure on the real coordinate. -/
private theorem ratShiftedAdelicGaussian_realPart_measurePreserving :
    @MeasurePreserving 𝔸[ℚ] ℝ (borel 𝔸[ℚ]) _ ratRealPart
      ((additiveTamagawaMeasure ℚ).restrict (integralAdelesOutside ℚ ∅ : Set 𝔸[ℚ])) volume := by
  let : MeasurableSpace 𝔸[ℚ] := borel _
  let : BorelSpace 𝔸[ℚ] := ⟨rfl⟩
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let (v : InfinitePlace ℚ) : MeasurableSpace v.Completion := borel _
  let (v : InfinitePlace ℚ) : BorelSpace v.Completion := ⟨rfl⟩
  let (v : InfinitePlace ℚ) : SecondCountableTopology v.Completion :=
    (isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let : MeasurableSpace (InfiniteAdeleRing ℚ) :=
    inferInstanceAs (MeasurableSpace ((v : InfinitePlace ℚ) → v.Completion))
  let : BorelSpace (InfiniteAdeleRing ℚ) :=
    inferInstanceAs (BorelSpace ((v : InfinitePlace ℚ) → v.Completion))
  let e := (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph.toMeasurableEquiv
  let t (y : InfiniteAdeleRing ℚ) : ℝ :=
    extensionEmbeddingOfIsReal Rat.isReal_infinitePlace (y Rat.infinitePlace)
  let μ := infiniteLocalAdditiveTamagawaMeasure ℚ
  have he : MeasurePreserving e (μ Rat.infinitePlace) volume := by
    refine ⟨e.measurable, ?_⟩
    change (infiniteLocalAdditiveTamagawaMeasure ℚ Rat.infinitePlace).map e = _
    rw [infiniteLocalAdditiveTamagawaMeasure, dite_eq_left Rat.isReal_infinitePlace]
    change (Measure.map e.symm volume).map e = _
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hπ : MeasurePreserving t (Measure.pi μ) volume := he.comp (measurePreserving_piUnique μ)
  have ht : Continuous t :=
    (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous.comp (continuous_apply _)
  have hm : Measurable ratRealPart := Continuous.measurable (α := 𝔸[ℚ]) (ht.comp continuous_fst)
  refine ⟨hm, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  have hset : ratRealPart ⁻¹' B ∩ (integralAdelesOutside ℚ ∅ : Set 𝔸[ℚ]) =
      {x : 𝔸[ℚ] | x.1 ∈ t ⁻¹' B ∧
        (∀ v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
          x.2 v.val ∈ (univ : Set (v.val.adicCompletion ℚ))) ∧ x ∈ integralAdelesOutside ℚ ∅} := by
    ext x
    simp [t, ratRealPart]
  rw [hset, additiveTamagawaMeasure_restrictedProduct ℚ ∅ _ (hπ.measurable hB) _
    (fun _ ↦ MeasurableSet.univ)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, ← finiteLocalAdditiveTamagawaMeasure_integers,
    ratShiftedAdelicGaussian_padic_mass, finprod_one, mul_one]
  exact hπ.measure_preimage hB.nullMeasurableSet

/-- Paper: Example 4.5.2.3, p. 234. Both adelic Gaussians have Fourier value one at zero. -/
theorem ratShiftedAdelicGaussian_fourier_zero (a : Fin 2) :
    adeleSchwartzFourier (ratShiftedAdelicGaussian a) zeroAdele = 1 := by
  let : MeasurableSpace 𝔸[ℚ] := borel _
  let : BorelSpace 𝔸[ℚ] := ⟨rfl⟩
  let g (x : ℝ) : ℂ := (Real.exp (-Real.pi * (x - a.val) ^ 2) : ℂ)
  have hg : AEStronglyMeasurable g volume := by
    apply Continuous.aestronglyMeasurable
    dsimp only [g]
    fun_prop
  have hmp := ratShiftedAdelicGaussian_realPart_measurePreserving
  rw [(adeleSchwartzFourier_apply_zero (ratShiftedAdelicGaussian a)).2]
  simp_rw [ratShiftedAdelicGaussian_apply]
  rw [integral_indicator (isOpen_integralAdelesOutside ℚ ∅).measurableSet]
  change (∫ x, g (ratRealPart x) ∂_) = 1
  rw [← integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]
  simp only [g, integral_complex_ofReal, ratShiftedAdelicGaussian_real_integral, Complex.ofReal_one]

local notation "f₀" => ratShiftedAdelicGaussian 0
local notation "f₁" => ratShiftedAdelicGaussian 1

private theorem ratShiftedAdelicGaussian_integral (a : Fin 2) :
    (∫ x : 𝔸[ℚ], ratShiftedAdelicGaussian a (Multiplicative.ofAdd x) ∂additiveTamagawaMeasure ℚ) =
      1 :=
  (adeleSchwartzFourier_apply_zero (ratShiftedAdelicGaussian a)).2.symm.trans
    (ratShiftedAdelicGaussian_fourier_zero a)

/-- Paper: Example 4.5.2.3, p. 234. The difference of the Gaussians has additive integral zero. -/
theorem ratShiftedAdelicGaussian_sub_integral :
    (∫ x : 𝔸[ℚ], (f₀ - f₁) (Multiplicative.ofAdd x) ∂additiveTamagawaMeasure ℚ) = 0 := by
  change (∫ x : 𝔸[ℚ], f₀ (Multiplicative.ofAdd x) - f₁ (Multiplicative.ofAdd x)
    ∂additiveTamagawaMeasure ℚ) = 0
  rw [integral_sub (adeleSchwartzFourier_apply_zero f₀).1 (adeleSchwartzFourier_apply_zero f₁).1,
    ratShiftedAdelicGaussian_integral, ratShiftedAdelicGaussian_integral, sub_self]

/-- Paper: Example 4.5.2.3, p. 234. At zero the difference has value 1 − exp(−π). -/
theorem ratShiftedAdelicGaussian_sub_zero :
    (f₀ - f₁) zeroAdele = 1 - cπ := by
  change f₀ zeroAdele - f₁ zeroAdele = _
  rw [ratShiftedAdelicGaussian_zero 0, ratShiftedAdelicGaussian_zero 1]
  norm_num [Fin.val_one]

/-- Paper: Example 4.5.2.3, p. 234. Subtracting exp(−π) times the centered Gaussian
from the shifted one gives value zero at the origin. -/
theorem ratShiftedAdelicGaussian_sub_smul_zero :
    (f₁ - cπ • f₀) zeroAdele = 0 := by
  change f₁ zeroAdele - cπ * f₀ zeroAdele = _
  rw [ratShiftedAdelicGaussian_zero 0, ratShiftedAdelicGaussian_zero 1]
  norm_num [Fin.val_one]

/-- Paper: Example 4.5.2.3, p. 234. The combination vanishing at the origin has
additive integral 1 − exp(−π). -/
theorem ratShiftedAdelicGaussian_sub_smul_integral :
    (∫ x : 𝔸[ℚ], (f₁ - cπ • f₀) (Multiplicative.ofAdd x) ∂additiveTamagawaMeasure ℚ) =
      1 - cπ := by
  change (∫ x : 𝔸[ℚ], f₁ (Multiplicative.ofAdd x) - cπ * f₀ (Multiplicative.ofAdd x)
    ∂additiveTamagawaMeasure ℚ) = _
  rw [integral_sub (adeleSchwartzFourier_apply_zero f₁).1
    ((adeleSchwartzFourier_apply_zero f₀).1.const_mul cπ), integral_const_mul,
    ratShiftedAdelicGaussian_integral, ratShiftedAdelicGaussian_integral, mul_one]

/-- Paper: Example 4.5.2.3, p. 234. The common normalization scalar is nonzero. -/
theorem ratShiftedAdelicGaussian_normalization_ne_zero : 1 - cπ ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have hlt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos)
  exact hlt.ne' (Complex.ofReal_injective (Complex.ofReal_one.trans h))

private theorem ratThetaPolarValues_smul_mk (c : ℂ) (f : RatTest) :
    globalThetaPolarValues (F := ℚ) (thetaClass (c • f)) =
      (c * f zeroAdele,
        c * ∫ x : 𝔸[ℚ], f (Multiplicative.ofAdd x) ∂additiveTamagawaMeasure ℚ) := by
  change globalThetaPolarValues (F := ℚ)
    ((LinearMap.ker (adelicThetaLinearMap ℚ)).mkQL (c • f)) = _
  rw [globalThetaPolarValues_mk, (adeleSchwartzFourier_apply_zero (c • f)).2]
  change (c * f zeroAdele, ∫ x : 𝔸[ℚ], c * f (Multiplicative.ofAdd x)
    ∂additiveTamagawaMeasure ℚ) = _
  rw [integral_const_mul]

/-- Paper: Example 4.5.2.3, p. 234. The normalized difference pairs to (1, 0)
under the two descended functionals. -/
theorem ratShiftedAdelicGaussian_sub_thetaPolarValues :
    globalThetaPolarValues (F := ℚ) (thetaClass ((1 - cπ)⁻¹ • (f₀ - f₁))) = (1, 0) := by
  rw [ratThetaPolarValues_smul_mk, ratShiftedAdelicGaussian_sub_zero,
    ratShiftedAdelicGaussian_sub_integral, inv_mul_cancel₀ ratShiftedAdelicGaussian_normalization_ne_zero,
    mul_zero]

/-- Paper: Example 4.5.2.3, p. 234. The normalized combination vanishing at the
origin pairs to (0, 1) under the two descended functionals. -/
theorem ratShiftedAdelicGaussian_sub_smul_thetaPolarValues :
    globalThetaPolarValues (F := ℚ) (thetaClass ((1 - cπ)⁻¹ • (f₁ - cπ • f₀))) = (0, 1) := by
  rw [ratThetaPolarValues_smul_mk, ratShiftedAdelicGaussian_sub_smul_zero,
    ratShiftedAdelicGaussian_sub_smul_integral, inv_mul_cancel₀ ratShiftedAdelicGaussian_normalization_ne_zero,
    mul_zero]

end RiemannMasullo
