module

public import RiemannMasullo.Ch10_HardySobolev.Sec2

/-! # The normalization of Haar measure on rational idele classes -/

public section

open NumberField Set

namespace RiemannMasullo

/-- Paper: Remark 10.2.0.1, p. 556. The Tamagawa measure of the whole group
of norm-one rational idele classes is one. -/
theorem normOneIdeleClassTamagawaMeasure_rat_univ :
    normOneIdeleClassTamagawaMeasure ℚ univ = 1 := by
  have hdegree : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hreg : NumberField.Units.regulator ℚ = 1 := by
    let : IsEmpty {w : InfinitePlace ℚ // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} :=
      ⟨fun w ↦ w.property (Subsingleton.elim _ _)⟩
    rw [NumberField.Units.regulator_eq_det']
    simp only [Matrix.det_isEmpty, abs_one]
  have htorsion : NumberField.Units.torsionOrder ℚ = 2 :=
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (hdegree ▸ (by decide : Odd 1))
  rw [normOneIdeleClassTamagawaMeasure_volume,
    InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hdegree,
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hdegree,
    Rat.classNumber_eq, hreg, discr_rat, htorsion]
  norm_num

attribute [local instance] instT2ClassSec2 instLocallyCompactClassSec2 instMeasurableClassSec2
  instBorelClassSec2 idele_secondCountable

/-- Paper: Remark 10.2.0.1, p. 556. On the rational idele class group the
Tamagawa measure equals the canonical Haar measure for the idele class norm. -/
theorem ideleClassTamagawaMeasure_rat_eq_canonical :
    ideleClassTamagawaMeasure ℚ = canonicalModulatedHaar (continuousIdeleClassNorm ℚ)
      ⟨isProperMap_ideleClassNorm ℚ, ideleClassNorm_ne_one (F := ℚ)⟩ := by
  rw [ideleClassTamagawaMeasure_eq_smul_canonical, normOneIdeleClassTamagawaMeasure_rat_univ,
    one_smul]

end RiemannMasullo
