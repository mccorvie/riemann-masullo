module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_StageTrace_PositiveBox
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Synthesis

/-! # Orbital jet coordinates in every positive Fourier box

Translation by the S-idèle relating the boxes acts separately on the jet block at
each ordinate. The action and its inverse preserve the entire smooth packet of jet
coordinates. This allows wide-box synthesis to realize the same data in any positive box.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "cl(" g ")" => (QuotientGroup.mk (g : I𝔽) : C𝔽)
local notation "PW(" S ", " X ")" => primaryDivisorialAbsolutePWTests (F := F) S X
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ x, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val x *
    spectralZeroJet χ 0 t k x ∂μ𝔽

private theorem unitTranslate_zFunction (χ : PontryaginDual C𝔽) (g : I𝔽) (f : P₀) (w : ℂ) :
    globalIdelicZFunction (adelePolarUnitTranslate g f).val (ideleClassNormTwist χ w) =
      (χ cl(g) : ℂ) * (Complex.exp ((L cl(g) : ℂ) * w) *
        globalIdelicZFunction f.val (ideleClassNormTwist χ w)) := by
  obtain ⟨hf0, hf1⟩ := (mem_adelePolarSubspace f.val).mp f.property
  obtain ⟨hg0, hg1⟩ := (mem_adelePolarSubspace _).mp (adelePolarUnitTranslate g f).property
  rw [← globalThetaMellinIntegral_eq_continuation_of_vanishing _ hg0 hg1,
    ← globalThetaMellinIntegral_eq_continuation_of_vanishing _ hf0 hf1]
  let tw := ideleClassNormTwist χ w
  have hθ (x : C𝔽) : adelicTheta (adelePolarUnitTranslate g f).val x =
      adelicTheta f.val (cl(g)⁻¹ * x) := by
    rw [adelePolarUnitTranslate_val, adelicTheta_unitTranslate]
  have hw : tw cl(g) = (χ cl(g) : ℂ) * Complex.exp ((L cl(g) : ℂ) * w) := by
    let r : ℝ := ((ideleClassNorm F cl(g)).val : ℝ≥0)
    have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F cl(g)))
    change (χ cl(g) : ℂ) * (r : ℂ) ^ w = _ * Complex.exp ((Real.log r : ℂ) * w)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.ofReal_log hr.le]
  change (∫ x, adelicTheta (adelePolarUnitTranslate g f).val x * tw x ∂μ𝔽) =
    _ * (_ * ∫ x, adelicTheta f.val x * tw x ∂μ𝔽)
  simp only [hθ]
  rw [← mul_assoc, ← hw, ← integral_const_mul,
    ← integral_mul_left_eq_self (μ := μ𝔽) (fun x ↦ adelicTheta f.val (cl(g)⁻¹ * x) * tw x) cl(g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [inv_mul_cancel_left, map_mul]
  ring

/-- Paper: (10.2.1.5), p. 440, and (11.3.1.3), p. 494. Translation by an arbitrary idèle
acts on the undepleted orbital jets at each ordinate by the binomial translation matrix
times its character and norm phase. Each row uses only lower and equal orders at that ordinate.
Reconstruction: the theta Mellin integral gains the norm twist evaluated at the idèle.
Differentiate this identity along the norm twists. -/
theorem orbitalJet_adelePolarUnitTranslate (χ : PontryaginDual C𝔽) (g : I𝔽) (f : P₀)
    (t : ℝ) (k : ℕ) :
    jet(χ, t, k, adelePolarUnitTranslate g f) =
      ((χ cl(g) : ℂ) * Complex.exp ((L cl(g) : ℂ) * ((t : ℂ) * Complex.I))) *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * (L cl(g) : ℂ) ^ (k - i) *
          jet(χ, t, i, f) := by
  obtain ⟨c, -, hc⟩ := homogeneousTheta_orbitalJet_eq_iteratedDeriv χ
  let Z := fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w)
  have hZd : ContDiff ℂ ⊤ Z := (globalIdelicZFunction_entire_of_vanishing f.val f.property χ).contDiff
  have hZ := funext (unitTranslate_zFunction χ g f)
  rw [hc, hZ]
  simp only [hc, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_fun_mul (by fun_prop) (hZd.of_le le_top).contDiffAt]
  simp only [iteratedDeriv_cexp_const_mul, Z]
  rw [← Finset.sum_range_reflect, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show k + 1 - 1 - i = k - i by omega, Nat.choose_symm hik, Nat.sub_sub_self hik]
  ring

private theorem adelePolarUnitTranslate_inverse (g : I𝔽) (f : P₀) :
    adelePolarUnitTranslate g (adelePolarUnitTranslate g⁻¹ f) = f := by
  apply Subtype.ext
  rw [adelePolarUnitTranslate_val, adelePolarUnitTranslate_val]
  ext x
  change f.val (Multiplicative.ofAdd ((↑(g⁻¹)⁻¹ : AdeleRing (𝓞 F) F) *
    ((↑g⁻¹ : AdeleRing (𝓞 F) F) * Multiplicative.toAdd x))) = f.val x
  simp only [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
  rfl

private theorem orbitalJet_congr_unitTranslate (χ : PontryaginDual C𝔽) (P : Finset V)
    (d : ℝ) (g : I𝔽) {f h : P₀}
    (he : ∀ j : OrbitalJetIndex χ P d, jet(χ, j.val.1, j.val.2, f) = jet(χ, j.val.1, j.val.2, h))
    (j : OrbitalJetIndex χ P d) :
    jet(χ, j.val.1, j.val.2, adelePolarUnitTranslate g f) =
      jet(χ, j.val.1, j.val.2, adelePolarUnitTranslate g h) := by
  rw [orbitalJet_adelePolarUnitTranslate, orbitalJet_adelePolarUnitTranslate]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact congrArg (_ * ·) (he ⟨(j.val.1, i), lt_of_le_of_lt hij j.property⟩)

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. In every positive Fourier box the original
undepleted orbital jet map has precisely the rapidly decreasing packet sequences as its image.
This includes all orders below the multiplicity at each ordinate, with a bound uniform in order.
Reconstruction: realize the sequence in a wide box, synthesize the jets of its inverse
translate in the same box, then translate this second representative into the prescribed box.
The triangular action preserves equality of every complete jet block. -/
theorem primaryDivisorialAbsolutePW_realizes_orbitalJets_iff (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d X : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) (hX : 0 < X)
    (c : OrbitalJetIndex χ above(p) d → ℂ) :
    (∃ f ∈ PW(S, X), ∀ j : OrbitalJetIndex χ above(p) d, jet(χ, j.val.1, j.val.2, f) = c j) ↔
      ∀ M : ℕ, ∃ C : ℝ, ∀ j : OrbitalJetIndex χ above(p) d, (1 + |j.val.1|) ^ M * ‖c j‖ ≤ C := by
  have hexp := primaryDivisorialAbsolutePW_packetExpansion S hPic χ hω p hpS hχ hcard
  obtain ⟨_, _, _, _, _, hdecay, -⟩ := hexp
  constructor
  · rintro ⟨f, -, hf⟩ M
    obtain ⟨C, hC⟩ := hdecay f M
    exact ⟨C, fun j ↦ hf j ▸ hC j⟩
  · intro hc
    have hsynth := primaryDivisorialAbsolutePW_orbitalSynthesis S hPic χ hω p hpS hχ hcard
    obtain ⟨Y, hY, _, _, _, hsynth⟩ := hsynth
    obtain ⟨f, -, hf, -⟩ := hsynth c hc
    obtain ⟨a, ha⟩ := exists_sLocalPWBox_dilation (F := F) (S := S) hX hY
    let g := sIdeleInsertion F S a
    let b := adelePolarUnitTranslate g⁻¹ f
    have hpre := hsynth (fun j ↦ jet(χ, j.val.1, j.val.2, b)) (hdecay b)
    obtain ⟨h, hh, hjet, -⟩ := hpre
    refine ⟨adelePolarUnitTranslate g h, adelePolarUnitTranslate_mem_absolutePWTests S a ha hh, fun j ↦ ?_⟩
    have he := orbitalJet_congr_unitTranslate χ above(p) d g hjet j
    rw [show adelePolarUnitTranslate g b = f from adelePolarUnitTranslate_inverse g f] at he
    exact he.trans (hf j)

end RiemannMasullo
