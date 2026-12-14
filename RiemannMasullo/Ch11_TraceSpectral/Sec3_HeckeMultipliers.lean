module

public import RiemannMasullo.AppB_AnalyticNT.Sec4b
public import RiemannMasullo.Ch05_LocalGlobal.Sec3
public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec5
public import RiemannMasullo.Ch11_TraceSpectral.Sec2
import RiemannMasullo.Ch03_IdelicZeta.Sec2
import RiemannMasullo.AppB_AnalyticNT.Sec1
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.Deligne
import RiemannMasullo.ForMathlib.Analysis.Meromorphic.VerticalStripZeros
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.GroupTheory.FiniteAbelian.Basic
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units

/-! # Hecke multipliers at a fixed level
The proof on p. 599 uses the pole-cleared finite Euler product and the free lattice of
characters of the level quotient. Sec3_TraceClass also uses estimates for normalized
completed products on wider symmetric contours. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal NumberField.AdeleRing Topology ComplexConjugate

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "halfPlane" => Complex.re ⁻¹' Set.Ioi (1 : ℝ)

section GammaFactors

/-- The local archimedean gamma factor: `Γ_ℝ` at a real place and `Γ_ℂ / 2` at a complex
place. This decomposition of the gamma factor into a local factor and a shift follows the local
`G` and `c` in the proof of the private `archNuclearity_trace_gammaOrder` of
`Ch08_SchauderBasesZeta/Sec5`. -/
private def uniformLocalGamma (v : InfinitePlace F) (z : ℂ) : ℂ :=
  open Classical in if v.IsReal then Complex.Gammaℝ z else Complex.Gammaℂ z / 2

/-- The shift of the local gamma factor of a unitary character: the imaginary radial exponent
plus the sign parity at a real place, or plus half the absolute angular weight at a complex
place. -/
private def uniformGammaShift (χ : PontryaginDual C𝔽) (v : InfinitePlace F) : ℂ :=
  open Classical in
  if hv : v.IsReal then
    (realHeckeCharacter_parameters χ v hv).exists.choose.1 +
      ((realHeckeCharacter_parameters χ v hv).exists.choose.2.val : ℂ)
  else
    (complexHeckeCharacter_parameters χ v
        (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose.1 +
      ((complexHeckeCharacter_parameters χ v
        (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose.2.natAbs : ℂ) / 2

/-- The gamma factor is the product of the local factors at the shifted arguments. -/
private theorem heckeGammaFactor_eq_prod_uniformLocalGamma (χ : PontryaginDual C𝔽) (s : ℂ) :
    heckeGammaFactor χ s =
      ∏ v : InfinitePlace F, uniformLocalGamma v (s + uniformGammaShift χ v) := by
  classical
  unfold heckeGammaFactor
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp only [uniformLocalGamma, uniformGammaShift, dite_eq_left hv, ite_eq_left hv, add_assoc]
  · simp only [uniformLocalGamma, uniformGammaShift, dite_eq_right hv, ite_eq_right hv, add_assoc]

/-- Taking the inverse character inverts its restriction to an archimedean completion. This is
the private `infinitePlaceRestriction_inv_twist_zero` of `AppB_AnalyticNT/Sec1` (also the
private `infinitePlaceRestriction_inverse` of `Ch03_IdelicZeta/Sec2`), copied because it is
private. -/
private theorem uniform_infinitePlaceRestriction_inv (χ : PontryaginDual C𝔽)
    (v : InfinitePlace F) (x : v.Completionˣ) :
    infinitePlaceRestriction F v (ideleClassNormTwist χ⁻¹ 0) x =
      (infinitePlaceRestriction F v (ideleClassNormTwist χ 0) x)⁻¹ := by
  let g := IdeleClassGroup.ofCompletion (𝓞 F) F v x
  change ((χ⁻¹ g : Circle) : ℂ) * _ ^ (0 : ℂ) = ((χ g : ℂ) * _ ^ (0 : ℂ))⁻¹
  simp only [Complex.cpow_zero, mul_one]
  rfl

/-- Inversion negates the radial exponent at a real place and keeps the sign parity. This is
the private `realHeckeCharacter_parameters_inv` of `AppB_AnalyticNT/Sec1` (also the private
`realHecke_inverse_parameters` of `Ch03_IdelicZeta/Sec2`), copied because it is private. -/
private theorem uniform_realParameters_inv (χ : PontryaginDual C𝔽) (v : InfinitePlace F)
    (hv : v.IsReal) :
    (realHeckeCharacter_parameters χ⁻¹ v hv).exists.choose =
      (-(realHeckeCharacter_parameters χ v hv).exists.choose.1,
        (realHeckeCharacter_parameters χ v hv).exists.choose.2) := by
  have ha := (realHeckeCharacter_parameters χ v hv).exists.choose_spec
  apply (realHeckeCharacter_parameters χ⁻¹ v hv).unique
    (realHeckeCharacter_parameters χ⁻¹ v hv).exists.choose_spec
  refine ⟨by simpa using ha.1, fun x ↦ ?_⟩
  dsimp only
  rw [uniform_infinitePlaceRestriction_inv, ha.2 x, mul_inv, Complex.cpow_neg]
  congr 1
  rw [← inv_pow]
  split <;> simp

/-- Inversion negates the radial exponent and the angular weight at a complex place. This is
the private `complexHeckeCharacter_parameters_inv` of `AppB_AnalyticNT/Sec1` (also the private
`complexHecke_inverse_parameters` of `Ch03_IdelicZeta/Sec2`), copied because it is private. -/
private theorem uniform_complexParameters_inv (χ : PontryaginDual C𝔽) (v : InfinitePlace F)
    (hv : v.IsComplex) :
    (complexHeckeCharacter_parameters χ⁻¹ v hv).exists.choose =
      (-(complexHeckeCharacter_parameters χ v hv).exists.choose.1,
        -(complexHeckeCharacter_parameters χ v hv).exists.choose.2) := by
  have ha := (complexHeckeCharacter_parameters χ v hv).exists.choose_spec
  apply (complexHeckeCharacter_parameters χ⁻¹ v hv).unique
    (complexHeckeCharacter_parameters χ⁻¹ v hv).exists.choose_spec
  refine ⟨by simpa using ha.1, fun x ↦ ?_⟩
  dsimp only
  rw [uniform_infinitePlaceRestriction_inv, ha.2 x, mul_inv, Complex.cpow_neg, zpow_neg]

/-- The gamma shifts of the inverse character are the complex conjugates. -/
private theorem uniformGammaShift_inv (χ : PontryaginDual C𝔽) (v : InfinitePlace F) :
    uniformGammaShift χ⁻¹ v = conj (uniformGammaShift χ v) := by
  classical
  have hconj {a : ℂ} (ha : a.re = 0) : conj a = -a := by
    apply Complex.ext <;> simp [ha]
  by_cases hv : v.IsReal
  · have ha := (realHeckeCharacter_parameters χ v hv).exists.choose_spec.1
    simp only [uniformGammaShift, dite_eq_left hv, uniform_realParameters_inv, map_add,
      hconj ha, Complex.conj_natCast]
  · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have ha := (complexHeckeCharacter_parameters χ v hv').exists.choose_spec.1
    simp only [uniformGammaShift, dite_eq_right hv, uniform_complexParameters_inv, map_add,
      hconj ha, Int.natAbs_neg, map_div₀, Complex.conj_natCast, map_ofNat]

/-- The gamma shifts have nonnegative real part. -/
private theorem uniformGammaShift_re_nonneg (χ : PontryaginDual C𝔽) (v : InfinitePlace F) :
    0 ≤ (uniformGammaShift χ v).re := by
  classical
  by_cases hv : v.IsReal
  · have ha := (realHeckeCharacter_parameters χ v hv).exists.choose_spec.1
    simp only [uniformGammaShift, dite_eq_left hv, Complex.add_re, ha, Complex.natCast_re,
      zero_add]
    positivity
  · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have ha := (complexHeckeCharacter_parameters χ v hv').exists.choose_spec.1
    simp only [uniformGammaShift, dite_eq_right hv, Complex.add_re, ha, zero_add,
      Complex.div_ofNat_re, Complex.natCast_re]
    positivity

open Classical in
/-- A bound for the archimedean parameters of a character bounds its gamma shifts. -/
private theorem norm_uniformGammaShift_le (χ : PontryaginDual C𝔽) {X : ℝ} (hX : 1 ≤ X)
    (harch : ∀ w : InfinitePlace F, if hw : w.IsReal then
        ‖(realHeckeCharacter_parameters χ w hw).exists.choose.1‖ ≤ X
      else
        let p := (complexHeckeCharacter_parameters χ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
        ‖p.1‖ ≤ X ∧ (p.2.natAbs : ℝ) ≤ X)
    (v : InfinitePlace F) : ‖uniformGammaShift χ v‖ ≤ 2 * X := by
  classical
  by_cases hv : v.IsReal
  · have h : ‖(realHeckeCharacter_parameters χ v hv).exists.choose.1‖ ≤ X := by
      simpa only [dite_eq_left hv] using harch v
    have hj : ((realHeckeCharacter_parameters χ v hv).exists.choose.2.val : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (realHeckeCharacter_parameters χ v hv).exists.choose.2.isLt
    simp only [uniformGammaShift, dite_eq_left hv]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    linarith
  · have h : ‖(complexHeckeCharacter_parameters χ v
          (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose.1‖ ≤ X ∧
        ((complexHeckeCharacter_parameters χ v
          (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose.2.natAbs : ℝ) ≤ X := by
      simpa only [dite_eq_right hv] using harch v
    simp only [uniformGammaShift, dite_eq_right hv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    linarith [h.1, h.2]

/-- Conjugating the argument conjugates the local gamma factor. -/
private theorem norm_uniformLocalGamma_conj (v : InfinitePlace F) (z : ℂ) :
    ‖uniformLocalGamma v (conj z)‖ = ‖uniformLocalGamma v z‖ := by
  classical
  unfold uniformLocalGamma
  split_ifs
  · rw [Complex.Gammaℝ_conj, Complex.norm_conj]
  · rw [Complex.Gammaℂ_conj, norm_div, norm_div, Complex.norm_conj]

/-- The polynomial that relates a local gamma factor to its shift by `2m`: `m` factors
`(z + 2j) / (2π)` at a real place and `2m` factors `(z + j) / (2π)` at a complex place. -/
private def uniformShiftPoly (v : InfinitePlace F) (m : ℕ) (z : ℂ) : ℂ :=
  open Classical in
  if v.IsReal then ∏ j ∈ Finset.range m, ((z + ((2 : ℝ) : ℂ) * j) / (2 * Real.pi))
  else ∏ j ∈ Finset.range (2 * m), ((z + ((1 : ℝ) : ℂ) * j) / (2 * Real.pi))

/-- The reciprocal of a local gamma factor is the reciprocal of its shift by `2m` times the
shift polynomial, at every point. -/
private theorem inv_uniformLocalGamma_eq (v : InfinitePlace F) (m : ℕ) (z : ℂ) :
    (uniformLocalGamma v z)⁻¹ =
      (uniformLocalGamma v (z + 2 * m))⁻¹ * uniformShiftPoly v m z := by
  classical
  unfold uniformLocalGamma uniformShiftPoly
  split_ifs
  · simpa only [Complex.ofReal_ofNat] using inv_Gammaℝ_eq_inv_Gammaℝ_add_mul_prod z m
  · have h := inv_Gammaℂ_eq_inv_Gammaℂ_add_mul_prod z (2 * m)
    simp only [Complex.ofReal_one, one_mul]
    rw [div_eq_mul_inv, mul_inv, h, div_eq_mul_inv, mul_inv]
    push_cast
    ring

/-- The shift polynomial is bounded by a power of the norm of its argument. -/
private theorem norm_uniformShiftPoly_le (v : InfinitePlace F) (m : ℕ) (z : ℂ) :
    ‖uniformShiftPoly v m z‖ ≤ (‖z‖ + 2 * m) ^ (2 * m) := by
  classical
  unfold uniformShiftPoly
  split_ifs
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h1 : (1 : ℝ) ≤ ‖z‖ + 2 * m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith [norm_nonneg z]
      exact (norm_prod_add_mul_div_two_pi_le z (by norm_num : (0 : ℝ) ≤ 2) m).trans
        (pow_le_pow_right₀ h1 (by omega))
  · have h := norm_prod_add_mul_div_two_pi_le z (by norm_num : (0 : ℝ) ≤ 1) (2 * m)
    simpa only [one_mul, Nat.cast_mul, Nat.cast_ofNat] using h

/-- To the right of the line `Re z = 1` the shift polynomial is bounded below by a constant. -/
private theorem le_norm_uniformShiftPoly (v : InfinitePlace F) (m : ℕ) {z : ℂ}
    (hz : 1 ≤ z.re) : (1 / (2 * Real.pi)) ^ (2 * m) ≤ ‖uniformShiftPoly v m z‖ := by
  classical
  have h0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have h1 : 1 / (2 * Real.pi) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  unfold uniformShiftPoly
  split_ifs
  · exact (pow_le_pow_of_le_one h0 h1 (by omega)).trans
      (pow_le_norm_prod_add_mul_div_two_pi (by norm_num : (0 : ℝ) ≤ 2) zero_le_one hz m)
  · exact pow_le_norm_prod_add_mul_div_two_pi (by norm_num : (0 : ℝ) ≤ 1) zero_le_one hz (2 * m)

/-- At height at least one the shift polynomial is bounded below by a constant. -/
private theorem le_norm_uniformShiftPoly_of_im (v : InfinitePlace F) (m : ℕ) {z : ℂ}
    (hz : 1 ≤ |z.im|) : (1 / (2 * Real.pi)) ^ (2 * m) ≤ ‖uniformShiftPoly v m z‖ := by
  classical
  have h0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have h1 : 1 / (2 * Real.pi) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  unfold uniformShiftPoly
  split_ifs
  · exact (pow_le_pow_of_le_one h0 h1 (by omega)).trans
      (pow_le_norm_prod_add_mul_div_two_pi_of_im (c := 2) zero_le_one hz m)
  · exact pow_le_norm_prod_add_mul_div_two_pi_of_im (c := 1) zero_le_one hz (2 * m)

/-- The product over the archimedean places of the shift polynomials of a character. -/
private def uniformShiftProd (χ : PontryaginDual C𝔽) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ v : InfinitePlace F, uniformShiftPoly v m (s + uniformGammaShift χ v)

/-- The reciprocal of the gamma factor is the reciprocal of its shift by `2m` times the product
of the shift polynomials, at every point. -/
private theorem inv_heckeGammaFactor_eq (χ : PontryaginDual C𝔽) (m : ℕ) (s : ℂ) :
    (heckeGammaFactor χ s)⁻¹ = (heckeGammaFactor χ (s + 2 * m))⁻¹ * uniformShiftProd χ m s := by
  rw [heckeGammaFactor_eq_prod_uniformLocalGamma, heckeGammaFactor_eq_prod_uniformLocalGamma,
    ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, uniformShiftProd,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [inv_uniformLocalGamma_eq v m, add_right_comm]

/-- On the right half-plane the quotient of the gamma factor by its shift is the reciprocal of
the product of the shift polynomials. -/
private theorem heckeGammaFactor_mul_inv_shift (χ : PontryaginDual C𝔽) (m : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    heckeGammaFactor χ s * (heckeGammaFactor χ (s + 2 * m))⁻¹ = (uniformShiftProd χ m s)⁻¹ := by
  have hγ := heckeGammaFactor_ne_zero_of_re_pos χ hs
  have h := inv_heckeGammaFactor_eq χ m s
  have h1 : heckeGammaFactor χ s * (heckeGammaFactor χ (s + 2 * m))⁻¹ * uniformShiftProd χ m s =
      1 := by
    rw [mul_assoc, ← h, mul_inv_cancel₀ hγ]
  exact eq_inv_of_mul_eq_one_left h1

/-- The product of the shift polynomials is bounded by a power of `‖s‖` plus a bound for the
gamma shifts. -/
private theorem norm_uniformShiftProd_le (χ : PontryaginDual C𝔽) (m : ℕ) (s : ℂ) {Y : ℝ}
    (hY : ∀ v, ‖uniformGammaShift χ v‖ ≤ Y) :
    ‖uniformShiftProd χ m s‖ ≤
      ((‖s‖ + Y + 2 * m) ^ (2 * m)) ^ Fintype.card (InfinitePlace F) := by
  rw [uniformShiftProd, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
  refine (norm_uniformShiftPoly_le v m _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith [norm_add_le s (uniformGammaShift χ v), hY v]

/-- To the right of the line `Re s = 1` the product of the shift polynomials is bounded below
by a constant. -/
private theorem le_norm_uniformShiftProd (χ : PontryaginDual C𝔽) (m : ℕ) {s : ℂ}
    (hs : 1 ≤ s.re) :
    ((1 / (2 * Real.pi)) ^ (2 * m)) ^ Fintype.card (InfinitePlace F) ≤
      ‖uniformShiftProd χ m s‖ := by
  rw [uniformShiftProd, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ ?_
  refine le_norm_uniformShiftPoly v m ?_
  rw [Complex.add_re]
  linarith [uniformGammaShift_re_nonneg χ v]

/-- Conjugating the argument and inverting the character preserves the norm of the gamma
factor. This is the statement of the private `norm_heckeGammaFactor_inv_conj` of
`AppB_AnalyticNT/Sec1`, proved again here because that lemma is private. -/
private theorem norm_heckeGammaFactor_inv_conj_uniform (χ : PontryaginDual C𝔽) (s : ℂ) :
    ‖heckeGammaFactor χ⁻¹ (conj s)‖ = ‖heckeGammaFactor χ s‖ := by
  rw [heckeGammaFactor_eq_prod_uniformLocalGamma, heckeGammaFactor_eq_prod_uniformLocalGamma,
    norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [uniformGammaShift_inv, ← map_add, norm_uniformLocalGamma_conj]

/-- Reflection of the argument of the gamma factor of the inverse character is, in norm, a real
translation of the argument of the gamma factor of the character. -/
private theorem norm_heckeGammaFactor_inv_one_sub (χ : PontryaginDual C𝔽) (s : ℂ) :
    ‖heckeGammaFactor χ⁻¹ (1 - s)‖ = ‖heckeGammaFactor χ (s + ((1 - 2 * s.re : ℝ) : ℂ))‖ := by
  have h : 1 - s = conj (s + ((1 - 2 * s.re : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp
    ring
  rw [h, norm_heckeGammaFactor_inv_conj_uniform]

end GammaFactors

section EulerProduct

/-- An Euler factor of a unitary character at real part at least `r > 1` lies between
`exp (-q ^ (-r))` and `exp (2 q ^ (-r))` in norm, where `q` is the norm of the prime. -/
private theorem uniform_norm_finiteHeckeEulerFactor (χ : PontryaginDual C𝔽)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {r : ℝ} (hr : 1 < r) {s : ℂ}
    (hs : r ≤ s.re) :
    Real.exp (-((v.asIdeal.absNorm : ℝ) ^ (-r))) ≤ ‖finiteHeckeEulerFactor χ v s‖ ∧
      ‖finiteHeckeEulerFactor χ v s‖ ≤ Real.exp (2 * (v.asIdeal.absNorm : ℝ) ^ (-r)) := by
  classical
  have hq2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.two_le_absNorm_nnreal v
  have hq1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have hx0 : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-r) := Real.rpow_nonneg hq0.le _
  have hhalf : (v.asIdeal.absNorm : ℝ) ^ (-r) ≤ 1 / 2 := calc
    (v.asIdeal.absNorm : ℝ) ^ (-r) ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    _ = 1 / (v.asIdeal.absNorm : ℝ) := by rw [Real.rpow_neg hq0.le, Real.rpow_one, one_div]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  unfold finiteHeckeEulerFactor
  split_ifs
  · let u := (ideleClassNormTwist χ 0).localValue v * (v.asIdeal.absNorm : ℂ) ^ (-s)
    change Real.exp (-((v.asIdeal.absNorm : ℝ) ^ (-r))) ≤ ‖(1 - u)⁻¹‖ ∧
      ‖(1 - u)⁻¹‖ ≤ Real.exp (2 * (v.asIdeal.absNorm : ℝ) ^ (-r))
    have hu : ‖u‖ = (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
      dsimp only [u]
      rw [norm_mul, norm_ideleClassNormTwist_zero_localValue, one_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    have hux : ‖u‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-r) :=
      hu.le.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    have hlow : 1 - (v.asIdeal.absNorm : ℝ) ^ (-r) ≤ ‖1 - u‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one] at ht
      linarith
    have hpos : 0 < ‖1 - u‖ := by linarith
    have hup : ‖1 - u‖ ≤ Real.exp ((v.asIdeal.absNorm : ℝ) ^ (-r)) := calc
      ‖1 - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ 1 + (v.asIdeal.absNorm : ℝ) ^ (-r) := by rw [norm_one]; linarith
      _ ≤ Real.exp ((v.asIdeal.absNorm : ℝ) ^ (-r)) := by
        rw [add_comm]; exact Real.add_one_le_exp _
    rw [norm_inv]
    refine ⟨?_, ?_⟩
    · rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) hpos).2 hup
    · rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
      refine le_trans ?_ hlow
      have h1 := Real.add_one_le_exp (2 * (v.asIdeal.absNorm : ℝ) ^ (-r))
      have h2 : Real.exp (-(2 * (v.asIdeal.absNorm : ℝ) ^ (-r))) *
          Real.exp (2 * (v.asIdeal.absNorm : ℝ) ^ (-r)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(2 * (v.asIdeal.absNorm : ℝ) ^ (-r)))]
  · rw [norm_one]
    exact ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0), Real.one_le_exp (by positivity)⟩

/-- To the right of `r > 1` the finite Hecke L-functions of all unitary characters lie, in norm,
between two positive constants that depend only on the field and on `r`. -/
private theorem uniform_norm_finiteHeckeL (F : Type*) [Field F] [NumberField F] {r : ℝ}
    (hr : 1 < r) :
    ∃ c D : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ D ∧
      ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (s : halfPlane), r ≤ s.val.re →
        c ≤ ‖finiteHeckeL χ s‖ ∧ ‖finiteHeckeL χ s‖ ≤ D := by
  let u (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := (v.asIdeal.absNorm : ℝ) ^ (-r)
  have hu : Summable u := (summable_absNorm_rpow F hr).comp_injective
    (fun _ _ he ↦ IsDedekindDomain.HeightOneSpectrum.ext he)
  have hpos (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : 0 ≤ u v := by
    dsimp only [u]
    positivity
  have hsum : 0 ≤ ∑' v, u v := tsum_nonneg hpos
  refine ⟨Real.exp (-(∑' v, u v)), Real.exp (2 * ∑' v, u v), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp (by linarith), fun χ s hs ↦ ⟨?_, ?_⟩⟩
  · apply ge_of_tendsto' (finiteHeckeL_hasProd χ s).norm
    intro T
    rw [norm_prod]
    calc Real.exp (-(∑' v, u v)) ≤ Real.exp (∑ v ∈ T, -u v) := by
          rw [Finset.sum_neg_distrib]
          exact Real.exp_le_exp.mpr (neg_le_neg (hu.sum_le_tsum T fun v _ ↦ hpos v))
      _ = ∏ v ∈ T, Real.exp (-u v) := Real.exp_sum _ _
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
          (fun v _ ↦ (uniform_norm_finiteHeckeEulerFactor χ v hr hs).1)
  · apply le_of_tendsto' (finiteHeckeL_hasProd χ s).norm
    intro T
    rw [norm_prod]
    calc ∏ v ∈ T, ‖finiteHeckeEulerFactor χ v s‖ ≤ ∏ v ∈ T, Real.exp (2 * u v) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun v _ ↦ (uniform_norm_finiteHeckeEulerFactor χ v hr hs).2)
      _ = Real.exp (∑ v ∈ T, 2 * u v) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hu.sum_le_tsum T fun v _ ↦ hpos v) (by norm_num))

end EulerProduct

section Multiplier

/-- The product of the completed L-functions of a character and of its inverse satisfies a
functional equation with no root number: the unknown constants of the two functional equations
are inverse to each other. -/
private theorem uniform_paired_functionalEquation (χ : PontryaginDual C𝔽) (s : ℂ) :
    continuedCompletedHeckeL χ s * continuedCompletedHeckeL χ⁻¹ s =
      Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (1 - 2 * s)) *
        (continuedCompletedHeckeL χ (1 - s) * continuedCompletedHeckeL χ⁻¹ (1 - s)) := by
  obtain ⟨C, -, hfe⟩ := completedHeckeL_functionalEquation_conductorScale_prev χ
    (continuedCompletedHeckeL χ) (continuedCompletedHeckeL χ⁻¹)
    (continuedCompletedHeckeL_spec χ).1 (continuedCompletedHeckeL_spec χ).2
    (continuedCompletedHeckeL_spec χ⁻¹).1 (continuedCompletedHeckeL_spec χ⁻¹).2
  have h1 := hfe s
  have h2 := hfe (1 - s)
  rw [sub_sub_cancel] at h2
  have hE : Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (1 - 2 * s)) *
      Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (s - 1 / 2)) =
      Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * ((1 - s) - 1 / 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h2, h1, ← hE]
  ring

/-- The logarithm of the discriminant–conductor product is nonnegative. -/
private theorem heckeLogDiscriminantConductor_nonneg (χ : PontryaginDual C𝔽) :
    0 ≤ heckeLogDiscriminantConductor χ := by
  unfold heckeLogDiscriminantConductor
  refine add_nonneg (Real.log_natCast_nonneg _) (finsum_nonneg fun v ↦ mul_nonneg
    (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

/-- The inverse of a character that is not trivial on the norm-one classes is not trivial on
them. -/
private theorem uniform_inv_ne_one {χ : PontryaginDual C𝔽}
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) :
    χ⁻¹.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 := by
  intro h
  apply hχ
  ext1 u
  exact inv_eq_one.mp (DFunLike.congr_fun h u : (χ u.val)⁻¹ = 1)

/-- The multiplier of a character: the product of the completed L-functions of the character and
of its inverse, divided by their gamma factors shifted by `2K`. -/
private def uniformMultiplier (χ : PontryaginDual C𝔽) (K : ℕ) (s : ℂ) : ℂ :=
  continuedCompletedHeckeL χ s * continuedCompletedHeckeL χ⁻¹ s *
    ((heckeGammaFactor χ (s + 2 * K))⁻¹ * (heckeGammaFactor χ⁻¹ (s + 2 * K))⁻¹)

/-- The multiplier of a character that is not trivial on the norm-one classes is entire. -/
private theorem differentiable_uniformMultiplier {χ : PontryaginDual C𝔽}
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) (K : ℕ) :
    Differentiable ℂ (uniformMultiplier χ K) := by
  have h1 := completedHeckeL_continuation_entire χ _ (continuedCompletedHeckeL_spec χ).1
    (continuedCompletedHeckeL_spec χ).2 hχ
  have h2 := completedHeckeL_continuation_entire χ⁻¹ _ (continuedCompletedHeckeL_spec χ⁻¹).1
    (continuedCompletedHeckeL_spec χ⁻¹).2 (uniform_inv_ne_one hχ)
  have h3 : Differentiable ℂ (fun s : ℂ ↦ (heckeGammaFactor χ (s + 2 * K))⁻¹) :=
    (differentiable_inv_heckeGammaFactor χ).comp (differentiable_id.add_const _)
  have h4 : Differentiable ℂ (fun s : ℂ ↦ (heckeGammaFactor χ⁻¹ (s + 2 * K))⁻¹) :=
    (differentiable_inv_heckeGammaFactor χ⁻¹).comp (differentiable_id.add_const _)
  exact (h1.mul h2).mul (h3.mul h4)

/-- The multiplier is the completed L-function of the character times an entire function. -/
private theorem uniformMultiplier_eq_mul {χ : PontryaginDual C𝔽}
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) (K : ℕ) :
    Differentiable ℂ (continuedCompletedHeckeL χ) ∧ ∃ r : ℂ → ℂ, Differentiable ℂ r ∧
      uniformMultiplier χ K = continuedCompletedHeckeL χ * r := by
  have h1 := completedHeckeL_continuation_entire χ _ (continuedCompletedHeckeL_spec χ).1
    (continuedCompletedHeckeL_spec χ).2 hχ
  have h2 := completedHeckeL_continuation_entire χ⁻¹ _ (continuedCompletedHeckeL_spec χ⁻¹).1
    (continuedCompletedHeckeL_spec χ⁻¹).2 (uniform_inv_ne_one hχ)
  have h3 : Differentiable ℂ (fun s : ℂ ↦ (heckeGammaFactor χ (s + 2 * K))⁻¹) :=
    (differentiable_inv_heckeGammaFactor χ).comp (differentiable_id.add_const _)
  have h4 : Differentiable ℂ (fun s : ℂ ↦ (heckeGammaFactor χ⁻¹ (s + 2 * K))⁻¹) :=
    (differentiable_inv_heckeGammaFactor χ⁻¹).comp (differentiable_id.add_const _)
  refine ⟨h1, fun s ↦ continuedCompletedHeckeL χ⁻¹ s *
    ((heckeGammaFactor χ (s + 2 * K))⁻¹ * (heckeGammaFactor χ⁻¹ (s + 2 * K))⁻¹),
    h2.mul (h3.mul h4), ?_⟩
  funext s
  simp only [uniformMultiplier, Pi.mul_apply]
  ring

/-- The multiplier vanishes at each zero of the completed L-function of the character to at
least its multiplicity. -/
private theorem uniformMultiplier_order {χ : PontryaginDual C𝔽}
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) (K : ℕ) (z : ℂ) :
    (((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (uniformMultiplier χ K) z := by
  obtain ⟨h1, r, hr, hfun⟩ := uniformMultiplier_eq_mul hχ K
  rw [hfun, analyticOrderAt_mul (h1.analyticAt z) (hr.analyticAt z),
    (h1.analyticAt z).meromorphicOrderAt_eq]
  refine le_trans ?_ le_self_add
  generalize analyticOrderAt (continuedCompletedHeckeL χ) z = m
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe n => simp

/-- The meromorphic orders of the multiplier dominate those of the completed L-function of the
character. -/
private theorem uniformMultiplier_meromorphicOrder {χ : PontryaginDual C𝔽}
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) (K : ℕ) (z : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL χ) z ≤
      meromorphicOrderAt (uniformMultiplier χ K) z := by
  obtain ⟨h1, r, hr, hfun⟩ := uniformMultiplier_eq_mul hχ K
  rw [hfun, meromorphicOrderAt_mul (h1.analyticAt z).meromorphicAt (hr.analyticAt z).meromorphicAt]
  exact le_add_of_nonneg_right (hr.analyticAt z).meromorphicOrderAt_nonneg

/-- To the right of one the multiplier is the product of the two finite L-functions divided by
the products of the shift polynomials. -/
private theorem uniformMultiplier_eq_of_one_lt_re (χ : PontryaginDual C𝔽) (K : ℕ)
    (s : halfPlane) :
    uniformMultiplier χ K s = finiteHeckeL χ s * finiteHeckeL χ⁻¹ s *
      ((uniformShiftProd χ K s)⁻¹ * (uniformShiftProd χ⁻¹ K s)⁻¹) := by
  have hs : 0 < (s : ℂ).re := zero_lt_one.trans s.property
  unfold uniformMultiplier
  rw [(continuedCompletedHeckeL_spec χ).2 s, (continuedCompletedHeckeL_spec χ⁻¹).2 s,
    ← heckeGammaFactor_mul_inv_shift χ K hs, ← heckeGammaFactor_mul_inv_shift χ⁻¹ K hs]
  simp only [completedHeckeL, finiteHeckeL]
  ring

/-- On the line `Re s = -k - 1/2` the norm of the multiplier with shift `2(k + 1 + m)` is the
conductor factor times the norms of the two finite L-functions at `1 - s`, divided by the norms
of the products of the shift polynomials of degree `m` at `s + 2(k + 1)`. The gamma factors at
`1 - s` and at `s + 2(k + 1)` have the same norm, by conjugation. -/
private theorem norm_uniformMultiplier_of_re_eq (χ : PontryaginDual C𝔽) (k m : ℕ) {s : ℂ}
    (hs : s.re = -(k : ℝ) - 1 / 2) (w : halfPlane) (hw : (w : ℂ) = 1 - s) :
    ‖uniformMultiplier χ (k + 1 + m) s‖ =
      Real.exp (heckeLogDiscriminantConductor χ * (2 * k + 2)) *
        (‖finiteHeckeL χ w‖ * ‖finiteHeckeL χ⁻¹ w‖) *
        (‖uniformShiftProd χ m (s + 2 * ((k + 1 : ℕ) : ℂ))‖⁻¹ *
          ‖uniformShiftProd χ⁻¹ m (s + 2 * ((k + 1 : ℕ) : ℂ))‖⁻¹) := by
  have hpos : 0 < (s + 2 * ((k + 1 : ℕ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, hs]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hshift : s + ((1 - 2 * s.re : ℝ) : ℂ) = s + 2 * ((k + 1 : ℕ) : ℂ) := by
    rw [hs]
    push_cast
    ring
  have hK : s + 2 * ((k + 1 + m : ℕ) : ℂ) = s + 2 * ((k + 1 : ℕ) : ℂ) + 2 * (m : ℂ) := by
    push_cast
    ring
  have hγ1 : ‖heckeGammaFactor χ⁻¹ w‖ = ‖heckeGammaFactor χ (s + 2 * ((k + 1 : ℕ) : ℂ))‖ := by
    rw [hw, norm_heckeGammaFactor_inv_one_sub, hshift]
  have hγ2 : ‖heckeGammaFactor χ w‖ = ‖heckeGammaFactor χ⁻¹ (s + 2 * ((k + 1 : ℕ) : ℂ))‖ := by
    have h := norm_heckeGammaFactor_inv_one_sub χ⁻¹ s
    rwa [inv_inv, hshift, ← hw] at h
  have hQ1 : ‖heckeGammaFactor χ (s + 2 * ((k + 1 : ℕ) : ℂ))‖ *
      ‖(heckeGammaFactor χ (s + 2 * ((k + 1 : ℕ) : ℂ) + 2 * (m : ℂ)))⁻¹‖ =
      ‖uniformShiftProd χ m (s + 2 * ((k + 1 : ℕ) : ℂ))‖⁻¹ := by
    rw [← norm_mul, heckeGammaFactor_mul_inv_shift χ m hpos, norm_inv]
  have hQ2 : ‖heckeGammaFactor χ⁻¹ (s + 2 * ((k + 1 : ℕ) : ℂ))‖ *
      ‖(heckeGammaFactor χ⁻¹ (s + 2 * ((k + 1 : ℕ) : ℂ) + 2 * (m : ℂ)))⁻¹‖ =
      ‖uniformShiftProd χ⁻¹ m (s + 2 * ((k + 1 : ℕ) : ℂ))‖⁻¹ := by
    rw [← norm_mul, heckeGammaFactor_mul_inv_shift χ⁻¹ m hpos, norm_inv]
  have hE : ‖Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (1 - 2 * s))‖ =
      Real.exp (heckeLogDiscriminantConductor χ * (2 * k + 2)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.one_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hs]
    ring
  unfold uniformMultiplier
  rw [uniform_paired_functionalEquation χ s, hK, ← hw, (continuedCompletedHeckeL_spec χ).2 w,
    (continuedCompletedHeckeL_spec χ⁻¹).2 w]
  simp only [completedHeckeL, finiteHeckeL, norm_mul]
  rw [hE, hγ1, hγ2, ← hQ1, ← hQ2]
  ring

/-- At height above the gamma shifts the product of the shift polynomials is bounded below by a
constant. -/
private theorem le_norm_uniformShiftProd_of_im (χ : PontryaginDual C𝔽) (m : ℕ) {s : ℂ} {Y : ℝ}
    (hY : ∀ v, ‖uniformGammaShift χ v‖ ≤ Y) (hs : Y + 1 ≤ |s.im|) :
    ((1 / (2 * Real.pi)) ^ (2 * m)) ^ Fintype.card (InfinitePlace F) ≤
      ‖uniformShiftProd χ m s‖ := by
  rw [uniformShiftProd, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ ?_
  refine le_norm_uniformShiftPoly_of_im v m ?_
  have h1 : |(uniformGammaShift χ v).im| ≤ Y := (Complex.abs_im_le_norm _).trans (hY v)
  have h2 := abs_sub_abs_le_abs_sub s.im (-(uniformGammaShift χ v).im)
  rw [abs_neg, sub_neg_eq_add] at h2
  rw [Complex.add_im]
  linarith

/-- The multiplier has polynomial growth on each vertical strip. The exponent may depend on the
character; it is only used to apply the Phragmén–Lindelöf principle. -/
private theorem uniformMultiplier_isBigO {χ : PontryaginDual C𝔽}
    (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) (K : ℕ) (a b : ℝ)
    (hab : a < b) :
    ∃ M : ℝ, uniformMultiplier χ K =O[comap (abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Icc a b)] fun z ↦ |z.im| ^ M := by
  let L (ψ : PontryaginDual C𝔽) (s : ℂ) :=
    continuedCompletedHeckeL ψ s * (heckeGammaFactor ψ s)⁻¹
  have hd (ψ : PontryaginDual C𝔽)
      (hψ : ψ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1) : Differentiable ℂ (L ψ) :=
    (completedHeckeL_continuation_entire ψ _ (continuedCompletedHeckeL_spec ψ).1
      (continuedCompletedHeckeL_spec ψ).2 hψ).mul (differentiable_inv_heckeGammaFactor ψ)
  have hseries (ψ : PontryaginDual C𝔽) (s : halfPlane) : L ψ s = finiteHeckeL ψ s := by
    simp only [L, (continuedCompletedHeckeL_spec ψ).2 s, completedHeckeL, finiteHeckeL]
    field_simp [heckeGammaFactor_ne_zero_of_re_pos ψ (zero_lt_one.trans s.property)]
  have hpoly (ψ : PontryaginDual C𝔽) (h : Differentiable ℂ (L ψ)) :=
    finiteHeckeL_continuation_isBigO_rpow ψ (L ψ) (fun s _ ↦ (h.analyticAt s).meromorphicNFAt)
      (hseries ψ) a b hab
  obtain ⟨M, hMpos, hM⟩ := hpoly χ (hd χ hχ)
  obtain ⟨M', hMpos', hM'⟩ := hpoly χ⁻¹ (hd χ⁻¹ (uniform_inv_ne_one hχ))
  have hg := (hM.mul hM').congr' (g₂ := fun s : ℂ ↦ |s.im| ^ (M + M'))
    EventuallyEq.rfl (Eventually.of_forall fun s ↦ by
      by_cases hs : s.im = 0
      · simp [hs, hMpos.ne', hMpos'.ne', (add_pos hMpos hMpos').ne']
      · exact (Real.rpow_add (abs_pos.mpr hs) _ _).symm)
  let Y := ∑ v, ‖uniformGammaShift χ v‖
  have hY (v : InfinitePlace F) : ‖uniformGammaShift χ v‖ ≤ Y :=
    Finset.single_le_sum (f := fun v ↦ ‖uniformGammaShift χ v‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ v)
  have hY' (v : InfinitePlace F) : ‖uniformGammaShift χ⁻¹ v‖ ≤ Y := by
    rw [uniformGammaShift_inv, Complex.norm_conj]
    exact hY v
  let ε : ℝ := ((1 / (2 * Real.pi)) ^ (2 * K)) ^ Fintype.card (InfinitePlace F)
  have hε : 0 < ε := by positivity
  refine ⟨M + M', Asymptotics.IsBigO.trans ?_ hg⟩
  have htend : Tendsto (abs ∘ Complex.im)
      (comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc a b)) atTop :=
    tendsto_inf_left tendsto_comap
  refine Asymptotics.IsBigO.of_bound ((ε * ε)⁻¹) ?_
  filter_upwards [htend.eventually_ge_atTop (Y + 1)] with s hs
  have h1 := le_norm_uniformShiftProd_of_im χ K hY hs
  have h2 := le_norm_uniformShiftProd_of_im χ⁻¹ K hY' hs
  have key : uniformMultiplier χ K s * (uniformShiftProd χ K s * uniformShiftProd χ⁻¹ K s) =
      L χ s * L χ⁻¹ s := by
    simp only [uniformMultiplier, L, inv_heckeGammaFactor_eq χ K s,
      inv_heckeGammaFactor_eq χ⁻¹ K s]
    ring
  have hnorm := congrArg norm key
  rw [norm_mul, norm_mul] at hnorm
  rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hε hε)]
  calc ‖uniformMultiplier χ K s‖ * (ε * ε)
      ≤ ‖uniformMultiplier χ K s‖ *
          (‖uniformShiftProd χ K s‖ * ‖uniformShiftProd χ⁻¹ K s‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hε.le (norm_nonneg _)) (norm_nonneg _)
    _ = ‖(L χ * L χ⁻¹) s‖ := hnorm

/-- The Phragmén–Lindelöf principle on a vertical strip for an entire function of polynomial
growth: a bound on the two boundary lines holds on the strip. -/
private theorem uniform_norm_le_of_strip {G : ℂ → ℂ} (hd : Differentiable ℂ G) {a b C M : ℝ}
    (hab : a < b)
    (hg : G =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc a b)]
      fun z ↦ |z.im| ^ M)
    (ha : ∀ z : ℂ, z.re = a → ‖G z‖ ≤ C) (hb : ∀ z : ℂ, z.re = b → ‖G z‖ ≤ C)
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) : ‖G z‖ ≤ C := by
  let l := comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)
  have htend : Tendsto (abs ∘ Complex.im) l atTop := tendsto_inf_left tendsto_comap
  let c := Real.pi / (b - a) / 2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc : 0 < c := by positivity
  have hO := (hg.mono (inf_le_inf_left _ (principal_mono.mpr
    (preimage_mono Ioo_subset_Icc_self)))).trans
    ((isLittleO_rpow_exp_pos_mul_atTop M hc).isBigO.comp_tendsto htend)
  exact PhragmenLindelof.vertical_strip hd.diffContOnCl
    ⟨c, half_lt_self (by positivity), 1, hO.trans (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun s ↦ by
        simp only [Function.comp_apply, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (c * |s.im|)])))⟩
    ha hb hza hzb

/-- If the meromorphic order of `f` at a point is at most that of a function `g` analytic there,
then the multiplicity of the zero of `f` is at most the vanishing order of `g`. -/
private theorem toNat_untop₀_le_analyticOrderAt {f g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (h : meromorphicOrderAt f z ≤ meromorphicOrderAt g z) :
    (((meromorphicOrderAt f z).untop₀.toNat : ℕ) : ℕ∞) ≤ analyticOrderAt g z := by
  rw [hg.meromorphicOrderAt_eq] at h
  generalize analyticOrderAt g z = m at h ⊢
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [ENat.map_natCast] at h
    have h1 : (meromorphicOrderAt f z).untop₀ ≤ (n : ℤ) := by
      simpa using WithTop.untop₀_le_untop₀ (WithTop.coe_ne_top : ((n : ℤ) : WithTop ℤ) ≠ ⊤) h
    exact_mod_cast Int.toNat_le.mpr h1

end Multiplier

section TrivialCharacter

/-- The gamma shifts of the trivial character vanish. -/
private theorem uniformGammaShift_one (v : InfinitePlace F) :
    uniformGammaShift (1 : PontryaginDual C𝔽) v = 0 := by
  classical
  by_cases hv : v.IsReal
  · have h : (realHeckeCharacter_parameters (1 : PontryaginDual C𝔽) v hv).exists.choose =
        (0, 0) := by
      apply (realHeckeCharacter_parameters (1 : PontryaginDual C𝔽) v hv).unique
        (realHeckeCharacter_parameters (1 : PontryaginDual C𝔽) v hv).exists.choose_spec
      refine ⟨rfl, fun x ↦ ?_⟩
      change (1 : ℂ) * _ ^ (0 : ℂ) = (‖(x : ℝ)‖ : ℂ) ^ (0 : ℂ) * _ ^ (0 : ℕ)
      simp
    simp only [uniformGammaShift, dite_eq_left hv, h]
    simp
  · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have h : (complexHeckeCharacter_parameters (1 : PontryaginDual C𝔽) v hv').exists.choose =
        (0, 0) := by
      apply (complexHeckeCharacter_parameters (1 : PontryaginDual C𝔽) v hv').unique
        (complexHeckeCharacter_parameters (1 : PontryaginDual C𝔽) v hv').exists.choose_spec
      refine ⟨rfl, fun x ↦ ?_⟩
      change (1 : ℂ) * _ ^ (0 : ℂ) = ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (0 : ℂ) * _ ^ (0 : ℤ)
      simp
    simp only [uniformGammaShift, dite_eq_right hv, h]
    simp

/-- For the trivial character, the product of the shift polynomials of degree at least two is
bounded below by a constant times `‖z‖ ^ 2`, to the right of the line `Re z = 1`. -/
private theorem le_norm_uniformShiftProd_one {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖z‖ ^ 2 * ((1 / (2 * Real.pi)) ^ (2 * m)) ^ Fintype.card (InfinitePlace F) ≤
      ‖uniformShiftProd (1 : PontryaginDual C𝔽) m z‖ := by
  classical
  have hz1 : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have h0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have h1 : 1 / (2 * Real.pi) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  have hplace (v : InfinitePlace F) :
      ‖z‖ ^ 2 * (1 / (2 * Real.pi)) ^ (2 * m) ≤ ‖uniformShiftPoly v m z‖ := by
    unfold uniformShiftPoly
    split_ifs
    · refine le_trans ?_ (norm_div_pow_le_norm_prod_add_mul_div_two_pi (c := 2) (by norm_num)
        (by linarith) m)
      have hr : (‖z‖ / (2 * Real.pi)) ^ m = ‖z‖ ^ m * (1 / (2 * Real.pi)) ^ m := by
        rw [← mul_pow, mul_one_div]
      rw [hr]
      exact mul_le_mul (pow_le_pow_right₀ hz1 hm) (pow_le_pow_of_le_one h0 h1 (by omega))
        (by positivity) (by positivity)
    · refine le_trans ?_ (norm_div_pow_le_norm_prod_add_mul_div_two_pi (c := 1) zero_le_one
        (by linarith) (2 * m))
      have hr : (‖z‖ / (2 * Real.pi)) ^ (2 * m) =
          ‖z‖ ^ (2 * m) * (1 / (2 * Real.pi)) ^ (2 * m) := by
        rw [← mul_pow, mul_one_div]
      rw [hr]
      exact mul_le_mul (pow_le_pow_right₀ hz1 (by omega)) le_rfl (by positivity) (by positivity)
  have hN : Fintype.card (InfinitePlace F) ≠ 0 := Fintype.card_ne_zero
  rw [uniformShiftProd, norm_prod]
  calc ‖z‖ ^ 2 * ((1 / (2 * Real.pi)) ^ (2 * m)) ^ Fintype.card (InfinitePlace F)
      ≤ (‖z‖ ^ 2) ^ Fintype.card (InfinitePlace F) *
          ((1 / (2 * Real.pi)) ^ (2 * m)) ^ Fintype.card (InfinitePlace F) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ hz1) hN) (by positivity)
    _ = ∏ _v : InfinitePlace F, (‖z‖ ^ 2 * (1 / (2 * Real.pi)) ^ (2 * m)) := by
        rw [Finset.prod_const, Finset.card_univ, mul_pow]
    _ ≤ ∏ v : InfinitePlace F, ‖uniformShiftPoly v m (z + uniformGammaShift 1 v)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ by
          rw [uniformGammaShift_one, add_zero]
          exact hplace v

/-- The completed L-function of the trivial character is analytic off `0` and `1`, where it has
simple poles. -/
private theorem uniform_trivial_poles (F : Type*) [Field F] [NumberField F] :
    AnalyticOnNhd ℂ (continuedCompletedHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)))
        ({0, 1}ᶜ : Set ℂ) ∧
      meromorphicOrderAt
        (continuedCompletedHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))) 0 = -1 ∧
      meromorphicOrderAt
        (continuedCompletedHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))) 1 = -1 := by
  have hL := (continuedCompletedHeckeL_spec (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))).1
  have h := (continuedCompletedHeckeL_spec (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))).2
  have hA := completedHeckeL_one_analyticOnNhd _ hL h
  obtain ⟨t, ⟨-, h0, h1, -⟩, -⟩ := completedHeckeL_continuation_simplePoles
    (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) _ hL h rfl
  have ht : t = 0 := by
    by_contra hne
    have hmem : Complex.I * (t : ℂ) ∈ ({0, 1}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨by simpa using hne, fun h1 ↦ ?_⟩
      have h2 := congrArg Complex.re h1
      simp at h2
    have h3 := (hA _ hmem).meromorphicOrderAt_nonneg
    rw [h0] at h3
    exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)
  subst ht
  exact ⟨hA, by simpa using h0, by simpa using h1⟩

/-- Normalize the product of a meromorphic function by a polynomial clearing its simple poles. -/
private theorem clear_simple_poles {L : ℂ → ℂ} (hL : MeromorphicNFOn L univ) (Z : Finset ℂ)
    (hAway : ∀ s ∉ Z, AnalyticAt ℂ L s) (hLower : ∀ s, (-1 : WithTop ℤ) ≤ meromorphicOrderAt L s) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f univ ∧ ∀ s ∉ Z, f s = (∏ p ∈ Z, (s-p)) * L s := by
  classical
  let P (s : ℂ) := ∏ p ∈ Z, (s-p)
  have hP (s : ℂ) : AnalyticAt ℂ P s :=
    Finset.analyticAt_fun_prod Z (f := fun p s : ℂ ↦ s - p) (fun _ _ ↦ by fun_prop)
  have hPL : MeromorphicOn (P*L) univ :=
    fun s hs ↦ (hP s).meromorphicAt.mul (hL.meromorphicOn s hs)
  refine ⟨toMeromorphicNFOn (P*L) univ, ?_, ?_⟩
  · intro s hs
    apply ((meromorphicNFOn_toMeromorphicNFOn (P*L) univ) hs).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hPL hs]
    by_cases hm : s ∈ Z
    · rw [meromorphicOrderAt_mul (hP s).meromorphicAt (hL.meromorphicOn s hs)]
      have horder : (1 : WithTop ℤ) ≤ meromorphicOrderAt P s := by
        change 1 ≤ meromorphicOrderAt (fun s ↦ ∏ p ∈ Z, (s-p)) s
        rw [meromorphicOrderAt_fun_prod (f := fun p s ↦ s-p) (fun p _ ↦ by fun_prop)]
        rw [← meromorphicOrderAt_id_sub_const (𝕜 := ℂ) (x := s)]
        exact Finset.single_le_sum (fun p _ ↦
          (show AnalyticAt ℂ (fun z : ℂ ↦ z-p) s by fun_prop).meromorphicOrderAt_nonneg) hm
      exact (show (0 : WithTop ℤ) = 1 + (-1) by norm_num) ▸ add_le_add horder (hLower s)
    · exact ((hP s).mul (hAway s hm)).meromorphicOrderAt_nonneg
  · intro s hs
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hPL (mem_univ s),
      toMeromorphicNFAt_eq_self.mpr ((hP s).mul (hAway s hs)).meromorphicNFAt]
    rfl

/-- The completed L-function of the trivial character times `s (s - 1)` extends to an entire
function. -/
private theorem exists_trivial_entire (F : Type*) [Field F] [NumberField F] :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) *
      continuedCompletedHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) s := by
  obtain ⟨hA, h0, h1⟩ := uniform_trivial_poles F
  have hL := (continuedCompletedHeckeL_spec (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))).1
  obtain ⟨E, hE, hEeq⟩ := clear_simple_poles hL {0, 1}
    (fun s hs ↦ hA s (by simpa using hs)) (fun s ↦ by
      by_cases hs : s = 0 ∨ s = 1
      · rcases hs with rfl | rfl
        · rw [h0]
        · rw [h1]
      · have hneg : (-1 : WithTop ℤ) ≤ 0 :=
          WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ 0 by norm_num)
        exact hneg.trans (hA s (by simpa [not_or] using hs)).meromorphicOrderAt_nonneg)
  refine ⟨E, fun z ↦ (hE z (mem_univ z)).differentiableAt, fun s hs0 hs1 ↦ ?_⟩
  rw [hEeq s (by simp [hs0, hs1]), Finset.prod_pair zero_ne_one, sub_zero]

/-- The multiplier of the trivial character, built from an entire function `E` that equals
`s (s - 1)` times the completed L-function off the two poles: `E ^ 2` divided by the square of
the gamma factor shifted by `2K`. -/
private def trivialMultiplier (F : Type*) [Field F] [NumberField F] (E : ℂ → ℂ) (K : ℕ)
    (s : ℂ) : ℂ :=
  E s * E s * ((heckeGammaFactor (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (s + 2 * K))⁻¹ *
    (heckeGammaFactor (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (s + 2 * K))⁻¹)

/-- The multiplier of the trivial character is entire. -/
private theorem differentiable_trivialMultiplier {E : ℂ → ℂ} (hEd : Differentiable ℂ E)
    (K : ℕ) : Differentiable ℂ (trivialMultiplier F E K) := by
  have hg : Differentiable ℂ (fun s : ℂ ↦
      (heckeGammaFactor (1 : PontryaginDual C𝔽) (s + 2 * K))⁻¹) :=
    (differentiable_inv_heckeGammaFactor 1).comp (differentiable_id.add_const _)
  exact (hEd.mul hEd).mul (hg.mul hg)

/-- Off the two poles, the multiplier of the trivial character is `(s (s - 1)) ^ 2` times the
multiplier of the general construction. -/
private theorem trivialMultiplier_eq {E : ℂ → ℂ}
    (hEeq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) *
      continuedCompletedHeckeL (1 : PontryaginDual C𝔽) s) (K : ℕ) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    trivialMultiplier F E K s =
      (s * (s - 1)) ^ 2 * uniformMultiplier (1 : PontryaginDual C𝔽) K s := by
  simp only [trivialMultiplier, uniformMultiplier, inv_one, hEeq s hs0 hs1]
  ring

/-- The meromorphic orders of the multiplier of the trivial character dominate those of the
completed L-function. -/
private theorem trivialMultiplier_meromorphicOrder {E : ℂ → ℂ} (hEd : Differentiable ℂ E)
    (hEeq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) *
      continuedCompletedHeckeL (1 : PontryaginDual C𝔽) s) (K : ℕ) (z : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL (1 : PontryaginDual C𝔽)) z ≤
      meromorphicOrderAt (trivialMultiplier F E K) z := by
  obtain ⟨hA, h0, h1⟩ := uniform_trivial_poles F
  have hθ := differentiable_trivialMultiplier (F := F) hEd K
  have hneg : (-1 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ 0 by norm_num)
  by_cases hz : z = 0 ∨ z = 1
  · have hnn := (hθ.analyticAt z).meromorphicOrderAt_nonneg
    rcases hz with rfl | rfl
    · rw [h0]
      exact hneg.trans hnn
    · rw [h1]
      exact hneg.trans hnn
  · rw [not_or] at hz
    have hg : Differentiable ℂ (fun s : ℂ ↦
        (heckeGammaFactor (1 : PontryaginDual C𝔽) (s + 2 * K))⁻¹) :=
      (differentiable_inv_heckeGammaFactor 1).comp (differentiable_id.add_const _)
    let r (s : ℂ) := s * (s - 1) * E s *
      ((heckeGammaFactor (1 : PontryaginDual C𝔽) (s + 2 * K))⁻¹ *
        (heckeGammaFactor (1 : PontryaginDual C𝔽) (s + 2 * K))⁻¹)
    have hr : Differentiable ℂ r :=
      ((differentiable_id.mul (differentiable_id.sub_const 1)).mul hEd).mul (hg.mul hg)
    have hΛ : AnalyticAt ℂ (continuedCompletedHeckeL (1 : PontryaginDual C𝔽)) z :=
      hA z (by simp [hz.1, hz.2])
    have hopen : ∀ᶠ s in 𝓝 z, s ≠ 0 ∧ s ≠ 1 :=
      (isOpen_ne.inter isOpen_ne).mem_nhds hz
    have heq : trivialMultiplier F E K =ᶠ[𝓝 z]
        continuedCompletedHeckeL (1 : PontryaginDual C𝔽) * r := by
      filter_upwards [hopen] with s hs
      simp only [trivialMultiplier, Pi.mul_apply, r, hEeq s hs.1 hs.2]
      ring
    rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_mul hΛ.meromorphicAt (hr.analyticAt z).meromorphicAt]
    exact le_add_of_nonneg_right (hr.analyticAt z).meromorphicOrderAt_nonneg

/-- The multiplier of the trivial character has polynomial growth on each vertical strip. The
exponent is only used to apply the Phragmén–Lindelöf principle. -/
private theorem trivialMultiplier_isBigO {E : ℂ → ℂ}
    (hEeq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) *
      continuedCompletedHeckeL (1 : PontryaginDual C𝔽) s) (K : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ M : ℝ, trivialMultiplier F E K =O[comap (abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Icc a b)] fun z ↦ |z.im| ^ M := by
  obtain ⟨hA, -, -⟩ := uniform_trivial_poles F
  have hL := (continuedCompletedHeckeL_spec (1 : PontryaginDual C𝔽)).1
  have hG := differentiable_inv_heckeGammaFactor (1 : PontryaginDual C𝔽)
  let prod : ℂ → ℂ := fun s ↦ (heckeGammaFactor (1 : PontryaginDual C𝔽) s)⁻¹ *
    continuedCompletedHeckeL (1 : PontryaginDual C𝔽) s
  have hm : MeromorphicOn prod univ := fun z hz ↦
    (hG.analyticAt z).meromorphicAt.mul (hL hz).meromorphicAt
  let Lf := toMeromorphicNFOn prod univ
  have hLfeq (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : Lf z = prod z := by
    have han : AnalyticAt ℂ prod z := (hG.analyticAt z).mul (hA z (by simp [hz0, hz1]))
    change toMeromorphicNFOn prod univ z = prod z
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (mem_univ _),
      toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt]
  have hSeries : ∀ z : halfPlane, Lf z = finiteHeckeL (1 : PontryaginDual C𝔽) z := by
    intro z
    have hz1 : (1 : ℝ) < (z : ℂ).re := z.property
    have hγ := heckeGammaFactor_ne_zero_of_re_pos (1 : PontryaginDual C𝔽)
      (zero_lt_one.trans hz1)
    have h0 : (z : ℂ) ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hz1
      linarith
    have h1 : (z : ℂ) ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hz1
      exact lt_irrefl _ hz1
    rw [hLfeq z h0 h1]
    simp only [prod, (continuedCompletedHeckeL_spec (1 : PontryaginDual C𝔽)).2 z,
      completedHeckeL, finiteHeckeL]
    field_simp
  obtain ⟨M, -, hM⟩ := finiteHeckeL_continuation_isBigO_rpow (1 : PontryaginDual C𝔽) Lf
    (meromorphicNFOn_toMeromorphicNFOn _ _) hSeries a b hab
  have htend : Tendsto (abs ∘ Complex.im)
      (comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc a b)) atTop :=
    tendsto_inf_left tendsto_comap
  have hmem : ∀ᶠ s : ℂ in comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc a b),
      s ∈ Complex.re ⁻¹' Icc a b := mem_inf_of_right (mem_principal_self _)
  let cab : ℝ := |a| + |b| + 2
  have h4 : (fun s : ℂ ↦ (s * (s - 1)) ^ 2) =O[comap (abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Icc a b)] fun s ↦ |s.im| ^ (4 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (cab ^ 4) ?_
    filter_upwards [hmem, htend.eventually_ge_atTop 1] with s hs him
    change 1 ≤ |s.im| at him
    have hre : |s.re| ≤ |a| + |b| := by
      rw [abs_le]
      constructor
      · linarith [hs.1, neg_abs_le a, abs_nonneg b]
      · linarith [hs.2, le_abs_self b, abs_nonneg a]
    have hnorm := Complex.norm_le_abs_re_add_abs_im s
    have hs_norm : ‖s‖ ≤ cab * |s.im| := by
      dsimp only [cab]
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hs1_norm : ‖s - 1‖ ≤ cab * |s.im| := by
      have h2 := norm_sub_le s 1
      rw [norm_one] at h2
      dsimp only [cab]
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hrpow : |s.im| ^ (4 : ℝ) = |s.im| ^ 4 := by
      exact_mod_cast Real.rpow_natCast |s.im| 4
    rw [norm_pow, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hrpow]
    calc (‖s‖ * ‖s - 1‖) ^ 2 ≤ ((cab * |s.im|) * (cab * |s.im|)) ^ 2 := by gcongr
      _ = cab ^ 4 * |s.im| ^ 4 := by ring
  have hprod := h4.mul (hM.mul hM)
  let ε : ℝ := ((1 / (2 * Real.pi)) ^ (2 * K)) ^ Fintype.card (InfinitePlace F)
  have hε : 0 < ε := by positivity
  have hθ : trivialMultiplier F E K =O[comap (abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Icc a b)] fun s : ℂ ↦ (s * (s - 1)) ^ 2 * (Lf s * Lf s) := by
    refine Asymptotics.IsBigO.of_bound ((ε * ε)⁻¹) ?_
    filter_upwards [htend.eventually_ge_atTop 1] with s him
    change 1 ≤ |s.im| at him
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_im, abs_zero] at him
      linarith
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h, Complex.one_im, abs_zero] at him
      linarith
    have hQ := le_norm_uniformShiftProd_of_im (1 : PontryaginDual C𝔽) K (Y := 0) (s := s)
      (fun v ↦ by rw [uniformGammaShift_one, norm_zero]) (by linarith)
    have key : trivialMultiplier F E K s *
        (uniformShiftProd (1 : PontryaginDual C𝔽) K s *
          uniformShiftProd (1 : PontryaginDual C𝔽) K s) =
        (s * (s - 1)) ^ 2 * (Lf s * Lf s) := by
      rw [hLfeq s hs0 hs1]
      simp only [trivialMultiplier, prod, hEeq s hs0 hs1,
        inv_heckeGammaFactor_eq (1 : PontryaginDual C𝔽) K s]
      ring
    have hnorm := congrArg norm key
    rw [norm_mul, norm_mul] at hnorm
    rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hε hε)]
    calc ‖trivialMultiplier F E K s‖ * (ε * ε)
        ≤ ‖trivialMultiplier F E K s‖ * (‖uniformShiftProd (1 : PontryaginDual C𝔽) K s‖ *
            ‖uniformShiftProd (1 : PontryaginDual C𝔽) K s‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hQ hQ hε.le (norm_nonneg _)) (norm_nonneg _)
      _ = ‖(s * (s - 1)) ^ 2 * (Lf s * Lf s)‖ := hnorm
  refine ⟨4 + (M + M), (hθ.trans hprod).congr' EventuallyEq.rfl ?_⟩
  filter_upwards [htend.eventually_ge_atTop 1] with s him
  change 1 ≤ |s.im| at him
  have hpos : 0 < |s.im| := by linarith
  rw [Real.rpow_add hpos, Real.rpow_add hpos]

/-- The bounds for the multiplier of the trivial character with shift `2(K + 3)`: it is bounded
on the strip `-K - 1/2 ≤ Re s ≤ R`, and bounded below by an inverse power of `‖s‖ + 1` to the
right of `3/2` and on the lines `Re s = -k - 1/2`, `k ≤ K`. The two extra shifts absorb the
factor `(s (s - 1)) ^ 2` that removes the poles. -/
private theorem trivialMultiplier_bounds (F : Type*) [Field F] [NumberField F] (K : ℕ) {R : ℝ}
    (hR : 3 / 2 ≤ R) {E : ℂ → ℂ} (hEd : Differentiable ℂ E)
    (hEeq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) *
      continuedCompletedHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) s) :
    ∃ (C c : ℝ) (n : ℕ), 0 < C ∧ 0 < c ∧
      (∀ s : ℂ, -(K : ℝ) - 1 / 2 ≤ s.re → s.re ≤ R → ‖trivialMultiplier F E (K + 3) s‖ ≤ C) ∧
      (∀ s : ℂ, 3 / 2 ≤ s.re → c / (‖s‖ + 1) ^ n ≤ ‖trivialMultiplier F E (K + 3) s‖) ∧
      (∀ k : ℕ, k ≤ K → ∀ s : ℂ, s.re = -(k : ℝ) - 1 / 2 →
        c / (‖s‖ + 1) ^ n ≤ ‖trivialMultiplier F E (K + 3) s‖) := by
  obtain ⟨c₀, D, hc₀, -, hD1, hLD⟩ := uniform_norm_finiteHeckeL F (r := 3 / 2) (by norm_num)
  have hD0 : 0 < D := by linarith
  let N := Fintype.card (InfinitePlace F)
  let δR : ℝ := ((1 / (2 * Real.pi)) ^ (2 * (K + 3))) ^ N
  let δL : ℝ := ((1 / (2 * Real.pi)) ^ (2 * 2)) ^ N
  have hδR : 0 < δR := by positivity
  have hδL : 0 < δL := by positivity
  let a₁ : ℝ := heckeLogDiscriminantConductor (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))
  have ha₁ : 0 ≤ a₁ := heckeLogDiscriminantConductor_nonneg _
  let E₁ : ℝ := Real.exp (a₁ * (2 * K + 2))
  let CR : ℝ := 4 * (D * D) / (δR * δR)
  let CL : ℝ := ((2 * (K : ℝ) + 3) * (2 * (K : ℝ) + 4)) ^ 2 * E₁ * (D * D) / (δL * δL)
  have hCR : 0 < CR := by positivity
  have hCL : 0 < CL := by positivity
  let B : ℝ := 2 * ((K + 3 : ℕ) : ℝ)
  have hB : 0 < B := by positivity
  let n : ℕ := 2 * (K + 3) * (N * 2)
  have hθ := differentiable_trivialMultiplier (F := F) hEd (K + 3)
  have hshift0 (v : InfinitePlace F) :
      ‖uniformGammaShift (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) v‖ ≤ 0 := by
    rw [uniformGammaShift_one, norm_zero]
  -- One bound `W s` for all the products of shift polynomials that occur.
  let W (s : ℂ) : ℝ := ((‖s‖ + 2 * ((K + 3 : ℕ) : ℝ)) ^ (2 * (K + 3))) ^ N
  have hWpos (s : ℂ) : 0 < W s := by positivity
  have hWle (m : ℕ) (hm : m ≤ K + 3) (s z : ℂ)
      (hz : ‖z‖ + 2 * (m : ℝ) ≤ ‖s‖ + 2 * ((K + 3 : ℕ) : ℝ)) :
      ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) m z‖ ≤ W s := by
    refine (norm_uniformShiftProd_le _ m z hshift0).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hbase : (1 : ℝ) ≤ ‖s‖ + 2 * ((K + 3 : ℕ) : ℝ) := by
      push_cast
      linarith [norm_nonneg s, Nat.cast_nonneg (α := ℝ) K]
    calc (‖z‖ + 0 + 2 * (m : ℝ)) ^ (2 * m)
        ≤ (‖s‖ + 2 * ((K + 3 : ℕ) : ℝ)) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (‖s‖ + 2 * ((K + 3 : ℕ) : ℝ)) ^ (2 * (K + 3)) :=
          pow_le_pow_right₀ hbase (by omega)
  -- The final comparison of constants for the lower bounds.
  have hfinal (s : ℂ) (h : 1 / 16 * (c₀ * c₀ * ((W s)⁻¹ * (W s)⁻¹)) ≤
      ‖trivialMultiplier F E (K + 3) s‖) :
      c₀ * c₀ / 16 / B ^ n / (‖s‖ + 1) ^ n ≤ ‖trivialMultiplier F E (K + 3) s‖ := by
    have ht : 0 < ‖s‖ + 1 := by linarith [norm_nonneg s]
    have hWB : W s ≤ ((B * (‖s‖ + 1)) ^ (2 * (K + 3))) ^ N := by
      refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _) _
      have h1 : (1 : ℝ) ≤ 2 * ((K + 3 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) K]
      have h3 : 0 ≤ ‖s‖ := norm_nonneg s
      change ‖s‖ + 2 * ((K + 3 : ℕ) : ℝ) ≤ 2 * ((K + 3 : ℕ) : ℝ) * (‖s‖ + 1)
      nlinarith
    have hpow : ((B * (‖s‖ + 1)) ^ (2 * (K + 3))) ^ N *
        ((B * (‖s‖ + 1)) ^ (2 * (K + 3))) ^ N =
        B ^ (2 * (K + 3) * (N * 2)) * (‖s‖ + 1) ^ (2 * (K + 3) * (N * 2)) := by
      rw [← sq, ← pow_mul, ← pow_mul, mul_pow]
    have hWW : W s * W s ≤ B ^ n * (‖s‖ + 1) ^ n :=
      (mul_le_mul hWB hWB (hWpos s).le (by positivity)).trans_eq hpow
    have hinv := mul_inv (W s) (W s)
    calc c₀ * c₀ / 16 / B ^ n / (‖s‖ + 1) ^ n
        = 1 / 16 * (c₀ * c₀ * (B ^ n * (‖s‖ + 1) ^ n)⁻¹) := by
          rw [div_div, div_div, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ 1 / 16 * (c₀ * c₀ * (W s * W s)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ (mul_pos (hWpos s) (hWpos s)) hWW) (by positivity)) (by norm_num)
      _ = 1 / 16 * (c₀ * c₀ * ((W s)⁻¹ * (W s)⁻¹)) := by rw [hinv]
      _ ≤ ‖trivialMultiplier F E (K + 3) s‖ := h
  -- The norm to the right of `3/2`.
  have hright (s : ℂ) (hs : 3 / 2 ≤ s.re) : ∃ w : halfPlane, (w : ℂ) = s ∧
      ‖trivialMultiplier F E (K + 3) s‖ = (‖s‖ * ‖s - 1‖) ^ 2 *
        (‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖ *
          ‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖ *
          (‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) s‖⁻¹ *
            ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) s‖⁻¹)) := by
    have hw : 1 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hs
      linarith
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hs
      linarith
    have h := uniformMultiplier_eq_of_one_lt_re
      (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) ⟨s, hw⟩
    rw [inv_one] at h
    change uniformMultiplier (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) s = _ at h
    refine ⟨⟨s, hw⟩, rfl, ?_⟩
    rw [trivialMultiplier_eq hEeq (K + 3) hs0 hs1, h]
    simp only [norm_mul, norm_pow, norm_inv]
  -- The norm on the line `Re s = -k - 1/2`.
  have hleft (k : ℕ) (hk : k ≤ K) (s : ℂ) (hs : s.re = -(k : ℝ) - 1 / 2) :
      ∃ w : halfPlane, (3 / 2 : ℝ) ≤ (w : ℂ).re ∧
      ‖trivialMultiplier F E (K + 3) s‖ = (‖s‖ * ‖s - 1‖) ^ 2 *
        (Real.exp (a₁ * (2 * k + 2)) *
          (‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖ *
            ‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖) *
          (‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 2 - k)
              (s + 2 * ((k + 1 : ℕ) : ℂ))‖⁻¹ *
            ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 2 - k)
              (s + 2 * ((k + 1 : ℕ) : ℂ))‖⁻¹)) := by
    have hw : 1 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re, hs]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hre : (3 / 2 : ℝ) ≤ (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re, hs]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hKk : k + 1 + (K + 2 - k) = K + 3 := by omega
    have h := norm_uniformMultiplier_of_re_eq
      (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) k (K + 2 - k) hs ⟨1 - s, hw⟩ rfl
    rw [hKk, inv_one] at h
    refine ⟨⟨1 - s, hw⟩, hre, ?_⟩
    rw [trivialMultiplier_eq hEeq (K + 3) hs0 hs1, norm_mul, norm_pow, norm_mul, h]
  refine ⟨CL + CR, c₀ * c₀ / 16 / B ^ n, n, by positivity, by positivity,
    fun s hs1 hs2 ↦ ?_, fun s hs ↦ hfinal s ?_, fun k hk s hs ↦ hfinal s ?_⟩
  · -- Boundedness on the strip, by the Phragmén–Lindelöf principle.
    have hab : -(K : ℝ) - 1 / 2 < R := by linarith [Nat.cast_nonneg (α := ℝ) K]
    obtain ⟨M, hM⟩ := trivialMultiplier_isBigO (F := F) hEeq (K + 3) (-(K : ℝ) - 1 / 2) R hab
    have hl : ∀ z : ℂ, z.re = -(K : ℝ) - 1 / 2 → ‖trivialMultiplier F E (K + 3) z‖ ≤ CL + CR := by
      intro z hz
      obtain ⟨w, hwre, h⟩ := hleft K le_rfl z hz
      have hL := (hLD (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w hwre).2
      have hz'1 : 1 ≤ (z + 2 * ((K + 1 : ℕ) : ℂ)).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, hz]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) K]
      have hm2 : K + 2 - K = 2 := by omega
      rw [hm2] at h
      have hQ := le_norm_uniformShiftProd_one (F := F) (m := 2) le_rfl hz'1
      set z' : ℂ := z + 2 * ((K + 1 : ℕ) : ℂ) with hz'def
      have hz'n : 1 ≤ ‖z'‖ := hz'1.trans (Complex.re_le_norm z')
      have hzn : ‖z‖ ≤ (2 * (K : ℝ) + 3) * ‖z'‖ := by
        have h1 : z = z' - 2 * ((K + 1 : ℕ) : ℂ) := by rw [hz'def]; ring
        have h2 : ‖(2 : ℂ) * ((K + 1 : ℕ) : ℂ)‖ = 2 * ((K : ℝ) + 1) := by
          rw [norm_mul, Complex.norm_two, Complex.norm_natCast]
          push_cast
          ring
        have h3 := norm_sub_le z' (2 * ((K + 1 : ℕ) : ℂ))
        rw [← h1, h2] at h3
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      have hz1n : ‖z - 1‖ ≤ (2 * (K : ℝ) + 4) * ‖z'‖ := by
        have h3 := norm_sub_le z 1
        rw [norm_one] at h3
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      have hQpos : 0 < ‖z'‖ ^ 2 * δL := by positivity
      have hQinv : ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) 2 z'‖⁻¹ ≤
          (‖z'‖ ^ 2 * δL)⁻¹ := inv_anti₀ hQpos hQ
      have hE : Real.exp (a₁ * (2 * K + 2)) = E₁ := rfl
      rw [h, hE]
      have hstep : (‖z‖ * ‖z - 1‖) ^ 2 * (E₁ *
          (‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖ *
            ‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖) *
          (‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) 2 z'‖⁻¹ *
            ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) 2 z'‖⁻¹)) ≤
          (((2 * (K : ℝ) + 3) * ‖z'‖) * ((2 * (K : ℝ) + 4) * ‖z'‖)) ^ 2 * (E₁ * (D * D) *
            ((‖z'‖ ^ 2 * δL)⁻¹ * (‖z'‖ ^ 2 * δL)⁻¹)) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul hzn hz1n (norm_nonneg _) (by positivity)) 2)
          (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hL hL (norm_nonneg _) hD0.le)
            (Real.exp_pos _).le) (mul_le_mul hQinv hQinv (by positivity) (by positivity))
            (by positivity) (by positivity)) (by positivity) (by positivity)
      refine hstep.trans ?_
      have hz'0 : ‖z'‖ ≠ 0 := by linarith
      have heq : (((2 * (K : ℝ) + 3) * ‖z'‖) * ((2 * (K : ℝ) + 4) * ‖z'‖)) ^ 2 * (E₁ * (D * D) *
          ((‖z'‖ ^ 2 * δL)⁻¹ * (‖z'‖ ^ 2 * δL)⁻¹)) = CL := by
        dsimp only [CL]
        field_simp
      rw [heq]
      linarith
    have hr : ∀ z : ℂ, z.re = R → ‖trivialMultiplier F E (K + 3) z‖ ≤ CL + CR := by
      intro z hz
      obtain ⟨w, hwz, h⟩ := hright z (by linarith)
      have hL := (hLD (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w (by rw [hwz]; linarith)).2
      have hQ := le_norm_uniformShiftProd_one (F := F) (m := K + 3) (by omega) (z := z)
        (by linarith)
      have hzn : 1 ≤ ‖z‖ := by
        have := Complex.re_le_norm z
        linarith
      have hz1n : ‖z - 1‖ ≤ 2 * ‖z‖ := by
        have h3 := norm_sub_le z 1
        rw [norm_one] at h3
        linarith
      have hQpos : 0 < ‖z‖ ^ 2 * δR := by positivity
      have hQinv : ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) z‖⁻¹ ≤
          (‖z‖ ^ 2 * δR)⁻¹ := inv_anti₀ hQpos hQ
      rw [h]
      have hstep : (‖z‖ * ‖z - 1‖) ^ 2 *
          (‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖ *
            ‖finiteHeckeL (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w‖ *
          (‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) z‖⁻¹ *
            ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (K + 3) z‖⁻¹)) ≤
          (‖z‖ * (2 * ‖z‖)) ^ 2 * (D * D * ((‖z‖ ^ 2 * δR)⁻¹ * (‖z‖ ^ 2 * δR)⁻¹)) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hz1n (norm_nonneg _)) 2)
          (mul_le_mul (mul_le_mul hL hL (norm_nonneg _) hD0.le)
            (mul_le_mul hQinv hQinv (by positivity) (by positivity))
            (by positivity) (by positivity)) (by positivity) (by positivity)
      refine hstep.trans ?_
      have hz0 : ‖z‖ ≠ 0 := by linarith
      have heq : (‖z‖ * (2 * ‖z‖)) ^ 2 * (D * D * ((‖z‖ ^ 2 * δR)⁻¹ * (‖z‖ ^ 2 * δR)⁻¹)) =
          CR := by
        dsimp only [CR]
        field_simp
        ring
      rw [heq]
      linarith
    exact uniform_norm_le_of_strip hθ hab hM hl hr hs1 hs2
  · -- To the right of `3/2`.
    obtain ⟨w, hwz, h⟩ := hright s hs
    have hL := (hLD (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w (by rw [hwz]; exact hs)).1
    have hQ := hWle (K + 3) le_rfl s s le_rfl
    have hQpos : 0 < ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))
        (K + 3) s‖ :=
      lt_of_lt_of_le (by positivity) (le_norm_uniformShiftProd _ (K + 3) (s := s) (by linarith))
    have hsn : 1 ≤ ‖s‖ := by
      have := Complex.re_le_norm s
      linarith
    have hs1n : 1 / 2 ≤ ‖s - 1‖ := by
      have := Complex.re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re] at this
      linarith
    rw [h]
    refine mul_le_mul ?_ (mul_le_mul (mul_le_mul hL hL hc₀.le (norm_nonneg _))
      (mul_le_mul (inv_anti₀ hQpos hQ) (inv_anti₀ hQpos hQ) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)
    have h1 : (1 : ℝ) / 2 ≤ ‖s‖ * ‖s - 1‖ := by nlinarith
    calc (1 : ℝ) / 16 ≤ (1 / 2) ^ 2 := by norm_num
      _ ≤ (‖s‖ * ‖s - 1‖) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  · -- On the line `Re s = -k - 1/2`.
    obtain ⟨w, hwre, h⟩ := hleft k hk s hs
    have hL := (hLD (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) w hwre).1
    have hz1 : 1 ≤ (s + 2 * ((k + 1 : ℕ) : ℂ)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, hs]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hKk : ((k + 1 : ℕ) : ℝ) + ((K + 2 - k : ℕ) : ℝ) = ((K + 3 : ℕ) : ℝ) := by
      have : k + 1 + (K + 2 - k) = K + 3 := by omega
      exact_mod_cast this
    have hnorm : ‖s + 2 * ((k + 1 : ℕ) : ℂ)‖ + 2 * ((K + 2 - k : ℕ) : ℝ) ≤
        ‖s‖ + 2 * ((K + 3 : ℕ) : ℝ) := by
      have h1 : ‖(2 : ℂ) * ((k + 1 : ℕ) : ℂ)‖ = 2 * ((k + 1 : ℕ) : ℝ) := by
        rw [norm_mul, Complex.norm_two, Complex.norm_natCast]
      have h2 := norm_add_le s (2 * ((k + 1 : ℕ) : ℂ))
      rw [h1] at h2
      linarith
    have hQ := hWle (K + 2 - k) (by omega) s _ hnorm
    have hQpos : 0 < ‖uniformShiftProd (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))
        (K + 2 - k) (s + 2 * ((k + 1 : ℕ) : ℂ))‖ :=
      lt_of_lt_of_le (by positivity) (le_norm_uniformShiftProd _ (K + 2 - k) hz1)
    have hE : (1 : ℝ) ≤ Real.exp (a₁ * (2 * k + 2)) :=
      Real.one_le_exp (mul_nonneg ha₁ (by positivity))
    have hsn : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs] at this
      have h2 : (k : ℝ) + 1 / 2 ≤ |-(k : ℝ) - 1 / 2| := by
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs1n : 1 / 2 ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re, hs] at this
      have h2 : (k : ℝ) + 3 / 2 ≤ |-(k : ℝ) - 1 / 2 - 1| := by
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [h]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · have h1 : (1 : ℝ) / 4 ≤ ‖s‖ * ‖s - 1‖ := by nlinarith
      calc (1 : ℝ) / 16 = (1 / 4) ^ 2 := by norm_num
        _ ≤ (‖s‖ * ‖s - 1‖) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    · calc c₀ * c₀ * ((W s)⁻¹ * (W s)⁻¹) = 1 * (c₀ * c₀) * ((W s)⁻¹ * (W s)⁻¹) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul hE (mul_le_mul hL hL hc₀.le (norm_nonneg _))
            (by positivity) (Real.exp_pos _).le)
            (mul_le_mul (inv_anti₀ hQpos hQ) (inv_anti₀ hQpos hQ) (by positivity) (by positivity))
            (by positivity) (by positivity)

end TrivialCharacter

section Uniform

open Classical in
/-- The bounds for the multiplier with shift `2(K + 1)`, with every constant uniform in the
character: it is bounded on the strip `-K - 1/2 ≤ Re s ≤ R`, and bounded below by an inverse
power of `‖s‖ + X` to the right of `3/2` and on the lines `Re s = -k - 1/2`, `k ≤ K`, where `X`
bounds the archimedean parameters. -/
private theorem uniformMultiplier_bounds (F : Type*) [Field F] [NumberField F] (K : ℕ) {R : ℝ}
    (hR : 3 / 2 ≤ R) (A : ℝ) :
    ∃ (C c : ℝ) (n : ℕ), 0 < C ∧ 0 < c ∧ ∀ χ : PontryaginDual (IdeleClassGroup (𝓞 F) F),
      χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 →
      heckeLogDiscriminantConductor χ ≤ A →
        (∀ s : ℂ, -(K : ℝ) - 1 / 2 ≤ s.re → s.re ≤ R → ‖uniformMultiplier χ (K + 1) s‖ ≤ C) ∧
        ∀ X : ℝ, 1 ≤ X →
          (∀ w : InfinitePlace F, if hw : w.IsReal then
              ‖(realHeckeCharacter_parameters χ w hw).exists.choose.1‖ ≤ X
            else
              let p := (complexHeckeCharacter_parameters χ w
                (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
              ‖p.1‖ ≤ X ∧ (p.2.natAbs : ℝ) ≤ X) →
          (∀ s : ℂ, 3 / 2 ≤ s.re → c / (‖s‖ + X) ^ n ≤ ‖uniformMultiplier χ (K + 1) s‖) ∧
          (∀ k : ℕ, k ≤ K → ∀ s : ℂ, s.re = -(k : ℝ) - 1 / 2 →
            c / (‖s‖ + X) ^ n ≤ ‖uniformMultiplier χ (K + 1) s‖) := by
  obtain ⟨c₀, D, hc₀, -, hD1, hLD⟩ := uniform_norm_finiteHeckeL F (r := 3 / 2) (by norm_num)
  let N := Fintype.card (InfinitePlace F)
  let ε : ℝ := ((1 / (2 * Real.pi)) ^ (2 * (K + 1))) ^ N
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h1 : 1 / (2 * Real.pi) ≤ (1 : ℝ) := by
      rw [div_le_one (by positivity)]
      linarith [Real.two_le_pi]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) h1)
  let E : ℝ := Real.exp (A * (2 * K + 2))
  let C : ℝ := (E + 1) * (D * D) * (ε * ε)⁻¹
  have hD0 : 0 < D := by linarith
  have hC : 0 < C := by positivity
  let B : ℝ := 2 * ((K + 1 : ℕ) : ℝ) + 2
  have hB : 0 < B := by positivity
  let n : ℕ := 2 * (K + 1) * (N * 2)
  refine ⟨C, c₀ * c₀ / B ^ n, n, hC, by positivity, fun χ hχ hA ↦ ?_⟩
  have ha := heckeLogDiscriminantConductor_nonneg χ
  have hd := differentiable_uniformMultiplier hχ (K + 1)
  refine ⟨fun s hs1 hs2 ↦ ?_, fun X hX harch ↦ ?_⟩
  · -- Boundedness on the strip, by the Phragmén–Lindelöf principle.
    have hab : -(K : ℝ) - 1 / 2 < R := by linarith [Nat.cast_nonneg (α := ℝ) K]
    obtain ⟨M, hM⟩ := uniformMultiplier_isBigO hχ (K + 1) (-(K : ℝ) - 1 / 2) R hab
    have hleft : ∀ z : ℂ, z.re = -(K : ℝ) - 1 / 2 → ‖uniformMultiplier χ (K + 1) z‖ ≤ C := by
      intro z hz
      have hw : 1 < (1 - z).re := by
        rw [Complex.sub_re, Complex.one_re, hz]
        linarith [Nat.cast_nonneg (α := ℝ) K]
      have h := norm_uniformMultiplier_of_re_eq χ K 0 hz ⟨1 - z, hw⟩ rfl
      have hre : (3 / 2 : ℝ) ≤ (1 - z).re := by
        rw [Complex.sub_re, Complex.one_re, hz]
        linarith [Nat.cast_nonneg (α := ℝ) K]
      have hL1 := (hLD χ ⟨1 - z, hw⟩ hre).2
      have hL2 := (hLD χ⁻¹ ⟨1 - z, hw⟩ hre).2
      have hz1 : 1 ≤ (z + 2 * ((K + 1 : ℕ) : ℂ)).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, hz]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) K]
      have hQ1 := le_norm_uniformShiftProd χ 0 hz1
      have hQ2 := le_norm_uniformShiftProd χ⁻¹ 0 hz1
      simp only [mul_zero, pow_zero, one_pow] at hQ1 hQ2
      have hE : Real.exp (heckeLogDiscriminantConductor χ * (2 * K + 2)) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (by positivity))
      change ‖uniformMultiplier χ (K + 1) z‖ = _ at h
      rw [h]
      have hi1 := inv_le_one_of_one_le₀ hQ1
      have hi2 := inv_le_one_of_one_le₀ hQ2
      calc Real.exp (heckeLogDiscriminantConductor χ * (2 * K + 2)) *
            (‖finiteHeckeL χ ⟨1 - z, hw⟩‖ * ‖finiteHeckeL χ⁻¹ ⟨1 - z, hw⟩‖) *
            (‖uniformShiftProd χ 0 (z + 2 * ((K + 1 : ℕ) : ℂ))‖⁻¹ *
              ‖uniformShiftProd χ⁻¹ 0 (z + 2 * ((K + 1 : ℕ) : ℂ))‖⁻¹)
          ≤ E * (D * D) * (1 * 1) := by
            refine mul_le_mul (mul_le_mul hE (mul_le_mul hL1 hL2 (norm_nonneg _) hD0.le)
              (by positivity) (Real.exp_pos _).le)
              (mul_le_mul hi1 hi2 (by positivity) zero_le_one) (by positivity) (by positivity)
        _ ≤ C := by
            have h1 : (1 : ℝ) ≤ (ε * ε)⁻¹ :=
              (one_le_inv₀ (mul_pos hε hε)).mpr (by nlinarith)
            have h2 : 0 ≤ E * (D * D) := by positivity
            have h3 : 0 ≤ D * D := by positivity
            calc E * (D * D) * (1 * 1) ≤ (E + 1) * (D * D) * 1 := by nlinarith
              _ ≤ (E + 1) * (D * D) * (ε * ε)⁻¹ :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
    have hright : ∀ z : ℂ, z.re = R → ‖uniformMultiplier χ (K + 1) z‖ ≤ C := by
      intro z hz
      have hw : 1 < z.re := by linarith
      have hre : (3 / 2 : ℝ) ≤ z.re := by linarith
      have h := uniformMultiplier_eq_of_one_lt_re χ (K + 1) ⟨z, hw⟩
      change uniformMultiplier χ (K + 1) z = _ at h
      have hL1 := (hLD χ ⟨z, hw⟩ hre).2
      have hL2 := (hLD χ⁻¹ ⟨z, hw⟩ hre).2
      have hQ1 := le_norm_uniformShiftProd χ (K + 1) (s := z) (by linarith)
      have hQ2 := le_norm_uniformShiftProd χ⁻¹ (K + 1) (s := z) (by linarith)
      rw [h, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv]
      have hi1 : ‖uniformShiftProd χ (K + 1) z‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hQ1
      have hi2 : ‖uniformShiftProd χ⁻¹ (K + 1) z‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hQ2
      calc ‖finiteHeckeL χ ⟨z, hw⟩‖ * ‖finiteHeckeL χ⁻¹ ⟨z, hw⟩‖ *
            (‖uniformShiftProd χ (K + 1) z‖⁻¹ * ‖uniformShiftProd χ⁻¹ (K + 1) z‖⁻¹)
          ≤ D * D * (ε⁻¹ * ε⁻¹) :=
            mul_le_mul (mul_le_mul hL1 hL2 (norm_nonneg _) hD0.le)
              (mul_le_mul hi1 hi2 (by positivity) (by positivity)) (by positivity)
              (by positivity)
        _ = 1 * (D * D) * (ε * ε)⁻¹ := by rw [mul_inv]; ring
        _ ≤ C := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            linarith [Real.exp_pos (A * (2 * K + 2))]
    exact uniform_norm_le_of_strip hd hab hM hleft hright hs1 hs2
  · -- Lower bounds, from a bound for the products of the shift polynomials.
    have hY := norm_uniformGammaShift_le χ hX harch
    have hY' (v : InfinitePlace F) : ‖uniformGammaShift χ⁻¹ v‖ ≤ 2 * X := by
      rw [uniformGammaShift_inv, Complex.norm_conj]
      exact hY v
    -- One bound `W s` for all the products of shift polynomials that occur.
    let W (s : ℂ) : ℝ := ((‖s‖ + 2 * X + 2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1))) ^ N
    have hWpos (s : ℂ) : 0 < W s := by positivity
    have hWle (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
        (hψ : ∀ v, ‖uniformGammaShift ψ v‖ ≤ 2 * X) (m : ℕ) (hm : m ≤ K + 1) (s z : ℂ)
        (hz : ‖z‖ + 2 * (m : ℝ) ≤ ‖s‖ + 2 * ((K + 1 : ℕ) : ℝ)) :
        ‖uniformShiftProd ψ m z‖ ≤ W s := by
      refine (norm_uniformShiftProd_le ψ m z hψ).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have hbase : (1 : ℝ) ≤ ‖s‖ + 2 * X + 2 * ((K + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [norm_nonneg s, Nat.cast_nonneg (α := ℝ) K]
      calc (‖z‖ + 2 * X + 2 * (m : ℝ)) ^ (2 * m)
          ≤ (‖s‖ + 2 * X + 2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (‖s‖ + 2 * X + 2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) :=
            pow_le_pow_right₀ hbase (by omega)
    -- The final comparison of constants.
    have hfinal (s : ℂ) (h : c₀ * c₀ * ((W s)⁻¹ * (W s)⁻¹) ≤ ‖uniformMultiplier χ (K + 1) s‖) :
        c₀ * c₀ / B ^ n / (‖s‖ + X) ^ n ≤ ‖uniformMultiplier χ (K + 1) s‖ := by
      have ht : 0 < ‖s‖ + X := by linarith [norm_nonneg s]
      have hWB : W s ≤ ((B * (‖s‖ + X)) ^ (2 * (K + 1))) ^ N := by
        refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _) _
        have h1 : 2 * ((K + 1 : ℕ) : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) * X :=
          le_mul_of_one_le_right (by positivity) hX
        have h2 : 0 ≤ 2 * ((K + 1 : ℕ) : ℝ) * ‖s‖ := by positivity
        have h3 : 0 ≤ ‖s‖ := norm_nonneg s
        change ‖s‖ + 2 * X + 2 * ((K + 1 : ℕ) : ℝ) ≤ (2 * ((K + 1 : ℕ) : ℝ) + 2) * (‖s‖ + X)
        nlinarith
      have hpow : ((B * (‖s‖ + X)) ^ (2 * (K + 1))) ^ N *
          ((B * (‖s‖ + X)) ^ (2 * (K + 1))) ^ N =
          B ^ (2 * (K + 1) * (N * 2)) * (‖s‖ + X) ^ (2 * (K + 1) * (N * 2)) := by
        rw [← sq, ← pow_mul, ← pow_mul, mul_pow]
      have hWW : W s * W s ≤ B ^ n * (‖s‖ + X) ^ n :=
        (mul_le_mul hWB hWB (hWpos s).le (by positivity)).trans_eq hpow
      have hinv := mul_inv (W s) (W s)
      calc c₀ * c₀ / B ^ n / (‖s‖ + X) ^ n
          = c₀ * c₀ * (B ^ n * (‖s‖ + X) ^ n)⁻¹ := by rw [div_div, div_eq_mul_inv]
        _ ≤ c₀ * c₀ * (W s * W s)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos (hWpos s) (hWpos s)) hWW)
              (by positivity)
        _ = c₀ * c₀ * ((W s)⁻¹ * (W s)⁻¹) := by rw [hinv]
        _ ≤ ‖uniformMultiplier χ (K + 1) s‖ := h
    refine ⟨fun s hs ↦ hfinal s ?_, fun k hk s hs ↦ hfinal s ?_⟩
    · -- To the right of `3/2`.
      have hw : 1 < s.re := by linarith
      have h := uniformMultiplier_eq_of_one_lt_re χ (K + 1) ⟨s, hw⟩
      change uniformMultiplier χ (K + 1) s = _ at h
      have hL1 := (hLD χ ⟨s, hw⟩ hs).1
      have hL2 := (hLD χ⁻¹ ⟨s, hw⟩ hs).1
      have hQ1 := hWle χ hY (K + 1) le_rfl s s le_rfl
      have hQ2 := hWle χ⁻¹ hY' (K + 1) le_rfl s s le_rfl
      have hn1 : uniformShiftProd χ (K + 1) s ≠ 0 := by
        have := le_norm_uniformShiftProd χ (K + 1) (s := s) (by linarith)
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) this)
      have hn2 : uniformShiftProd χ⁻¹ (K + 1) s ≠ 0 := by
        have := le_norm_uniformShiftProd χ⁻¹ (K + 1) (s := s) (by linarith)
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) this)
      rw [h, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv]
      exact mul_le_mul (mul_le_mul hL1 hL2 hc₀.le (norm_nonneg _))
        (mul_le_mul (inv_anti₀ (norm_pos_iff.mpr hn1) hQ1) (inv_anti₀ (norm_pos_iff.mpr hn2) hQ2)
          (by positivity) (by positivity)) (by positivity) (by positivity)
    · -- On the line `Re s = -k - 1/2`.
      have hw : 1 < (1 - s).re := by
        rw [Complex.sub_re, Complex.one_re, hs]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hre : (3 / 2 : ℝ) ≤ (1 - s).re := by
        rw [Complex.sub_re, Complex.one_re, hs]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hKk : k + 1 + (K - k) = K + 1 := by omega
      have h := norm_uniformMultiplier_of_re_eq χ k (K - k) hs ⟨1 - s, hw⟩ rfl
      rw [hKk] at h
      have hL1 := (hLD χ ⟨1 - s, hw⟩ hre).1
      have hL2 := (hLD χ⁻¹ ⟨1 - s, hw⟩ hre).1
      have hz1 : 1 ≤ (s + 2 * ((k + 1 : ℕ) : ℂ)).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, hs]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnorm : ‖s + 2 * ((k + 1 : ℕ) : ℂ)‖ + 2 * ((K - k : ℕ) : ℝ) ≤
          ‖s‖ + 2 * ((K + 1 : ℕ) : ℝ) := by
        have h1 : ‖(2 : ℂ) * ((k + 1 : ℕ) : ℂ)‖ = 2 * ((k + 1 : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_two, Complex.norm_natCast]
        have h2 := norm_add_le s (2 * ((k + 1 : ℕ) : ℂ))
        rw [h1] at h2
        have h3 : ((k + 1 : ℕ) : ℝ) + ((K - k : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) := by
          exact_mod_cast hKk
        linarith
      have hQ1 := hWle χ hY (K - k) (by omega) s _ hnorm
      have hQ2 := hWle χ⁻¹ hY' (K - k) (by omega) s _ hnorm
      have hn1 : 0 < ‖uniformShiftProd χ (K - k) (s + 2 * ((k + 1 : ℕ) : ℂ))‖ :=
        lt_of_lt_of_le (by positivity) (le_norm_uniformShiftProd χ (K - k) hz1)
      have hn2 : 0 < ‖uniformShiftProd χ⁻¹ (K - k) (s + 2 * ((k + 1 : ℕ) : ℂ))‖ :=
        lt_of_lt_of_le (by positivity) (le_norm_uniformShiftProd χ⁻¹ (K - k) hz1)
      have hE : (1 : ℝ) ≤ Real.exp (heckeLogDiscriminantConductor χ * (2 * k + 2)) :=
        Real.one_le_exp (mul_nonneg ha (by positivity))
      rw [h]
      calc c₀ * c₀ * ((W s)⁻¹ * (W s)⁻¹) = 1 * (c₀ * c₀) * ((W s)⁻¹ * (W s)⁻¹) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul hE (mul_le_mul hL1 hL2 hc₀.le (norm_nonneg _))
            (by positivity) (Real.exp_pos _).le)
            (mul_le_mul (inv_anti₀ hn1 hQ1) (inv_anti₀ hn2 hQ2) (by positivity) (by positivity))
            (by positivity) (by positivity)

open Classical in
/-- The normalized completed product in the original coordinate is uniformly bounded on a wider strip. The auxiliary cluster estimates in Sec3_TraceClass use this form. -/
theorem exists_uniform_heckeMultiplier_prev (F : Type*) [Field F] [NumberField F] (K : ℕ) {R : ℝ}
    (hR : 3 / 2 ≤ R) (A : ℝ) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ χ : PontryaginDual (IdeleClassGroup (𝓞 F) F),
      χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 →
      heckeLogDiscriminantConductor χ ≤ A →
      ∃ ϑ : ℂ → ℂ, Differentiable ℂ ϑ ∧
        (∀ z : ℂ, (((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt ϑ z) ∧
        (∀ s : ℂ, -(K : ℝ) - 1 / 2 ≤ s.re → s.re ≤ R → ‖ϑ s‖ ≤ 1) ∧
        ∀ X : ℝ, 1 ≤ X →
          (∀ w : InfinitePlace F, if hw : w.IsReal then
              ‖(realHeckeCharacter_parameters χ w hw).exists.choose.1‖ ≤ X
            else
              let p := (complexHeckeCharacter_parameters χ w
                (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
              ‖p.1‖ ≤ X ∧ (p.2.natAbs : ℝ) ≤ X) →
          (∀ s : ℂ, 3 / 2 ≤ s.re → c / (‖s‖ + X) ^ n ≤ ‖ϑ s‖) ∧
          (∀ k : ℕ, k ≤ K → ∀ s : ℂ, s.re = -(k : ℝ) - 1 / 2 →
            c / (‖s‖ + X) ^ n ≤ ‖ϑ s‖) := by
  obtain ⟨C, c, n, hC, hc, h⟩ := uniformMultiplier_bounds F K hR A
  refine ⟨c / C, n, div_pos hc hC, fun χ hχ hA ↦ ?_⟩
  obtain ⟨hup, hlow⟩ := h χ hχ hA
  have hd := differentiable_uniformMultiplier hχ (K + 1)
  have hnorm (s : ℂ) : ‖((C⁻¹ : ℝ) : ℂ) * uniformMultiplier χ (K + 1) s‖ =
      C⁻¹ * ‖uniformMultiplier χ (K + 1) s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
  have hscale (s : ℂ) (X : ℝ) (hs : c / (‖s‖ + X) ^ n ≤ ‖uniformMultiplier χ (K + 1) s‖) :
      c / C / (‖s‖ + X) ^ n ≤ ‖((C⁻¹ : ℝ) : ℂ) * uniformMultiplier χ (K + 1) s‖ := by
    rw [hnorm, div_right_comm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hC.le)
  refine ⟨fun s ↦ ((C⁻¹ : ℝ) : ℂ) * uniformMultiplier χ (K + 1) s, hd.const_mul _, fun z ↦ ?_,
    fun s hs1 hs2 ↦ ?_, fun X hX harch ↦ ⟨fun s hs ↦ hscale s X ((hlow X hX harch).1 s hs),
      fun k hk s hs ↦ hscale s X ((hlow X hX harch).2 k hk s hs)⟩⟩
  · -- The order is that of the multiplier.
    have hmul := analyticOrderAt_mul (f := fun _ : ℂ ↦ ((C⁻¹ : ℝ) : ℂ))
      (g := uniformMultiplier χ (K + 1)) (z₀ := z) analyticAt_const (hd.analyticAt z)
    have hconst : analyticOrderAt (fun _ : ℂ ↦ ((C⁻¹ : ℝ) : ℂ)) z = 0 :=
      (analyticAt_const).analyticOrderAt_eq_zero.mpr
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero hC.ne'))
    rw [hconst, zero_add] at hmul
    have hfun : (fun s ↦ ((C⁻¹ : ℝ) : ℂ) * uniformMultiplier χ (K + 1) s) =
        (fun _ : ℂ ↦ ((C⁻¹ : ℝ) : ℂ)) * uniformMultiplier χ (K + 1) := rfl
    rw [hfun, hmul]
    exact uniformMultiplier_order hχ (K + 1) z
  · rw [hnorm, inv_mul_le_iff₀ hC, mul_one]
    exact hup s hs1 hs2

/-- Jensen's inequality for an entire comparison function that is bounded on a vertical strip
and bounded below, to the right of `3/2`, by `c / (‖s‖ + X) ^ n`: any finite set of points in
the closed disc of radius `ρ` around `2 + it` carries at most a constant times
`log (X + |t| + 2)` zeros of a function whose orders the comparison function dominates. -/
private theorem uniform_closedBall_zeros_le_log {Λ θ : ℂ → ℂ} (hΛ : MeromorphicOn Λ univ)
    (hθ : Differentiable ℂ θ)
    (hcmp : ∀ z, meromorphicOrderAt Λ z ≤ meromorphicOrderAt θ z) {ρ C₀ c X : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hC₀ : 0 < C₀) (hc : 0 < c) (hX : 1 ≤ X)
    (hup : ∀ s : ℂ, 1 - ρ ≤ s.re → s.re ≤ ρ + 3 → ‖θ s‖ ≤ C₀)
    (hlow : ∀ s : ℂ, 3 / 2 ≤ s.re → c / (‖s‖ + X) ^ n ≤ ‖θ s‖) (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ Metric.closedBall (⟨2, t⟩ : ℂ) ρ) :
    ∑ z ∈ S, (((meromorphicOrderAt Λ z).untop₀.toNat : ℕ) : ℝ) ≤
      (|Real.log C₀ - Real.log c| / Real.log 2 + n) / Real.log ((ρ + 1) / ρ) *
        Real.log (X + |t| + 2) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio : 1 < (ρ + 1) / ρ := by
    rw [lt_div_iff₀ hρ]
    linarith
  have hlogr : 0 < Real.log ((ρ + 1) / ρ) := Real.log_pos hratio
  -- The lower bound at the centre.
  have hcentre_re : (3 / 2 : ℝ) ≤ (⟨2, t⟩ : ℂ).re := by norm_num
  have hcentre_norm : ‖(⟨2, t⟩ : ℂ)‖ ≤ 2 + |t| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (⟨2, t⟩ : ℂ)
    change ‖(⟨2, t⟩ : ℂ)‖ ≤ |(2 : ℝ)| + |t| at h1
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have hbase : 0 < ‖(⟨2, t⟩ : ℂ)‖ + X := by linarith [norm_nonneg (⟨2, t⟩ : ℂ)]
  have hδ : 0 < c / (‖(⟨2, t⟩ : ℂ)‖ + X) ^ n := by positivity
  have hcentre := hlow ⟨2, t⟩ hcentre_re
  have hne : θ ⟨2, t⟩ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hcentre)
  -- The bound for the quotient on the larger disc.
  have hB : ∀ z ∈ Metric.closedBall (⟨2, t⟩ : ℂ) (ρ + 1),
      ‖θ z / θ ⟨2, t⟩‖ ≤ C₀ / (c / (‖(⟨2, t⟩ : ℂ)‖ + X) ^ n) := by
    intro z hz
    have hdist : ‖z - (⟨2, t⟩ : ℂ)‖ ≤ ρ + 1 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzr := (Complex.abs_re_le_norm _).trans hdist
    change |z.re - 2| ≤ ρ + 1 at hzr
    have h1 := (abs_le.mp hzr).1
    have h2 := (abs_le.mp hzr).2
    rw [norm_div]
    exact div_le_div₀ hC₀.le (hup z (by linarith) (by linarith)) hδ hcentre
  -- Jensen's inequality on the points where the function vanishes.
  have hJ := sum_divisor_le_log_of_disk_bound hΛ hcmp hρ (by linarith : ρ < ρ + 1)
    (fun z _ ↦ hθ.analyticAt z) hne hB
    (S.filter fun z ↦ 0 < MeromorphicOn.divisor Λ univ z)
    (fun z hz ↦ hS z (Finset.mem_filter.mp hz).1)
  rw [Finset.sum_filter] at hJ
  have htoNat (z : ℂ) : (((meromorphicOrderAt Λ z).untop₀.toNat : ℕ) : ℝ) =
      if 0 < MeromorphicOn.divisor Λ univ z then (MeromorphicOn.divisor Λ univ z : ℝ) else 0 := by
    rw [MeromorphicOn.divisor_apply hΛ (mem_univ z)]
    split_ifs with h0
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg h0.le]
    · rw [Int.toNat_eq_zero.mpr (not_lt.mp h0), Nat.cast_zero]
  rw [Finset.sum_congr rfl fun z _ ↦ htoNat z]
  refine hJ.trans ?_
  -- The logarithm of the bound is at most a constant times `log (X + |t| + 2)`.
  have hT : 2 ≤ X + |t| + 2 := by linarith [abs_nonneg t]
  have hlogT : Real.log 2 ≤ Real.log (X + |t| + 2) := Real.log_le_log two_pos hT
  have hlogbase : Real.log (‖(⟨2, t⟩ : ℂ)‖ + X) ≤ Real.log (X + |t| + 2) :=
    Real.log_le_log hbase (by linarith)
  have hlogB : Real.log (C₀ / (c / (‖(⟨2, t⟩ : ℂ)‖ + X) ^ n)) =
      Real.log C₀ - Real.log c + n * Real.log (‖(⟨2, t⟩ : ℂ)‖ + X) := by
    rw [Real.log_div hC₀.ne' hδ.ne', Real.log_div hc.ne' (pow_pos hbase n).ne', Real.log_pow]
    ring
  have hconst : Real.log C₀ - Real.log c ≤
      |Real.log C₀ - Real.log c| / Real.log 2 * Real.log (X + |t| + 2) := by
    refine (le_abs_self _).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogT (abs_nonneg _)
  rw [hlogB, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hlogr.le
  have h3 : (n : ℝ) * Real.log (‖(⟨2, t⟩ : ℂ)‖ + X) ≤ n * Real.log (X + |t| + 2) :=
    mul_le_mul_of_nonneg_left hlogbase (Nat.cast_nonneg n)
  linarith

open Classical in
/-- A disk of arbitrary radius and height has a logarithmic completed-zero count in terms of conductor and archimedean parameters. The auxiliary cluster estimates in Sec3_TraceClass use this form. -/
theorem continuedCompletedHeckeL_closedBall_zeros_le_log_uniform_prev (F : Type*) [Field F]
    [NumberField F] {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : PontryaginDual (IdeleClassGroup (𝓞 F) F),
      χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 →
      heckeLogDiscriminantConductor χ ≤ A →
      ∀ X : ℝ, 1 ≤ X →
        (∀ w : InfinitePlace F, if hw : w.IsReal then
            ‖(realHeckeCharacter_parameters χ w hw).exists.choose.1‖ ≤ X
          else
            let p := (complexHeckeCharacter_parameters χ w
              (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
            ‖p.1‖ ≤ X ∧ (p.2.natAbs : ℝ) ≤ X) →
        ∀ (t : ℝ) (S : Finset ℂ), (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, t⟩ : ℂ) ρ) →
          ∑ z ∈ S, (((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ) : ℝ) ≤
            C * Real.log (X + |t| + 2) := by
  let K := ⌈ρ⌉₊
  have hK : ρ ≤ K := Nat.le_ceil ρ
  obtain ⟨C₀, c, n, hC₀, hc, h⟩ := uniformMultiplier_bounds F K (R := ρ + 3) (by linarith) A
  have hratio : 1 < (ρ + 1) / ρ := by
    rw [lt_div_iff₀ hρ]
    linarith
  have hlogr : 0 < Real.log ((ρ + 1) / ρ) := Real.log_pos hratio
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(|Real.log C₀ - Real.log c| / Real.log 2 + n) / Real.log ((ρ + 1) / ρ),
    by positivity, fun χ hχ hA X hX harch t S hS ↦ ?_⟩
  obtain ⟨hup, hlow⟩ := h χ hχ hA
  exact uniform_closedBall_zeros_le_log (continuedCompletedHeckeL_spec χ).1.meromorphicOn
    (differentiable_uniformMultiplier hχ (K + 1)) (uniformMultiplier_meromorphicOrder hχ (K + 1))
    hρ hC₀ hc hX (fun s h1 h2 ↦ hup s (by linarith) h2) (hlow X hX harch).1 t S hS

/-- The normalized pole-cleared completed product for the trivial character is bounded on a wider strip. The auxiliary cluster estimates in Sec3_TraceClass use this form. -/
theorem exists_trivial_heckeMultiplier_prev (F : Type*) [Field F] [NumberField F] (K : ℕ) {R : ℝ}
    (hR : 3 / 2 ≤ R) :
    ∃ (c : ℝ) (n : ℕ) (ϑ : ℂ → ℂ), 0 < c ∧ Differentiable ℂ ϑ ∧
      (∀ z : ℂ, (((meromorphicOrderAt (continuedCompletedHeckeL
        (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))) z).untop₀.toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt ϑ z) ∧
      (∀ s : ℂ, -(K : ℝ) - 1 / 2 ≤ s.re → s.re ≤ R → ‖ϑ s‖ ≤ 1) ∧
      (∀ s : ℂ, 3 / 2 ≤ s.re → c / (‖s‖ + 1) ^ n ≤ ‖ϑ s‖) ∧
      (∀ k : ℕ, k ≤ K → ∀ s : ℂ, s.re = -(k : ℝ) - 1 / 2 → c / (‖s‖ + 1) ^ n ≤ ‖ϑ s‖) := by
  obtain ⟨E, hEd, hEeq⟩ := exists_trivial_entire F
  obtain ⟨C, c, n, hC, hc, hup, hr, hl⟩ := trivialMultiplier_bounds F K hR hEd hEeq
  have hd := differentiable_trivialMultiplier (F := F) hEd (K + 3)
  have hnorm (s : ℂ) : ‖((C⁻¹ : ℝ) : ℂ) * trivialMultiplier F E (K + 3) s‖ =
      C⁻¹ * ‖trivialMultiplier F E (K + 3) s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
  have hscale (s : ℂ) (hs : c / (‖s‖ + 1) ^ n ≤ ‖trivialMultiplier F E (K + 3) s‖) :
      c / C / (‖s‖ + 1) ^ n ≤ ‖((C⁻¹ : ℝ) : ℂ) * trivialMultiplier F E (K + 3) s‖ := by
    rw [hnorm, div_right_comm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hC.le)
  refine ⟨c / C, n, fun s ↦ ((C⁻¹ : ℝ) : ℂ) * trivialMultiplier F E (K + 3) s, div_pos hc hC,
    hd.const_mul _, fun z ↦ ?_, fun s hs1 hs2 ↦ ?_, fun s hs ↦ hscale s (hr s hs),
    fun k hk s hs ↦ hscale s (hl k hk s hs)⟩
  · have hmul := analyticOrderAt_mul (f := fun _ : ℂ ↦ ((C⁻¹ : ℝ) : ℂ))
      (g := trivialMultiplier F E (K + 3)) (z₀ := z) analyticAt_const (hd.analyticAt z)
    have hconst : analyticOrderAt (fun _ : ℂ ↦ ((C⁻¹ : ℝ) : ℂ)) z = 0 :=
      (analyticAt_const).analyticOrderAt_eq_zero.mpr
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero hC.ne'))
    rw [hconst, zero_add] at hmul
    have hfun : (fun s ↦ ((C⁻¹ : ℝ) : ℂ) * trivialMultiplier F E (K + 3) s) =
        (fun _ : ℂ ↦ ((C⁻¹ : ℝ) : ℂ)) * trivialMultiplier F E (K + 3) := rfl
    rw [hfun, hmul]
    exact toNat_untop₀_le_analyticOrderAt (hd.analyticAt z)
      (trivialMultiplier_meromorphicOrder hEd hEeq (K + 3) z)
  · rw [hnorm, inv_mul_le_iff₀ hC, mul_one]
    exact hup s hs1 hs2

/-- For the trivial character the completed-zero count holds for disks of arbitrary radius and height. The auxiliary cluster estimates in Sec3_TraceClass use this form. -/
theorem continuedCompletedHeckeL_one_closedBall_zeros_le_log_prev (F : Type*) [Field F]
    [NumberField F] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, t⟩ : ℂ) ρ) →
      ∑ z ∈ S, (((meromorphicOrderAt (continuedCompletedHeckeL
        (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))) z).untop₀.toNat : ℕ) : ℝ) ≤
        C * Real.log (1 + |t| + 2) := by
  let K := ⌈ρ⌉₊
  have hK : ρ ≤ K := Nat.le_ceil ρ
  obtain ⟨E, hEd, hEeq⟩ := exists_trivial_entire F
  obtain ⟨C₀, c, n, hC₀, hc, hup, hr, -⟩ :=
    trivialMultiplier_bounds F K (R := ρ + 3) (by linarith) hEd hEeq
  have hratio : 1 < (ρ + 1) / ρ := by
    rw [lt_div_iff₀ hρ]
    linarith
  have hlogr : 0 < Real.log ((ρ + 1) / ρ) := Real.log_pos hratio
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(|Real.log C₀ - Real.log c| / Real.log 2 + n) / Real.log ((ρ + 1) / ρ),
    by positivity, fun t S hS ↦ ?_⟩
  exact uniform_closedBall_zeros_le_log
    (continuedCompletedHeckeL_spec (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))).1.meromorphicOn
    (differentiable_trivialMultiplier (F := F) hEd (K + 3))
    (trivialMultiplier_meromorphicOrder hEd hEeq (K + 3)) hρ hC₀ hc le_rfl
    (fun s h1 h2 ↦ hup s (by linarith) h2) hr t S hS

/-- A multiplier in the variable `s`, bounded by one on a strip and bounded below on the lines
`Re s = -k - 1/2` and to the right of `3/2`, gives a multiplier in the variable `u = s - a` with
the same properties on `|Re u| ≤ W`, on `Re u = -(a + k + 1/2)` and for `Re u ≥ a + k + 1/2`. -/
private theorem heckeMultiplier_chart {Λ ϑ : ℂ → ℂ} (P : ℝ → Prop) (a : ℝ) {k K : ℕ}
    {W R c : ℝ} {n : ℕ} (hkK : k ≤ K) (hk : 3 / 2 ≤ 2 * a + k + 1 / 2)
    (hW1 : -(K : ℝ) - 1 / 2 ≤ a - |W|) (hW2 : a + |W| ≤ R) (hc : 0 < c)
    (hd : Differentiable ℂ ϑ)
    (hord : ∀ z : ℂ, (((meromorphicOrderAt Λ z).untop₀.toNat : ℕ) : ℕ∞) ≤ analyticOrderAt ϑ z)
    (hup : ∀ s : ℂ, -(K : ℝ) - 1 / 2 ≤ s.re → s.re ≤ R → ‖ϑ s‖ ≤ 1)
    (hlow : ∀ Y : ℝ, 1 ≤ Y → P Y →
      (∀ s : ℂ, 3 / 2 ≤ s.re → c / (‖s‖ + Y) ^ n ≤ ‖ϑ s‖) ∧
      (∀ k : ℕ, k ≤ K → ∀ s : ℂ, s.re = -(k : ℝ) - 1 / 2 → c / (‖s‖ + Y) ^ n ≤ ‖ϑ s‖)) :
    Differentiable ℂ (fun u : ℂ ↦ ϑ ((a : ℂ) + u)) ∧
      (∀ u : ℂ, (((meromorphicOrderAt Λ ((a : ℂ) + u)).untop₀.toNat : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun u : ℂ ↦ ϑ ((a : ℂ) + u)) u) ∧
      (∀ u : ℂ, |u.re| ≤ W → ‖ϑ ((a : ℂ) + u)‖ ≤ 1) ∧
      ∀ Y : ℝ, 1 ≤ Y → P Y →
        (∀ u : ℂ, a + k + 1 / 2 ≤ u.re →
          c / (1 + |a|) ^ n / (‖u‖ + Y) ^ n ≤ ‖ϑ ((a : ℂ) + u)‖) ∧
        (∀ u : ℂ, u.re = -(a + k + 1 / 2) →
          c / (1 + |a|) ^ n / (‖u‖ + Y) ^ n ≤ ‖ϑ ((a : ℂ) + u)‖) := by
  have hshift : Differentiable ℂ (fun u : ℂ ↦ (a : ℂ) + u) := differentiable_id.const_add _
  have hscale (u : ℂ) (Y : ℝ) (hY : 1 ≤ Y)
      (hu : c / (‖(a : ℂ) + u‖ + Y) ^ n ≤ ‖ϑ ((a : ℂ) + u)‖) :
      c / (1 + |a|) ^ n / (‖u‖ + Y) ^ n ≤ ‖ϑ ((a : ℂ) + u)‖ := by
    refine le_trans ?_ hu
    have h0 : 0 < ‖(a : ℂ) + u‖ + Y := by linarith [norm_nonneg ((a : ℂ) + u)]
    have h1 : ‖(a : ℂ) + u‖ + Y ≤ (1 + |a|) * (‖u‖ + Y) := by
      have h2 := norm_add_le (a : ℂ) u
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      nlinarith [abs_nonneg a, norm_nonneg u, mul_nonneg (abs_nonneg a) (norm_nonneg u)]
    rw [div_div, ← mul_pow]
    exact div_le_div_of_nonneg_left hc.le (pow_pos h0 n) (pow_le_pow_left₀ h0.le h1 n)
  refine ⟨hd.comp hshift, fun u ↦ ?_, fun u hu ↦ ?_,
    fun Y hY hP ↦ ⟨fun u hu ↦ hscale u Y hY ((hlow Y hY hP).1 _ ?_),
      fun u hu ↦ hscale u Y hY ((hlow Y hY hP).2 k hkK _ ?_)⟩⟩
  · have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := ϑ) (g := fun u : ℂ ↦ (a : ℂ) + u)
      (z₀ := u) (hshift.analyticAt u) (by
        have hderiv : deriv (fun u : ℂ ↦ (a : ℂ) + u) u = 1 := by
          simp
        rw [hderiv]
        exact one_ne_zero)
    change _ ≤ analyticOrderAt (ϑ ∘ fun u : ℂ ↦ (a : ℂ) + u) u
    rw [hcomp]
    exact hord _
  · have h1 := abs_le.mp hu
    refine hup _ ?_ ?_
    · simp only [Complex.add_re, Complex.ofReal_re]
      linarith [neg_abs_le W, le_abs_self W]
    · simp only [Complex.add_re, Complex.ofReal_re]
      linarith [le_abs_self W]
  · simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  · simp only [Complex.add_re, Complex.ofReal_re, hu]
    ring

open Classical in
/-- The product of two completed functions divided by shifted gamma factors has uniform bounds on a wider strip. The auxiliary cluster estimates in Sec3_TraceClass use this form. -/
theorem exists_uniform_heckeMultiplier_strip_of_line_prev (F : Type*) [Field F] [NumberField F]
    (a : ℝ) (k : ℕ) (hk : 3 / 2 ≤ 2 * a + k + 1 / 2) (W A : ℝ) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧
      ∀ χ : PontryaginDual (IdeleClassGroup (𝓞 F) F),
      χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 →
      heckeLogDiscriminantConductor χ ≤ A →
      ∃ ϑ : ℂ → ℂ, Differentiable ℂ ϑ ∧
        (∀ u : ℂ, (((meromorphicOrderAt (continuedCompletedHeckeL χ)
          ((a : ℂ) + u)).untop₀.toNat : ℕ) : ℕ∞) ≤ analyticOrderAt ϑ u) ∧
        (∀ u : ℂ, |u.re| ≤ W → ‖ϑ u‖ ≤ 1) ∧
        ∀ Y : ℝ, 1 ≤ Y →
          (∀ w : InfinitePlace F, if hw : w.IsReal then
              ‖(realHeckeCharacter_parameters χ w hw).exists.choose.1‖ ≤ Y
            else
              let p := (complexHeckeCharacter_parameters χ w
                (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
              ‖p.1‖ ≤ Y ∧ (p.2.natAbs : ℝ) ≤ Y) →
          (∀ u : ℂ, a + k + 1 / 2 ≤ u.re → c / (‖u‖ + Y) ^ n ≤ ‖ϑ u‖) ∧
          (∀ u : ℂ, u.re = -(a + k + 1 / 2) → c / (‖u‖ + Y) ^ n ≤ ‖ϑ u‖) := by
  let j : ℕ := ⌈|W| + |a|⌉₊
  have hj : |W| + |a| ≤ j := Nat.le_ceil _
  have hR : (3 / 2 : ℝ) ≤ |a| + |W| + 3 / 2 := by linarith [abs_nonneg a, abs_nonneg W]
  obtain ⟨c, n, hc, h⟩ := exists_uniform_heckeMultiplier_prev F (k + j) hR A
  have ha1 : 0 < 1 + |a| := by linarith [abs_nonneg a]
  refine ⟨c / (1 + |a|) ^ n, n, by positivity, fun χ hχ hA ↦ ?_⟩
  obtain ⟨ϑ, hd, hord, hup, hlow⟩ := h χ hχ hA
  have hW1 : -((k + j : ℕ) : ℝ) - 1 / 2 ≤ a - |W| := by
    push_cast
    linarith [neg_abs_le a, Nat.cast_nonneg (α := ℝ) k]
  have hW2 : a + |W| ≤ |a| + |W| + 3 / 2 := by linarith [le_abs_self a]
  exact ⟨fun u ↦ ϑ ((a : ℂ) + u), heckeMultiplier_chart
    (fun Y ↦ ∀ w : InfinitePlace F, if hw : w.IsReal then
        ‖(realHeckeCharacter_parameters χ w hw).exists.choose.1‖ ≤ Y
      else
        let p := (complexHeckeCharacter_parameters χ w
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
        ‖p.1‖ ≤ Y ∧ (p.2.natAbs : ℝ) ≤ Y)
    a (Nat.le_add_right k j) hk hW1 hW2 hc hd hord hup hlow⟩

/-- The pole-cleared completed product for the trivial character has normalized strip bounds. The auxiliary cluster estimates in Sec3_TraceClass use this form. -/
theorem exists_trivial_heckeMultiplier_strip_of_line_prev (F : Type*) [Field F] [NumberField F]
    (a : ℝ) (k : ℕ) (hk : 3 / 2 ≤ 2 * a + k + 1 / 2) (W : ℝ) :
    ∃ (c : ℝ) (n : ℕ) (ϑ : ℂ → ℂ), 0 < c ∧ Differentiable ℂ ϑ ∧
      (∀ u : ℂ, (((meromorphicOrderAt (continuedCompletedHeckeL
        (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F))) ((a : ℂ) + u)).untop₀.toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt ϑ u) ∧
      (∀ u : ℂ, |u.re| ≤ W → ‖ϑ u‖ ≤ 1) ∧
      (∀ u : ℂ, a + k + 1 / 2 ≤ u.re → c / (‖u‖ + 1) ^ n ≤ ‖ϑ u‖) ∧
      (∀ u : ℂ, u.re = -(a + k + 1 / 2) → c / (‖u‖ + 1) ^ n ≤ ‖ϑ u‖) := by
  let j : ℕ := ⌈|W| + |a|⌉₊
  have hj : |W| + |a| ≤ j := Nat.le_ceil _
  have hR : (3 / 2 : ℝ) ≤ |a| + |W| + 3 / 2 := by linarith [abs_nonneg a, abs_nonneg W]
  obtain ⟨c, n, ϑ, hc, hd, hord, hup, hr, hl⟩ := exists_trivial_heckeMultiplier_prev F (k + j) hR
  have ha1 : 0 < 1 + |a| := by linarith [abs_nonneg a]
  have hW1 : -((k + j : ℕ) : ℝ) - 1 / 2 ≤ a - |W| := by
    push_cast
    linarith [neg_abs_le a, Nat.cast_nonneg (α := ℝ) k]
  have hW2 : a + |W| ≤ |a| + |W| + 3 / 2 := by linarith [le_abs_self a]
  obtain ⟨h1, h2, h3, h4⟩ := heckeMultiplier_chart (fun Y ↦ Y = 1) a (Nat.le_add_right k j) hk
    hW1 hW2 hc hd hord hup (fun Y _ hY ↦ by
      subst hY
      exact ⟨hr, hl⟩)
  exact ⟨c / (1 + |a|) ^ n, n, fun u ↦ ϑ ((a : ℂ) + u), by positivity, h1, h2, h3,
    (h4 1 le_rfl rfl).1, (h4 1 le_rfl rfl).2⟩

end Uniform

section FiniteFactor

local notation "C₁" => (ideleClassNorm F).ker

/-- Paper: Notation 11.2.1.1, p. 592. The extension of a compact character
is trivial on the chosen continuous section of the norm. -/
def spectralSectionLift (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) :
    PontryaginDual C₁ →* PontryaginDual C𝔽 :=
  (exists_spectralBasepointChoice_monoidHom_of_normSection τ hτ).choose

/-- Paper: Notation 11.2.1.1, p. 592. The lift restricts to the prescribed character
on the norm-one classes and to one on the norm section. -/
theorem spectralSectionLift_spec (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) :
    IsSpectralBasepointChoice τ (fun ω ↦ spectralSectionLift τ hτ ω) :=
  (exists_spectralBasepointChoice_monoidHom_of_normSection τ hτ).choose_spec

/-- Paper: Theorem 11.3.2.1, p. 599. The finite Hecke factor in the shifted coordinate
uses the removable value at the canceled pole of the trivial character. -/
def spectralFiniteHeckeFactor (χ : PontryaginDual C𝔽) (a : ℝ) (z : ℂ) : ℂ :=
  (archRegularizedFiniteHeckeL χ
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
    (canonicalIdeleNormSection_rightInverse F)).val ((a : ℂ) + z)

open Classical in
/-- Paper: Theorem 11.3.2.1, p. 599. On the Euler-product half-plane the finite factor
is the finite L-function times a single pole-removing factor in the trivial mode. -/
theorem spectralFiniteHeckeFactor_euler (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (ω : PontryaginDual C₁) (a : ℝ) (z : ℂ) (hz : 1 < ((a : ℂ) + z).re) :
    spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω) a z =
      (if ω = 1 then (a : ℂ) + z - 1 else 1) *
        finiteHeckeL (spectralSectionLift τ hτ ω) ⟨(a : ℂ) + z, hz⟩ := by
  let χ := spectralSectionLift τ hτ ω
  let σ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F :=
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hσ : RightInverse σ (ideleNorm F) := canonicalIdeleNormSection_rightInverse F
  change (archRegularizedFiniteHeckeL χ σ hσ).val ((a : ℂ) + z) =
    (if ω = 1 then (a : ℂ) + z - 1 else 1) * finiteHeckeL χ ⟨(a : ℂ) + z, hz⟩
  rw [archRegularizedFiniteHeckeL_apply χ σ hσ ⟨(a : ℂ) + z, hz⟩]
  rw [show χ.comp _ = ω from (spectralSectionLift_spec τ hτ).2.1 ω]
  by_cases hω : ω = 1
  · have hχ : χ = 1 := by
      change spectralSectionLift τ hτ ω = 1
      rw [hω, map_one]
    have hphase := existsUnique_ideleNormSection_character_phase χ σ hσ
    have hzero : hphase.exists.choose = 0 := by
      apply hphase.unique hphase.exists.choose_spec
      intro t
      simp [hχ]
    simp [hω, hzero]; tauto
  · simp [hω]; tauto

/-- Paper: Theorem 11.3.2.1, p. 599. Coordinates for the free part of the dual of
the fixed compact level quotient. Its finite torsion subgroup is the kernel. -/
structure SpectralLevelLattice (F : Type*) [Field F] [NumberField F] where
  period : Subgroup (ideleClassNorm F).ker
  /-- The period group is the image of an open subgroup of the finite integral units. -/
  finiteLevel : ∃ V : Subgroup (finiteIntegralAdeles F)ˣ, IsOpen (V : Set (finiteIntegralAdeles F)ˣ) ∧
    ∀ u : (ideleClassNorm F).ker, u ∈ period ↔ ∃ v ∈ V, ∃ g : IdeleGroup (𝓞 F) F,
      g.val.1 = 1 ∧ g.val.2 = v.val.val ∧ QuotientGroup.mk g = u.val
  rank : ℕ
  coord : lcaAnnihilator period →* Multiplicative (Fin rank → ℤ)
  onto : Surjective coord
  finiteKer : Finite coord.ker

section LevelCoordinates

open IsDedekindDomain Topology
open scoped RestrictedProduct

/-- The inclusion of the finite integral unit group is a compact open embedding. -/
private theorem spectralLevel_finiteUnitEmbedding (F : Type*) [Field F] [NumberField F] :
    CompactSpace (finiteIntegralAdeles F)ˣ ∧ IsOpenEmbedding
      (Units.map (finiteIntegralAdeles F).subtype.toMonoidHom) := by
  classical
  let O := finiteIntegralAdeles F
  have hopen : IsOpen (O : Set (FiniteAdeleRing (𝓞 F) F)) := by
    rw [show (O : Set (FiniteAdeleRing (𝓞 F) F)) = {a | ∀ v, a v ∈ v.adicCompletionIntegers F}
      from Set.ext (mem_finiteIntegralAdeles_iff (F := F))]
    exact RestrictedProduct.isOpen_forall_mem (fun _ ↦ Valued.isOpen_valuationSubring _)
  have hc : IsCompact (O : Set (FiniteAdeleRing (𝓞 F) F)) := by
    have hLocal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
        IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
      have : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
      convert isCompact_closedBall (0 : v.adicCompletion F) 1 using 1
      ext x
      rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
        Metric.mem_closedBall, dist_zero_right, Valued.toNormedField.norm_le_one_iff]
    have hclosed : IsClosed (O : Set (FiniteAdeleRing (𝓞 F) F)) := by
      rw [show (O : Set (FiniteAdeleRing (𝓞 F) F)) =
        ⋂ v, {a | a v ∈ v.adicCompletionIntegers F} by
          ext a
          change a ∈ finiteIntegralAdeles F ↔ _
          rw [mem_finiteIntegralAdeles_iff]
          simp]
      exact isClosed_iInter fun v ↦ (hLocal v).isClosed.preimage (RestrictedProduct.continuous_eval v)
    rw [← hclosed.closure_eq]
    exact (isCompact_closure_restrictedProduct_iff
      (.of_forall fun v ↦ ⟨hLocal v, Valued.isOpen_valuationSubring _⟩)
      (O : Set (FiniteAdeleRing (𝓞 F) F))).mpr
        ⟨_, hLocal, .of_forall fun _ ↦ rfl, fun a hx ↦ (mem_finiteIntegralAdeles_iff _ a).mp hx⟩
  let : Fact (∀ v : HeightOneSpectrum (𝓞 F), IsOpen
      (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    ⟨fun v ↦ Valued.isOpen_valuationSubring _⟩
  let : T2Space (FiniteAdeleRing (𝓞 F) F) := by
    change T2Space (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F])
    infer_instance
  let : CompactSpace O := isCompact_iff_compactSpace.mp hc
  let : CompactSpace Oˣ := compactSpace_units_of_compactSpace O
  let j := Units.map O.subtype.toMonoidHom
  have hj : Continuous j := continuous_subtype_val.units_map _
  have hji : Injective j := Units.map_injective Subtype.val_injective
  refine ⟨inferInstance, ⟨(hj.isClosedEmbedding hji).isEmbedding, ?_⟩⟩
  change IsOpen (range j)
  have hrange : range j = (O.toSubmonoid.units : Set (FiniteAdeleRing (𝓞 F) F)ˣ) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val.property, u.inv.property⟩
    · intro hv
      exact ⟨O.toSubmonoid.unitsEquivUnitsType ⟨v, hv⟩, rfl⟩
  rw [hrange]
  exact Submonoid.isOpen_units hopen

open scoped Pointwise in
/-- An open homomorphism with a discrete kernel carries a neighborhood with no
nontrivial small cyclic subgroup to one with the same property. -/
private theorem spectralLevel_noSmallCyclicImage {A B : Type*}
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CommGroup B] [TopologicalSpace B]
    (f : A →* B) (hf : IsOpenMap f)
    {K W : Set A} (hK : K ∈ 𝓝 (1 : A)) (hW : W ∈ 𝓝 (1 : A))
    (hker : ∀ a ∈ K, f a = 1 → a = 1)
    (hpow : ∀ a : A, (∀ n : ℕ, a ^ (2 ^ n : ℕ) ∈ W) → a = 1) :
    ∃ U ∈ 𝓝 (1 : B), ∀ x : B, (∀ n : ℕ, x ^ n ∈ U) → x = 1 := by
  have hc : Continuous (fun p : A × A ↦ p.1 ^ (2 : ℕ) / p.2) :=
    (continuous_fst.pow 2).div' continuous_snd
  have hpre : {p : A × A | p.1 ^ (2 : ℕ) / p.2 ∈ K} ∈ 𝓝 (1, 1) :=
    hc.continuousAt.preimage_mem_nhds (by simpa only [one_pow, div_one] using hK)
  rw [nhds_prod_eq] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hpre
  let H := U ∩ V ∩ W
  have hH : H ∈ 𝓝 (1 : A) := inter_mem (inter_mem hU hV) hW
  refine ⟨f '' H, map_one f ▸ hf.image_mem_nhds hH, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ f '' H := by simpa only [pow_one] using hx 1
  obtain ⟨a, ha, ha'⟩ := hx₀
  have hHpow (n : ℕ) : a ^ (2 ^ n : ℕ) ∈ H := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      obtain ⟨b, hb, hb'⟩ := hx (2 ^ (n + 1))
      have he : f ((a ^ (2 ^ n : ℕ)) ^ (2 : ℕ) / b) = 1 := by
        rw [map_div, ← pow_mul, ← pow_succ, map_pow, ha', hb', div_self']
      have h := hker _ (hUV (show (a ^ (2 ^ n : ℕ), b) ∈ U ×ˢ V from ⟨ih.1.1, hb.1.2⟩)) he
      rw [pow_succ, pow_mul, div_eq_one.mp h]
      exact hb
  rw [← ha', hpow a (fun n ↦ (hHpow n).2), map_one]

/-- A complex number whose successive squares stay within distance 1/2 of one is one. -/
private theorem spectralLevel_arch_eq_one_of_squares (z : ℂ)
    (h : ∀ n : ℕ, ‖z ^ (2 ^ n : ℕ) - 1‖ ≤ 1 / 2) : z = 1 := by
  let b (n : ℕ) := ‖z ^ (2 ^ n : ℕ) - 1‖
  let S := range b
  have hSb : BddAbove S := ⟨1 / 2, forall_mem_range.mpr h⟩
  have hg (n : ℕ) : (3 / 2 : ℝ) * b n ≤ b (n + 1) := by
    let u := z ^ (2 ^ n : ℕ)
    have h1 : 3 / 2 ≤ ‖u + 1‖ := by
      have htri := norm_sub_le (u + 1) (u - 1)
      rw [show u + 1 - (u - 1) = (2 : ℂ) by ring, Complex.norm_two] at htri
      exact (show (3 / 2 : ℝ) ≤ 2 - ‖u - 1‖ by linarith [h n]).trans (sub_le_iff_le_add.mpr htri)
    calc
      _ ≤ ‖u + 1‖ * ‖u - 1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by
        dsimp only [b, u]
        rw [← norm_mul, pow_succ (2 : ℕ), pow_mul, pow_two, mul_self_sub_one]
  have hSup : sSup S ≤ sSup S / (3 / 2) := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)).2
    rw [mul_comm]
    exact (hg n).trans (le_csSup hSb ⟨n + 1, rfl⟩)
  have h0 : ‖z - 1‖ ≤ sSup S := by simpa [b] using le_csSup hSb (show b 0 ∈ S from ⟨0, rfl⟩)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h0.trans (by linarith)) (norm_nonneg _)))

/-- A norm-one archimedean idele whose successive squares have all coordinates
close to one is itself the identity. -/
private theorem spectralLevel_arch_noSmallCyclic (F : Type*) [Field F] [NumberField F]
    (x : (infiniteIdeleNorm F).ker)
    (hx : ∀ (n : ℕ) (v : InfinitePlace F),
      ‖InfinitePlace.Completion.extensionEmbedding v ((x ^ (2 ^ n : ℕ)).val.val v) - 1‖ < 1 / 2) :
    x = 1 := by
  apply Subtype.ext
  apply Units.ext
  funext v
  apply (InfinitePlace.Completion.isometry_extensionEmbedding v).injective
  change InfinitePlace.Completion.extensionEmbedding v (x.val.val v) =
    InfinitePlace.Completion.extensionEmbedding v 1
  rw [map_one]
  apply spectralLevel_arch_eq_one_of_squares
  intro n
  have hpow : InfinitePlace.Completion.extensionEmbedding v ((x ^ (2 ^ n : ℕ)).val.val v) =
      (InfinitePlace.Completion.extensionEmbedding v (x.val.val v)) ^ (2 ^ n : ℕ) := by
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    exact map_pow ((InfinitePlace.Completion.extensionEmbedding v).comp
      (Pi.evalRingHom InfinitePlace.Completion v)) _ _
  rw [← hpow]
  exact (hx n v).le

/-- A finitely generated abelian group's quotient by its finite torsion subgroup
has free integral coordinates. -/
private theorem spectralLevel_freeCoordinates (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (r : ℕ) (f : G →* Multiplicative (Fin r → ℤ)), Surjective f ∧ Finite f.ker := by
  let A := Additive G
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T := Submodule.torsion ℤ A
  let : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := A ⧸ T)
  let f := (b.equivFun.toLinearMap.comp T.mkQ).toAddMonoidHom.toMultiplicative
  refine ⟨r, f, b.equivFun.surjective.comp T.mkQ_surjective, ?_⟩
  have h (x : f.ker) : Additive.ofMul x.val ∈ T := by
    apply (Submodule.Quotient.mk_eq_zero T).mp
    apply b.equivFun.injective
    have hx := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp x.property)
    change b.equivFun (Submodule.Quotient.mk (Additive.ofMul x.val)) = 0 at hx
    exact hx.trans (map_zero b.equivFun).symm
  exact Finite.of_injective (fun x : f.ker ↦ (⟨Additive.ofMul x.val, h x⟩ : T))
    (fun _ _ hxy ↦ Subtype.ext (Additive.ofMul.injective (congrArg (fun y : T ↦ y.val) hxy)))

/-- Paper: Equation (11.3.0.1), p. 596. For each open subgroup of the finite integral
units, there is a lattice whose period is its image in the norm-one idele class group.
The compact Lie quotient in the proof of Theorem 11.3.2.1, p. 598, gives free coordinates
on the dual with finite kernel. -/
theorem exists_spectralLevelLattice_of_open_units (V : Subgroup (finiteIntegralAdeles F)ˣ)
    (hV : IsOpen (V : Set (finiteIntegralAdeles F)ˣ)) :
    ∃ L : SpectralLevelLattice F, ∀ u : C₁, u ∈ L.period ↔
      ∃ v ∈ V, ∃ g : IdeleGroup (𝓞 F) F,
        g.val.1 = 1 ∧ g.val.2 = v.val.val ∧ QuotientGroup.mk g = u.val := by
  classical
  let I := IdeleGroup (𝓞 F) F
  let M := FiniteAdeleRing (𝓞 F) F
  let O := finiteIntegralAdeles F
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) M
  let j := Units.map O.subtype.toMonoidHom
  obtain ⟨hOc, hj⟩ := spectralLevel_finiteUnitEmbedding F
  let : CompactSpace Oˣ := hOc
  let fromV : Oˣ →* I :=
    e.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp j)
  have hfromV (v : Oˣ) : ideleNorm F (fromV v) = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    rw [((ideleNorm_spec F).1 (fromV v)).2]
    have hval (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
        ‖(fromV v).val.2 w‖ = 1 := by
      apply Valued.toNormedField.norm_eq_one_iff.mpr
      let u := Units.map (RestrictedProduct.evalRingHom _ w).toMonoidHom (j v)
      exact (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one (a := u)).mp
        ⟨(mem_finiteIntegralAdeles_iff _ _).mp v.val.property w,
          (mem_finiteIntegralAdeles_iff _ _).mp v.inv.property w⟩
    simp only [hval, finprod_one, show (fromV v).val.1 = 1 from rfl, mul_one]
    change (∏ w : InfinitePlace F, ‖(1 : w.Completion)‖ ^ w.mult) = (1 : ℝ)
    simp
  let N := (ideleNorm F).ker
  let jV := fromV.codRestrict N hfromV
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  let q₁ : N →* C₁ :=
    (q.comp N.subtype).codRestrict _ fun x ↦ x.property
  have hq₁ : IsOpenMap q₁ :=
    QuotientGroup.isOpenMap_coe.restrictPreimage ((ideleClassNorm F).ker : Set C𝔽)
  let qV := q₁.comp jV
  have hqV : Continuous qV :=
    ((continuous_quotient_mk'.comp (e.symm.continuous.comp
      (continuous_const.prodMk hj.continuous))).subtype_mk _)
  let P := V.map qV
  have hP : IsCompact (P : Set C₁) := by
    change IsCompact (qV '' (V : Set Oˣ))
    exact (V.isClosed_of_isOpen hV).isCompact.image hqV
  have hmem (u : C₁) : u ∈ P ↔ ∃ v ∈ V, ∃ g : I,
      g.val.1 = 1 ∧ g.val.2 = v.val.val ∧ QuotientGroup.mk g = u.val := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, fromV v, rfl, rfl, rfl⟩
    · rintro ⟨v, hv, g, h₁, h₂, hg⟩
      have h : fromV v = g := Units.ext (Prod.ext h₁.symm h₂.symm)
      refine ⟨v, hv, Subtype.ext ?_⟩
      change q (fromV v) = u.val
      rw [h]
      exact hg
  let : T2Space C₁ := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let K := C₁ ⧸ P
  let : T1Space K := QuotientGroup.t1Space_iff.mpr hP.isClosed
  let p := QuotientGroup.mk' P
  let A := (infiniteIdeleNorm F).ker
  let fromA : (InfiniteAdeleRing F)ˣ →* I :=
    e.symm.toMonoidHom.comp (MonoidHom.inl _ _)
  have hfromA (a : (InfiniteAdeleRing F)ˣ) :
      ideleNorm F (fromA a) = infiniteIdeleNorm F a := (infiniteIdeleNorm_eq_global F a).symm
  let jA : A →* N := (fromA.comp A.subtype).codRestrict N fun a ↦
    (hfromA a.val).trans a.property
  let f : A →* K := p.comp (q₁.comp jA)
  have hpv {v : Oˣ} (hv : v ∈ V) : p (qV v) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem qV hv)
  have hf : IsOpenMap f := by
    intro U hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    let U' : Set N := (e ∘ Subtype.val) ⁻¹' (W ×ˢ (j '' (V : Set Oˣ)))
    have hU' : IsOpen U' :=
      (hW.prod (hj.isOpenMap _ hV)).preimage (e.continuous.comp continuous_subtype_val)
    have himage : f '' (Subtype.val ⁻¹' W : Set A) = p '' (q₁ '' U') := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨q₁ (jA a), ⟨jA a, ⟨?_, ⟨1, V.one_mem, ?_⟩⟩, rfl⟩, rfl⟩
        · change (e (e.symm (a.val, 1))).1 ∈ W
          rw [e.apply_symm_apply]
          exact ha
        · change j 1 = (e (e.symm (a.val, 1))).2
          rw [e.apply_symm_apply, map_one]
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        have hg' : (e g.val).1 ∈ W ∧ (e g.val).2 ∈ j '' (V : Set Oˣ) := hg
        obtain ⟨v, hv, he⟩ := hg'.2
        have hprod : fromA (e g.val).1 * fromV v = g.val := by
          apply e.injective
          rw [map_mul]
          change e (e.symm ((e g.val).1, 1)) * e (e.symm (1, j v)) = e g.val
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact Prod.ext (mul_one _) ((one_mul _).trans he)
        have hn : (e g.val).1 ∈ A := by
          rw [MonoidHom.mem_ker, ← hfromA]
          calc
            _ = ideleNorm F (fromA (e g.val).1) * ideleNorm F (fromV v) := by rw [hfromV, mul_one]
            _ = 1 := by rw [← map_mul, hprod]; exact g.property
        let a : A := ⟨(e g.val).1, hn⟩
        have hprod' : jA a * jV v = g := Subtype.ext hprod
        refine ⟨a, hg'.1, ?_⟩
        change p (q₁ (jA a)) = p (q₁ g)
        rw [← hprod', map_mul, map_mul, show p (q₁ (jV v)) = 1 from hpv hv, mul_one]
    rw [himage]
    exact QuotientGroup.isOpenMap_coe _ (hq₁ _ hU')
  let W : Set A := ⋂ w : InfinitePlace F,
    {a | ‖InfinitePlace.Completion.extensionEmbedding w (a.val.val w) - 1‖ < 1 / 2}
  have hW : W ∈ 𝓝 (1 : A) := by
    apply IsOpen.mem_nhds
    · exact isOpen_iInter_of_finite fun w ↦ isOpen_lt
        ((((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
          ((continuous_apply w).comp (Units.continuous_val.comp continuous_subtype_val))).sub continuous_const).norm)
        continuous_const
    · apply mem_iInter.mpr
      intro w
      change ‖InfinitePlace.Completion.extensionEmbedding w 1 - 1‖ < 1 / 2
      norm_num
  have hker (a : A) (ha : a ∈ W) (hfa : f a = 1) : a = 1 := by
    obtain ⟨v, hv, he⟩ : q₁ (jA a) ∈ P :=
      (QuotientGroup.eq_one_iff _).mp hfa
    have hq : q (fromA a.val / fromV v) = 1 := by
      rw [map_div, div_eq_one]
      exact (congrArg Subtype.val he).symm
    obtain ⟨d, hd⟩ := (QuotientGroup.eq_one_iff _).mp hq
    have hval : algebraMap F (AdeleRing (𝓞 F) F) (d : F) =
        (fromA a.val / fromV v).val := congrArg Units.val hd
    have hfst : (algebraMap F (AdeleRing (𝓞 F) F) (d : F)).1 = a.val.val := by
      exact (congrArg Prod.fst hval).trans (by change a.val.val * (1 : InfiniteAdeleRing F) = _; simp)
    have hsnd : (algebraMap F (AdeleRing (𝓞 F) F) (d : F)).2 = v.inv.val := by
      exact (congrArg Prod.snd hval).trans (by change (1 * v.inv.val : M) = _; simp)
    have hd₁ : (d : F) = 1 := by
      by_contra h
      let x : F := (d : F) - 1
      let dx := algebraMap F (AdeleRing (𝓞 F) F) x
      have hx : x ≠ 0 := sub_ne_zero.mpr h
      have hu : IsUnit dx := (isUnit_iff_ne_zero.mpr hx).map _
      have hdx : dx = algebraMap F (AdeleRing (𝓞 F) F) (d : F) - 1 := map_sub _ _ _
      have hdx₁ : dx.1 = a.val.val - 1 := by rw [hdx]; exact congrArg (· - 1) hfst
      have hdx₂ : dx.2 = (v.inv.val : M) - 1 := by rw [hdx]; exact congrArg (· - 1) hsnd
      have hi : ‖dx.1‖ < 1 := by
        rw [InfiniteAdeleRing.norm_def, ← Finset.prod_const_one]
        apply Finset.prod_lt_prod_of_nonempty₀ _ _ Finset.univ_nonempty
        · intro w hw
          exact pow_pos (norm_pos_iff.mpr
            ((Units.map (Pi.evalRingHom _ w).toMonoidHom (MulEquiv.prodUnits hu.unit).1).ne_zero)) _
        · intro w hw
          have haw := mem_iInter.mp ha w
          change ‖InfinitePlace.Completion.extensionEmbedding w (a.val.val w) - 1‖ < 1 / 2 at haw
          rw [hdx₁, Pi.sub_apply, Pi.one_apply]
          apply pow_lt_one₀ (norm_nonneg _) _ InfinitePlace.mult_ne_zero
          have hew := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            (map_zero _) (a.val.val w - 1)
          rw [map_sub, map_one] at hew
          rw [← hew]
          exact haw.trans (by norm_num)
      have hfin : ‖dx.2‖ ≤ 1 := by
        rw [FiniteAdeleRing.norm_eq_finprod_of_isUnit (Prod.isUnit_iff.mp hu).2,
          ← finprod_one (α := IsDedekindDomain.HeightOneSpectrum (𝓞 F))]
        refine finprod_le_finprod₀
          (FiniteAdeleRing.hasFiniteMulSupport_norm (MulEquiv.prodUnits hu.unit).2)
          (fun _ ↦ norm_nonneg _) hasFiniteMulSupport_one fun w ↦
            Valued.toNormedField.norm_le_one_iff.mpr ?_
        rw [hdx₂]
        exact (mem_finiteIntegralAdeles_iff _ _).mp
          (O.sub_mem v.inv.property O.one_mem) w
      have hnorm := AdeleRing.norm_algebraMap_eq_one_of_ne_zero hx
      change ‖dx‖ = 1 at hnorm
      rw [AdeleRing.norm_def] at hnorm
      exact (mul_le_of_le_one_right (by rw [InfiniteAdeleRing.norm_def]; positivity) hfin
        |>.trans_lt hi).ne hnorm
    apply Subtype.ext
    apply Units.ext
    simpa [hd₁] using hfst.symm
  obtain ⟨U, hU, hU₀⟩ := spectralLevel_noSmallCyclicImage f hf hW hW hker
    (fun a ha ↦ spectralLevel_arch_noSmallCyclic F a fun n w ↦ mem_iInter.mp (ha n) w)
  have hLie : IsLocallyEuclidean K := isLocallyEuclidean_of_noSmallCyclicSubgroups hU hU₀
  obtain ⟨χ, _⟩ := lcaQuotientDual_equiv_annihilator P hP.isClosed
  have hGen := isCompactlyGeneratedGroup_of_continuousMulEquiv χ
    (isCompactlyGeneratedGroup_dual_of_isLocallyEuclidean hLie)
  let : DiscreteTopology (lcaAnnihilator P) :=
    DiscreteTopology.of_continuous_injective χ.symm.continuous χ.symm.injective
  obtain ⟨B, _, hB, hgen⟩ := hGen
  let : Group.FG (lcaAnnihilator P) := Group.fg_iff.mpr ⟨B, hgen, hB.finite_of_discrete⟩
  obtain ⟨r, c, hc, hfin⟩ := spectralLevel_freeCoordinates (lcaAnnihilator P)
  exact ⟨⟨P, ⟨V, hV, hmem⟩, r, c, hc, hfin⟩, hmem⟩

end LevelCoordinates


/-- Paper: Theorem 11.3.2.1, p. 599. The parameter for growth and zero counts is
two plus the lattice norm of the compact character plus the absolute height. -/
def SpectralLevelLattice.height (L : SpectralLevelLattice F)
    (ω : lcaAnnihilator L.period) (t : ℝ) : ℝ :=
  2 + (∑ i, |((L.coord ω).toAdd i : ℝ)|) + |t|

/-- Paper: Theorem 11.3.2.1, p. 599. The trivial compact character contributes zero
to the lattice norm. -/
theorem SpectralLevelLattice.height_one (L : SpectralLevelLattice F) (t : ℝ) :
    L.height 1 t = 2 + |t| := by
  simp [SpectralLevelLattice.height]

/-- The finite factor is entire in every real shift. -/
private theorem spectralFiniteHeckeFactor_differentiable (χ : PontryaginDual C𝔽) (a : ℝ) :
    Differentiable ℂ (spectralFiniteHeckeFactor χ a) :=
  (archRegularizedFiniteHeckeL χ
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
    (canonicalIdeleNormSection_rightInverse F)).property.comp (differentiable_id.const_add _)

/-- On the Euler half-plane the factor for the identity character is the finite L-function
times the linear pole factor. -/
private theorem spectralFiniteHeckeFactor_one_euler (F : Type*) [Field F] [NumberField F]
    (z : ℂ) (hz : 1 < z.re) :
    spectralFiniteHeckeFactor (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) 0 z =
      (z - 1) * finiteHeckeL (F := F) 1 ⟨z, hz⟩ := by
  let τ : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
    ⟨(QuotientGroup.mk' _).comp (canonicalIdeleNormSection F),
      continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous F)⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  have h := spectralFiniteHeckeFactor_euler τ hτ 1 0 z
    (by simpa only [Complex.ofReal_zero, zero_add] using hz)
  rw [map_one, ite_eq_left rfl] at h
  simpa only [Complex.ofReal_zero, zero_add] using h

/-- An entire continuation is the normal form of any meromorphic function agreeing on
the Euler half-plane. -/
private theorem spectralFiniteHeckeFactor_eq_nf {D G : ℂ → ℂ} (hd : Differentiable ℂ D)
    (hG : MeromorphicOn G univ) (heq : ∀ z : ℂ, 1 < z.re → D z = G z) :
    D = toMeromorphicNFOn G univ :=
  (toMeromorphicNFOn_eq_self.mpr (fun z _ ↦ (hd.analyticAt z).meromorphicNFAt)).symm.trans
    (heckeEulerProductOutside_eq_finite_nf_eq D G
      (fun z _ ↦ (hd.analyticAt z).meromorphicAt) hG heq)

/-- The polynomial growth of an entire function at large height bounds it on the
whole closed strip after increasing the constant and rounding the exponent up. -/
private theorem spectralFiniteHeckeFactor_bound_of_isBigO {D : ℂ → ℂ} (hd : Continuous D)
    {b c M : ℝ} (hD : D =O[comap (abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Icc b c)] fun z ↦ |z.im| ^ M) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧
      ∀ z : ℂ, z.re ∈ Icc b c → ‖D z‖ ≤ C * (2 + |z.im|) ^ m := by
  obtain ⟨B, _, h⟩ := hD.exists_nonneg
  obtain ⟨T, hT⟩ := eventually_atTop.1 <| eventually_comap.1 <|
    (eventually_inf_principal.1 h.bound)
  let T₀ : ℝ := max 1 T
  let K := Complex.re ⁻¹' Icc b c ∩ Complex.im ⁻¹' Icc (-T₀) T₀
  have hK : IsCompact K :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  let m := ⌈M⌉₊
  let C := max 1 (max B B₀)
  refine ⟨C, m, le_max_left _ _, fun z hz ↦ ?_⟩
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hbase : (1 : ℝ) ≤ 2 + |z.im| := by linarith [abs_nonneg z.im]
  by_cases ht : T₀ ≤ |z.im|
  · have hi : 1 ≤ |z.im| := (le_max_left _ _).trans ht
    have hv := hT _ ((le_max_right _ _).trans ht) z rfl hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hv
    refine hv.trans (mul_le_mul ((le_max_left B B₀).trans (le_max_right _ _)) ?_
      (Real.rpow_nonneg (abs_nonneg _) _) hC)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hi (Nat.le_ceil _)).trans
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (Nat.cast_nonneg _))
  · have hzK : z ∈ K := ⟨hz, abs_le.mp (le_of_not_ge ht)⟩
    exact (hB₀ z hzK).trans (((le_max_right B B₀).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hC (one_le_pow₀ hbase)))

/-- The beta integral bounds ratios with a fixed positive real separation on a right
half-plane, uniformly in both the real and imaginary parts. -/
private theorem spectralFinite_gamma_ratio_positive (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ B > 0, ∀ w : ℂ, a ≤ w.re → ‖Complex.Gamma w / Complex.Gamma (w + d)‖ ≤ B := by
  let g (x : ℝ) : ℂ := (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((d : ℂ) - 1)
  have hg : IntervalIntegrable g volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hd)
  let B := ∫ x in Ioc (0 : ℝ) 1, ‖g x‖
  have hB : 0 ≤ B := integral_nonneg fun x ↦ norm_nonneg _
  have hΓ : 0 < ‖Complex.Gamma (d : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hd))
  refine ⟨1 + B / ‖Complex.Gamma (d : ℂ)‖, by positivity, fun w hw ↦ ?_⟩
  let f (x : ℝ) : ℂ := (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((d : ℂ) - 1)
  have hfw : 0 < w.re := ha.trans_le hw
  have hf : IntervalIntegrable f volume 0 1 :=
    Complex.betaIntegral_convergent hfw (by simpa using hd)
  have hβ : ‖Complex.betaIntegral w d‖ ≤ B := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    refine (norm_integral_le_integral_norm f).trans ?_
    apply integral_mono_ae hf.1.norm hg.1.norm
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    dsimp [f, g]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2
      (by simpa only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] using sub_le_sub_right hw 1))
      (norm_nonneg _)
  rw [Complex.betaIntegral_eq_Gamma_mul_div w d hfw (by simpa using hd),
    mul_comm (Complex.Gamma w), mul_div_assoc, norm_mul] at hβ
  exact ((le_div_iff₀ hΓ).mpr (by rwa [mul_comm])).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Factoring the conductor-independent real scaling of a local gamma quotient. -/
private theorem spectralFinite_norm_scaledGamma_div (q : ℝ) (hq : 0 < q) (u : ℂ) (r : ℝ) :
    ‖((q : ℂ) ^ (-u) * Complex.Gamma u) /
      ((q : ℂ) ^ (-(u + r)) * Complex.Gamma (u + r))‖ =
        q ^ r * ‖Complex.Gamma u / Complex.Gamma (u + r)‖ := by
  rw [mul_div_mul_comm, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hq,
    Complex.norm_cpow_eq_rpow_re_of_pos hq, ← Real.rpow_sub hq]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  ring_nf

/-- The reciprocal reflected gamma ratio is uniformly bounded on the left contour.
At each place the real shift belongs to the half-integer lattice, so the first
recurrence factor is bounded away from zero. -/
private theorem spectralFiniteHeckeFactor_gamma_bound (F : Type*) [Field F] [NumberField F] :
    ∃ B > 0, ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (s : ℂ), s.re = -1 / 4 →
      ‖heckeGammaFactor χ s / heckeGammaFactor χ⁻¹ (1 - s)‖ ≤ B := by
  classical
  obtain ⟨Br, hBr, hr⟩ := spectralFinite_gamma_ratio_positive (5 / 8) (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨Bc, hBc, hc⟩ := spectralFinite_gamma_ratio_positive (3 / 4) (1 / 2) (by norm_num) (by norm_num)
  let B := max (Real.pi ^ (3 / 4 : ℝ) * (7 * Br)) ((2 * Real.pi) ^ (3 / 2 : ℝ) * (4 * Bc))
  have hB : 0 < B := lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (by positivity))
  refine ⟨B ^ Fintype.card (InfinitePlace F), pow_pos hB _, fun χ s hs ↦ ?_⟩
  have hshift : 1 - 2 * s.re = (3 / 2 : ℝ) := by rw [hs]; norm_num
  rw [norm_div, norm_heckeGammaFactor_inv_one_sub, hshift, ← norm_div,
    heckeGammaFactor_eq_prod_uniformLocalGamma, heckeGammaFactor_eq_prod_uniformLocalGamma,
    ← Finset.prod_div_distrib, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
  let z := s + uniformGammaShift χ v
  have harg : s + ((3 / 2 : ℝ) : ℂ) + uniformGammaShift χ v = z + (3 / 2 : ℂ) := by
    dsimp only [z]
    push_cast
    ring
  rw [harg]
  change ‖uniformLocalGamma v z / uniformLocalGamma v (z + 3 / 2)‖ ≤ B
  by_cases hv : v.IsReal
  · let p := (realHeckeCharacter_parameters χ v hv).exists.choose
    have hp : p.1.re = 0 := (realHeckeCharacter_parameters χ v hv).exists.choose_spec.1
    let u := z / 2
    have hure : u.re = -1 / 8 + (p.2.val : ℝ) / 2 := by
      dsimp only [u, z, uniformGammaShift]
      simp only [dite_eq_left hv, Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re, hs]
      change (-1 / 4 + (p.1.re + (p.2.val : ℝ))) / 2 = _
      rw [hp]
      ring
    have hmin : -(1 / 8) ≤ u.re := by rw [hure]; linarith [Nat.cast_nonneg (α := ℝ) p.2.val]
    have habs : 1 / 8 ≤ ‖u‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm u)
      rw [hure]
      rcases Nat.eq_zero_or_pos p.2.val with h | h
      · rw [h]; norm_num
      · have h' : (1 : ℝ) ≤ p.2.val := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    have hne : u ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 8).trans_le habs)
    let w := u + (3 / 4 : ℂ)
    have hw : 0 < w.re := by
      have hr₀ : (3 / 4 : ℂ).re = 3 / 4 := by norm_num [Complex.div_ofNat_re]
      rw [Complex.add_re, hr₀]
      linarith
    have hwne : w ≠ 0 := fun e ↦ by rw [e, Complex.zero_re] at hw; exact (lt_irrefl _ hw)
    have hratio := hr (u + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)
    have hratio' : ‖Complex.Gamma u / Complex.Gamma w‖ ≤ 7 * Br := by
      have hEq : Complex.Gamma u / Complex.Gamma w =
          (w * (Complex.Gamma (u + 1) / Complex.Gamma (u + 1 + (3 / 4 : ℝ)))) / u := by
        rw [show u + 1 + ((3 / 4 : ℝ) : ℂ) = w + 1 by dsimp [w]; push_cast; ring,
          Complex.Gamma_add_one u hne, Complex.Gamma_add_one w hwne]
        field_simp [hne, hwne, Complex.Gamma_ne_zero_of_re_pos hw]
      have hwle : ‖w‖ ≤ 7 * ‖u‖ := by
        have h₀ : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by rw [norm_div]; norm_num
        have h₁ := norm_add_le u (3 / 4 : ℂ)
        rw [h₀] at h₁
        exact h₁.trans (by linarith)
      rw [hEq, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hne)]
      calc
        _ ≤ (7 * ‖u‖) * Br := mul_le_mul hwle hratio (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [uniformLocalGamma, hv, ite_true, Complex.Gammaℝ_def, neg_div]
    rw [show z / 2 = u from rfl, show (z + 3 / 2) / 2 = u + ((3 / 4 : ℝ) : ℂ) by
      dsimp [u]; push_cast; ring]
    have hw' : w = u + ((3 / 4 : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [hw'] at hratio'
    calc
      _ = Real.pi ^ (3 / 4 : ℝ) * ‖Complex.Gamma u / Complex.Gamma (u + (3 / 4 : ℝ))‖ := by
        exact spectralFinite_norm_scaledGamma_div Real.pi Real.pi_pos u (3 / 4)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hratio' (Real.rpow_nonneg Real.pi_pos.le _)).trans
        (le_max_left _ _)
  · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let p := (complexHeckeCharacter_parameters χ v hv').exists.choose
    have hp : p.1.re = 0 := (complexHeckeCharacter_parameters χ v hv').exists.choose_spec.1
    have hzre : z.re = -1 / 4 + (p.2.natAbs : ℝ) / 2 := by
      dsimp only [z, uniformGammaShift]
      simp only [dite_eq_right hv, Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re,
        hs, show ((complexHeckeCharacter_parameters χ v hv').exists.choose.1).re = 0 from hp, zero_add]
      rfl
    have hmin : -(1 / 4) ≤ z.re := by rw [hzre]; linarith [Nat.cast_nonneg (α := ℝ) p.2.natAbs]
    have habs : 1 / 4 ≤ ‖z‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm z)
      rw [hzre]
      rcases Nat.eq_zero_or_pos p.2.natAbs with h | h
      · rw [h]; norm_num
      · have h' : (1 : ℝ) ≤ p.2.natAbs := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    have hne : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le habs)
    have hratio := hc (z + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)
    have hratio' : ‖Complex.Gamma z / Complex.Gamma (z + (3 / 2 : ℝ))‖ ≤ 4 * Bc := by
      have hEq : Complex.Gamma z / Complex.Gamma (z + (3 / 2 : ℝ)) =
          (Complex.Gamma (z + 1) / Complex.Gamma (z + 1 + (1 / 2 : ℝ))) / z := by
        rw [show z + 1 + ((1 / 2 : ℝ) : ℂ) = z + ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_add_one z hne]
        field_simp [hne]
      rw [hEq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
      exact hratio.trans (by nlinarith [mul_nonneg hBc.le (sub_nonneg.mpr habs)])
    have hform (t : ℂ) : Complex.Gammaℂ t / 2 = ((2 * Real.pi : ℝ) : ℂ) ^ (-t) * Complex.Gamma t := by
      rw [Complex.Gammaℂ_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    simp only [uniformLocalGamma, hv, ite_false, hform]
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      spectralFinite_norm_scaledGamma_div _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hratio' (Real.rpow_nonneg (by positivity) _)).trans (le_max_right _ _)

/-- The real parts of the gamma arguments on the left contour miss all the poles. -/
private theorem spectralFinite_gamma_ne_zero_left (χ : PontryaginDual C𝔽)
    (s : ℂ) (hs : s.re = -1 / 4) : heckeGammaFactor χ s ≠ 0 := by
  classical
  rw [heckeGammaFactor_eq_prod_uniformLocalGamma]
  refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
  let z := s + uniformGammaShift χ v
  have hz : ∃ n : ℕ, z.re = -1 / 4 + (n : ℝ) / 2 := by
    by_cases hv : v.IsReal
    · let p := (realHeckeCharacter_parameters χ v hv).exists.choose
      have hp : p.1.re = 0 := (realHeckeCharacter_parameters χ v hv).exists.choose_spec.1
      refine ⟨2 * p.2.val, ?_⟩
      change (s + uniformGammaShift χ v).re = _
      simp only [uniformGammaShift, dite_eq_left hv, Complex.add_re, hs, Complex.natCast_re,
        show ((realHeckeCharacter_parameters χ v hv).exists.choose.1).re = 0 from hp, zero_add]
      push_cast
      ring
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let p := (complexHeckeCharacter_parameters χ v hv').exists.choose
      have hp : p.1.re = 0 := (complexHeckeCharacter_parameters χ v hv').exists.choose_spec.1
      refine ⟨p.2.natAbs, ?_⟩
      simpa [z, uniformGammaShift, hv, Complex.div_ofNat_re, hs, p] using hp
  obtain ⟨n, hn⟩ := hz
  have hne (k : ℕ) : z ≠ -(k : ℂ) := by
    intro h
    have he := congrArg Complex.re h
    simp only [hn, Complex.neg_re, Complex.natCast_re] at he
    have : ((2 * n + 4 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
    have hn' : 2 * n + 4 * k = 1 := by exact_mod_cast this
    omega
  change uniformLocalGamma v z ≠ 0
  by_cases hv : v.IsReal
  · simp only [uniformLocalGamma, hv, ite_true]
    intro h
    obtain ⟨k, hk⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    exact hne (2 * k) (by exact_mod_cast hk)
  · simp only [uniformLocalGamma, hv, ite_false, Complex.Gammaℂ_def]
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl hπ))) (Complex.Gamma_ne_zero hne)) two_ne_zero

/-- Paper: Theorem 11.3.2.1, p. 599. The trivial finite factor has polynomial growth
on fixed strips and a polynomial lower bound on the two contour sides. -/
theorem exists_trivial_heckeMultiplier (F : Type*) [Field F] [NumberField F] (b c : ℝ) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧
      let χ : PontryaginDual (IdeleClassGroup (𝓞 F) F) := 1
      let D := spectralFiniteHeckeFactor χ 0
      let q (t : ℝ) := 2 + |t|
      Differentiable ℂ D ∧
      (∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ∞) ≤
        analyticOrderAt D z) ∧
      (∀ z : ℂ, z.re ∈ Icc b c → ‖D z‖ ≤ C * q z.im ^ m) ∧
      ∀ z : ℂ, z.re = -1 / 4 ∨ z.re = 2 → 1 ≤ C * q z.im ^ m * ‖D z‖ := by
  let χ : PontryaginDual (IdeleClassGroup (𝓞 F) F) := 1
  let D := spectralFiniteHeckeFactor χ 0
  let q (t : ℝ) := 2 + |t|
  let Z := continuedCompletedHeckeL χ
  let P (z : ℂ) := z - 1
  let R (z : ℂ) := (heckeGammaFactor χ z)⁻¹
  have hd : Differentiable ℂ D := spectralFiniteHeckeFactor_differentiable χ 0
  have hA : Differentiable ℂ (P * R) :=
    (differentiable_id.sub_const 1).mul (differentiable_inv_heckeGammaFactor χ)
  have hZ := (continuedCompletedHeckeL_spec χ).1.meromorphicOn
  have hG : MeromorphicOn ((P * R) * Z) univ := fun z hz ↦
    (hA.analyticAt z).meromorphicAt.mul (hZ z hz)
  have hform : D = toMeromorphicNFOn ((P * R) * Z) univ := by
    apply spectralFiniteHeckeFactor_eq_nf hd hG
    intro z hz
    rw [show D z = _ from spectralFiniteHeckeFactor_one_euler F z hz]
    change P z * finiteHeckeL χ ⟨z, hz⟩ = P z * (heckeGammaFactor χ z)⁻¹ * Z z
    rw [show Z z = _ from (continuedCompletedHeckeL_spec χ).2 ⟨z, hz⟩]
    change _ = P z * (heckeGammaFactor χ z)⁻¹ *
      (heckeGammaFactor χ z * finiteHeckeL χ ⟨z, hz⟩)
    rw [mul_assoc, inv_mul_cancel_left₀ (heckeGammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hz))]
  have hord (z : ℂ) : ((meromorphicOrderAt Z z).untop₀.toNat : ℕ∞) ≤ analyticOrderAt D z := by
    apply toNat_untop₀_le_analyticOrderAt (hd.analyticAt z)
    rw [hform, meromorphicOrderAt_toMeromorphicNFOn hG (mem_univ z),
      meromorphicOrderAt_mul (hA.analyticAt z).meromorphicAt (hZ z (mem_univ z))]
    exact le_add_of_nonneg_left (hA.analyticAt z).meromorphicOrderAt_nonneg
  obtain ⟨L, hL, hSeries⟩ := finiteHeckeL_exists_continuation χ
  have hP : Differentiable ℂ P := differentiable_id.sub_const 1
  have hPL : MeromorphicOn (P * L) univ := fun z hz ↦
    (hP.analyticAt z).meromorphicAt.mul ((hL hz).meromorphicAt)
  have hDL : D = toMeromorphicNFOn (P * L) univ :=
    spectralFiniteHeckeFactor_eq_nf hd hPL fun z hz ↦ by
      rw [show D z = _ from spectralFiniteHeckeFactor_one_euler F z hz]
      change P z * finiteHeckeL χ ⟨z, hz⟩ = P z * L z
      rw [show L z = _ from hSeries ⟨z, hz⟩]
  let a := min b (c - 1)
  have hac : a < c := (min_le_right _ _).trans_lt (by linarith)
  let l := comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc a c)
  have ht : Tendsto (abs ∘ Complex.im) l atTop := tendsto_inf_left tendsto_comap
  obtain ⟨M, _, hM⟩ := finiteHeckeL_continuation_isBigO_rpow χ L hL hSeries a c hac
  have hPbig : P =O[l] fun z ↦ |z.im| := by
    refine Asymptotics.IsBigO.of_bound (|a| + |c| + 2) ?_
    filter_upwards [mem_inf_of_right (mem_principal_self (Complex.re ⁻¹' Icc a c)),
      ht.eventually_ge_atTop 1] with z hz ht
    change 1 ≤ |z.im| at ht
    have hre : |z.re| ≤ |a| + |c| := abs_le.mpr
      ⟨by linarith [hz.1, neg_abs_le a, abs_nonneg c],
        by linarith [hz.2, le_abs_self c, abs_nonneg a]⟩
    have hp := (norm_sub_le z (1 : ℂ)).trans
      (add_le_add_left (Complex.norm_le_abs_re_add_abs_im z) _)
    rw [norm_one] at hp
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change ‖z - 1‖ ≤ _
    exact hp.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ |a| + |c| + 1) (sub_nonneg.mpr ht)])
  have hDgrowth : D =O[l] fun z ↦ |z.im| ^ (1 + M) := by
    apply (hPbig.mul hM).congr'
    · filter_upwards [ht.eventually_ge_atTop 1] with z hi
      have hz : z ≠ 1 := fun he ↦ by
        change 1 ≤ |z.im| at hi
        rw [he, Complex.one_im, abs_zero] at hi
        norm_num at hi
      have hNF : MeromorphicNFAt (P * L) z :=
        (meromorphicNFAt_mul_iff_right (hP.analyticAt z) (sub_ne_zero.mpr hz)).2 (hL (mem_univ z))
      rw [hDL, toMeromorphicNFOn_eq_toMeromorphicNFAt hPL (mem_univ z),
        toMeromorphicNFAt_eq_self.mpr hNF]
      rfl
    · filter_upwards [ht.eventually_ge_atTop 1] with z hi
      have hi' : 0 < |z.im| := zero_lt_one.trans_le hi
      rw [Real.rpow_add hi', Real.rpow_one]
  obtain ⟨A, m, hA₀, hUp⟩ := spectralFiniteHeckeFactor_bound_of_isBigO hd.continuous hDgrowth
  obtain ⟨d, _, hd₀, _, _, hEuler⟩ := uniform_norm_finiteHeckeL F (r := 5 / 4) (by norm_num)
  obtain ⟨B, hB₀, hGamma⟩ := spectralFiniteHeckeFactor_gamma_bound F
  obtain ⟨ε, hε, hFE⟩ := completedHeckeL_functionalEquation_conductorScale_prev χ Z Z
    (continuedCompletedHeckeL_spec χ).1 (continuedCompletedHeckeL_spec χ).2
    (by simpa only [χ, inv_one] using (continuedCompletedHeckeL_spec χ).1)
    (by simpa only [χ, inv_one] using (continuedCompletedHeckeL_spec χ).2)
  let E := ‖ε‖ * Real.exp (heckeLogDiscriminantConductor χ * (-3 / 4))
  have hE : 0 < E := mul_pos (norm_pos_iff.mpr hε) (Real.exp_pos _)
  have hLow (z : ℂ) (hz : z.re = -1 / 4 ∨ z.re = 2) : min d (d / (E * B)) ≤ ‖D z‖ := by
    rcases hz with hleft | hright
    · have hr : (1 - z).re = 5 / 4 := by norm_num [Complex.sub_re, hleft]
      have hr₁ : 1 < (1 - z).re := by rw [hr]; norm_num
      have hne₀ : z ≠ 0 := by rintro rfl; norm_num at hleft
      have hne₁ : z ≠ 1 := by rintro rfl; norm_num at hleft
      have han : AnalyticAt ℂ Z z :=
        (uniform_trivial_poles F).1 z (by simp [hne₀, hne₁])
      have hDz : D z = P z * R z * Z z := by
        rw [hform, toMeromorphicNFOn_eq_toMeromorphicNFAt hG (mem_univ z),
          toMeromorphicNFAt_eq_self.mpr ((hA.analyticAt z).mul han).meromorphicNFAt]
        rfl
      have hγ : heckeGammaFactor χ z ≠ 0 := spectralFinite_gamma_ne_zero_left χ z hleft
      have hγ' := heckeGammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hr₁)
      let W := heckeGammaFactor χ z / heckeGammaFactor χ (1 - z)
      have hEq : D z * (ε * Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (z - 1 / 2)) * W) =
          P z * finiteHeckeL χ ⟨1 - z, hr₁⟩ := by
        rw [hDz]
        calc
          _ = P z * (ε * Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (z - 1 / 2)) * Z z) /
              heckeGammaFactor χ (1 - z) := by
            dsimp only [R, W]
            field_simp [hγ, hγ']
          _ = _ := by
            rw [← hFE z, show Z (1 - z) = _ from (continuedCompletedHeckeL_spec χ).2 ⟨1 - z, hr₁⟩]
            change P z * (heckeGammaFactor χ (1 - z) * finiteHeckeL χ ⟨1 - z, hr₁⟩) / _ = _
            field_simp [hγ']
      have hEqNorm := congrArg norm hEq
      have hRe : (z - 1 / 2).re = -3 / 4 := by norm_num [Complex.sub_re, Complex.div_re, hleft]
      simp only [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, hRe] at hEqNorm
      change ‖D z‖ * (E * ‖W‖) = ‖P z‖ * ‖finiteHeckeL χ ⟨1 - z, hr₁⟩‖ at hEqNorm
      have hPnorm : 1 ≤ ‖P z‖ := by
        have hb := Complex.abs_re_le_norm (P z)
        change |(z - 1).re| ≤ _ at hb
        rw [Complex.sub_re, Complex.one_re, hleft] at hb
        exact (show (1 : ℝ) ≤ |(-1 / 4 : ℝ) - 1| by norm_num).trans hb
      refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos hE hB₀)).mpr ?_)
      calc
        d ≤ ‖P z‖ * ‖finiteHeckeL χ ⟨1 - z, hr₁⟩‖ :=
          (hEuler χ ⟨1 - z, hr₁⟩ hr.ge).1.trans
            (le_mul_of_one_le_left (norm_nonneg _) hPnorm)
        _ = ‖D z‖ * (E * ‖W‖) := hEqNorm.symm
        _ ≤ ‖D z‖ * (E * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by simpa only [χ, inv_one] using hGamma χ z hleft) hE.le) (norm_nonneg _)
    · have hz₁ : 1 < z.re := by rw [hright]; norm_num
      have hPnorm : 1 ≤ ‖P z‖ := by
        simpa only [P, Complex.sub_re, Complex.one_re, hright, show (2 : ℝ) - 1 = 1 by norm_num,
          abs_one] using Complex.abs_re_le_norm (P z)
      rw [show D z = _ from spectralFiniteHeckeFactor_one_euler F z hz₁, norm_mul]
      exact (min_le_left _ _).trans ((hEuler χ ⟨z, hz₁⟩ (by rw [hright]; norm_num)).1.trans
        (le_mul_of_one_le_left (norm_nonneg _) hPnorm))
  let d₀ := min d (d / (E * B))
  have hd₀' : 0 < d₀ := lt_min hd₀ (div_pos hd₀ (mul_pos hE hB₀))
  let C := max A d₀⁻¹
  have hC : 0 < C := zero_lt_one.trans_le (hA₀.trans (le_max_left _ _))
  refine ⟨C, m, hC, hd, hord, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hUp z ⟨(min_le_left _ _).trans hz.1, hz.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hq : 1 ≤ q z.im ^ m := one_le_pow₀ (by dsimp [q]; linarith [abs_nonneg z.im])
    calc
      1 = d₀⁻¹ * d₀ := (inv_mul_cancel₀ hd₀'.ne').symm
      _ ≤ C * q z.im ^ m * ‖D z‖ := mul_le_mul
        ((le_max_right _ _).trans (le_mul_of_one_le_right hC.le hq)) (hLow z hz)
        hd₀'.le (by positivity)

section UniformFiniteFactors

/-- Lifts of the standard basis and the kernel give a finite generating set for the level
characters. The coefficients of the basis lifts are the given lattice coordinates. -/
private theorem spectralLevel_decomposition (L : SpectralLevelLattice F) :
    ∃ g : Fin L.rank → lcaAnnihilator L.period, ∀ ω : lcaAnnihilator L.period,
      ∃ κ : L.coord.ker, ω = κ.val * ∏ i, g i ^ (L.coord ω).toAdd i := by
  classical
  choose g hg using fun i : Fin L.rank ↦
    L.onto (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  refine ⟨g, fun ω ↦ ?_⟩
  let p := ∏ i, g i ^ (L.coord ω).toAdd i
  have hp : L.coord p = L.coord ω := by
    apply Multiplicative.toAdd.injective
    change (L.coord (∏ i, g i ^ (L.coord ω).toAdd i)).toAdd = _
    simp only [map_prod, map_zpow, hg, toAdd_prod, toAdd_zpow, toAdd_ofAdd]
    calc
      _ = ∑ i, Pi.single i ((L.coord ω).toAdd i) := by
        apply Finset.sum_congr rfl
        intro i _
        funext j
        by_cases h : j = i
        · subst j
          simp
        · simp [h]
      _ = _ := Finset.univ_sum_single _
  let κ := ω / p
  have hκ : κ ∈ L.coord.ker := by
    rw [MonoidHom.mem_ker]
    change L.coord (ω / p) = 1
    rw [map_div, hp, div_self']
  exact ⟨⟨κ, hκ⟩, (div_mul_cancel ω p).symm⟩

/-- At each finite place all characters generated by a finite family kill a common unit
subgroup. The maxima of the generating conductors give a finitely supported bound. -/
private theorem spectralFinite_conductor_of_generators
    (S : Finset (PontryaginDual C𝔽)) :
    ∃ A : ℝ, ∀ χ ∈ Subgroup.closure (S : Set (PontryaginDual C𝔽)),
      heckeLogDiscriminantConductor χ ≤ A := by
  classical
  let V := IsDedekindDomain.HeightOneSpectrum (𝓞 F)
  let q (v : V) : ℝ := v.asIdeal.absNorm
  let E (χ : PontryaginDual C𝔽) (v : V) : Set ℕ :=
    {n | ∀ u : (v.adicCompletion F)ˣ, ‖u.val‖ = 1 →
      ‖u.val - 1‖ ≤ q v ^ (-(n : ℤ)) → χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = 1}
  have hex (χ : PontryaginDual C𝔽) : ∃ n : V → ℕ, (Function.support n).Finite ∧
      ∀ v, IsLeast (E χ v) (n v) := exists_heckeConductorExponents χ
  choose n hn hleast using hex
  let N (v : V) := S.sup (fun η ↦ n η v)
  let T := S.biUnion (fun η ↦ (hn η).toFinset)
  have hN : (Function.support N).Finite := T.finite_toSet.subset (by
    intro v hv
    by_contra h
    apply hv
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro η hη
    apply Nat.le_zero.mpr
    by_contra hvη
    exact h (Finset.mem_biUnion.mpr ⟨η, hη, (hn η).mem_toFinset.mpr hvη⟩))
  have hq (v : V) : 1 ≤ q v := by
    change (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ)
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  refine ⟨Real.log (Int.natAbs (NumberField.discr F)) + ∑ᶠ v : V, Real.log (q v) * (N v : ℝ), ?_⟩
  intro χ hχ
  have hlevel (v : V) : N v ∈ E χ v := by
    intro u hu hclose
    let x := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
    let eval : PontryaginDual C𝔽 →* Circle := ⟨⟨fun η ↦ η x, rfl⟩, fun _ _ ↦ rfl⟩
    have hgen : (S : Set (PontryaginDual C𝔽)) ⊆ eval.ker := by
      intro η hη
      have hnη : n η v ≤ N v := Finset.le_sup (f := fun η ↦ n η v) hη
      have hpow : q v ^ (-(N v : ℤ)) ≤ q v ^ (-(n η v : ℤ)) :=
        zpow_le_zpow_right₀ (hq v) (neg_le_neg (by exact_mod_cast hnη))
      exact (hleast η v).1 u hu (hclose.trans hpow)
    exact (Subgroup.closure_le eval.ker).mpr hgen hχ
  let a (v : V) := sInf (E χ v)
  have hle (v : V) : a v ≤ N v := Nat.sInf_le (hlevel v)
  have hs (b : V → ℕ) (hb : ∀ v, b v ≤ N v) :
      (Function.support fun v ↦ Real.log (q v) * (b v : ℝ)).Finite := by
    apply hN.subset
    intro v hv hNv
    have hbv := Nat.eq_zero_of_le_zero ((hb v).trans_eq hNv)
    exact hv (by simp [hbv])
  change Real.log _ + ∑ᶠ v : V, Real.log (q v) * (a v : ℝ) ≤ _
  exact add_le_add_right (finsum_le_finsum (hs a hle) (hs N fun _ ↦ le_rfl)
    (fun v ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hle v) (Real.log_nonneg (hq v)))) _

/-- With lattice coordinates, the norm of any additive parameter grows at most linearly. -/
private theorem spectralLevel_parameter_bound {E : Type*} [SeminormedAddCommGroup E]
    (L : SpectralLevelLattice F) (p : lcaAnnihilator L.period →* Multiplicative E)
    (g : Fin L.rank → lcaAnnihilator L.period)
    (hg : ∀ ω : lcaAnnihilator L.period, ∃ κ : L.coord.ker,
      ω = κ.val * ∏ i, g i ^ (L.coord ω).toAdd i) :
    ∃ C ≥ (1 : ℝ), ∀ ω : lcaAnnihilator L.period, ‖(p ω).toAdd‖ ≤ C * L.height ω 0 := by
  classical
  let : Finite L.coord.ker := L.finiteKer
  let : Fintype L.coord.ker := Fintype.ofFinite _
  let A := ∑ i, ‖(p (g i)).toAdd‖
  let B := ∑ κ : L.coord.ker, ‖(p κ.val).toAdd‖
  let C := 1 + (A + B)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C, by dsimp only [C]; linarith, fun ω ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := hg ω
  have hκ' : ‖(p κ.val).toAdd‖ ≤ B :=
    Finset.single_le_sum (f := fun x : L.coord.ker ↦ ‖(p x.val).toAdd‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ κ)
  have hi (i : Fin L.rank) : ‖(p (g i)).toAdd‖ ≤ C :=
    (Finset.single_le_sum (f := fun i ↦ ‖(p (g i)).toAdd‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans (by dsimp only [C]; linarith)
  calc
    _ = ‖(p κ.val).toAdd + ∑ i, ((L.coord ω).toAdd i) • (p (g i)).toAdd‖ := by
      conv_lhs => rw [hκ]
      simp only [map_mul, map_prod, map_zpow, toAdd_mul, toAdd_prod,
        toAdd_zpow]
    _ ≤ B + ∑ i, |((L.coord ω).toAdd i : ℝ)| * C := by
      refine (norm_add_le _ _).trans (add_le_add hκ' ((norm_sum_le _ _).trans ?_))
      apply Finset.sum_le_sum
      intro i _
      refine (norm_zsmul_le _ _).trans ?_
      rw [Int.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)
    _ ≤ C * L.height ω 0 := by
      simp only [SpectralLevelLattice.height, abs_zero, add_zero, ← Finset.sum_mul, mul_add]
      have hBC : B ≤ 2 * C := by dsimp [C]; linarith
      linarith

/-- The imaginary exponent is additive under multiplication of real local characters. -/
private theorem spectralFinite_realParameter (v : InfinitePlace F) (hv : v.IsReal) :
    ∃ p : PontryaginDual C𝔽 →* Multiplicative ℂ, ∀ χ,
      (p χ).toAdd = (realHeckeCharacter_parameters χ v hv).exists.choose.1 := by
  refine ⟨MonoidHom.mk' (fun χ ↦ Multiplicative.ofAdd ((realHeckeCharacter_parameters χ v hv).exists.choose.1))
    (fun χ ψ ↦ by
      let hχ := realHeckeCharacter_parameters χ v hv
      let hψ := realHeckeCharacter_parameters ψ v hv
      let h := realHeckeCharacter_parameters (χ * ψ) v hv
      let p := hχ.exists.choose
      let q := hψ.exists.choose
      have hp := hχ.exists.choose_spec
      have hq := hψ.exists.choose_spec
      have he : h.exists.choose = (p.1 + q.1, p.2 + q.2) := by
        apply h.unique h.exists.choose_spec
        refine ⟨by rw [Complex.add_re, show p.1.re = 0 from hp.1, show q.1.re = 0 from hq.1, add_zero], fun x ↦ ?_⟩
        let u := Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toMonoidHom x
        let k (η : PontryaginDual C𝔽) := infinitePlaceRestriction F v (ideleClassNormTwist η 0) u
        have hk : k (χ * ψ) = k χ * k ψ := by
          let t := IdeleClassGroup.ofCompletion (𝓞 F) F v u
          change (((χ * ψ) t : Circle) : ℂ) * _ ^ (0 : ℂ) =
            ((χ t : ℂ) * _ ^ (0 : ℂ)) * ((ψ t : ℂ) * _ ^ (0 : ℂ))
          simp only [Complex.cpow_zero, mul_one]
          exact Circle.coe_mul (χ t) (ψ t)
        let ε := if 0 < (x : ℝ) then (1 : ℂ) else -1
        have hε : ε ^ (p.2 + q.2).val = ε ^ p.2.val * ε ^ q.2.val := by
          by_cases hx : 0 < (x : ℝ)
          · simp [ε, hx]
          · have h (i j : Fin 2) : (-1 : ℂ) ^ (i + j).val = (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val := by
              fin_cases i <;> fin_cases j <;> norm_num [Fin.add_def]
            simpa only [ε, ite_eq_right hx] using h p.2 q.2
        change k (χ * ψ) = (‖(x : ℝ)‖ : ℂ) ^ (p.1 + q.1) * ε ^ (p.2 + q.2).val
        rw [hk, show k χ = _ from hp.2 x, show k ψ = _ from hq.2 x, hε,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
        ring
      exact Multiplicative.toAdd.injective (congrArg Prod.fst he)), fun _ ↦ rfl⟩

/-- Both exponents are additive under multiplication of complex local characters. -/
private theorem spectralFinite_complexParameters (v : InfinitePlace F) (hv : v.IsComplex) :
    ∃ p : PontryaginDual C𝔽 →* Multiplicative (ℂ × ℤ), ∀ χ,
      (p χ).toAdd = (complexHeckeCharacter_parameters χ v hv).exists.choose := by
  refine ⟨MonoidHom.mk' (fun χ ↦ Multiplicative.ofAdd (complexHeckeCharacter_parameters χ v hv).exists.choose)
    (fun χ ψ ↦ by
      let hχ := complexHeckeCharacter_parameters χ v hv
      let hψ := complexHeckeCharacter_parameters ψ v hv
      let h := complexHeckeCharacter_parameters (χ * ψ) v hv
      let p := hχ.exists.choose
      let q := hψ.exists.choose
      have hp := hχ.exists.choose_spec
      have hq := hψ.exists.choose_spec
      apply Multiplicative.toAdd.injective
      change h.exists.choose = (p.1 + q.1, p.2 + q.2)
      apply h.unique h.exists.choose_spec
      refine ⟨by rw [Complex.add_re, show p.1.re = 0 from hp.1, show q.1.re = 0 from hq.1, add_zero], fun x ↦ ?_⟩
      let u := Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toMonoidHom x
      let k (η : PontryaginDual C𝔽) := infinitePlaceRestriction F v (ideleClassNormTwist η 0) u
      have hk : k (χ * ψ) = k χ * k ψ := by
        let t := IdeleClassGroup.ofCompletion (𝓞 F) F v u
        change (((χ * ψ) t : Circle) : ℂ) * _ ^ (0 : ℂ) =
          ((χ t : ℂ) * _ ^ (0 : ℂ)) * ((ψ t : ℂ) * _ ^ (0 : ℂ))
        simp only [Complex.cpow_zero, mul_one]
        exact Circle.coe_mul (χ t) (ψ t)
      change k (χ * ψ) = ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (p.1 + q.1) *
        ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ (p.2 + q.2)
      have hx := norm_ne_zero_iff.mpr x.ne_zero
      rw [hk, show k χ = _ from hp.2 x, show k ψ = _ from hq.2 x,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hx)),
        zpow_add₀ (div_ne_zero x.ne_zero (Complex.ofReal_ne_zero.mpr hx))]
      ring), fun _ ↦ rfl⟩

/-- A fixed level bounds the finite conductors and gives linear control of all gamma shifts
in its chosen lattice coordinates. -/
private theorem spectralLevel_characters_bounds
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (L : SpectralLevelLattice F) :
    ∃ A B : ℝ, 1 ≤ B ∧ ∀ ω : lcaAnnihilator L.period,
      let χ := spectralSectionLift τ hτ ω.val
      heckeLogDiscriminantConductor χ ≤ A ∧ ∀ v : InfinitePlace F,
        ‖uniformGammaShift χ v‖ ≤ B * L.height ω 0 := by
  classical
  obtain ⟨g, hg⟩ := spectralLevel_decomposition L
  let lift := (spectralSectionLift τ hτ).comp (lcaAnnihilator L.period).subtype
  let : Finite L.coord.ker := L.finiteKer
  let S : Set (PontryaginDual C𝔽) := range (fun i ↦ lift (g i)) ∪ range (fun κ : L.coord.ker ↦ lift κ.val)
  have hs : S.Finite := (finite_range _).union (finite_range _)
  obtain ⟨A, hA⟩ := spectralFinite_conductor_of_generators hs.toFinset
  have hAlift (ω : lcaAnnihilator L.period) : heckeLogDiscriminantConductor (lift ω) ≤ A := by
    apply hA
    rw [hs.coe_toFinset]
    obtain ⟨κ, hκ⟩ := hg ω
    rw [hκ, map_mul, map_prod]
    apply Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨κ, rfl⟩))
    exact Subgroup.prod_mem _ fun i _ ↦ by
      rw [map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) _
  have hplace (v : InfinitePlace F) : ∃ C ≥ (1 : ℝ), ∀ ω : lcaAnnihilator L.period,
      ‖uniformGammaShift (lift ω) v‖ ≤ (2 * C) * L.height ω 0 := by
    by_cases hv : v.IsReal
    · obtain ⟨p₀, hp₀⟩ := spectralFinite_realParameter v hv
      let p := p₀.comp lift
      obtain ⟨C, hC, hp⟩ := spectralLevel_parameter_bound L p g hg
      refine ⟨C, hC, fun ω ↦ ?_⟩
      have hp' := hp ω
      change ‖(p₀ (lift ω)).toAdd‖ ≤ _ at hp'
      rw [hp₀] at hp'
      have hq : 1 ≤ L.height ω 0 := by
        have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
          abs_nonneg ((L.coord ω).toAdd i : ℝ)
        simp only [SpectralLevelLattice.height, abs_zero, add_zero]; linarith
      have hpar : ((realHeckeCharacter_parameters (lift ω) v hv).exists.choose.2.val : ℝ) ≤ 1 :=
        by exact_mod_cast Nat.le_of_lt_succ (realHeckeCharacter_parameters (lift ω) v hv).exists.choose.2.isLt
      simp only [uniformGammaShift, dite_eq_left hv]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      nlinarith
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      obtain ⟨p₀, hp₀⟩ := spectralFinite_complexParameters v hv'
      let p := p₀.comp lift
      obtain ⟨C, hC, hp⟩ := spectralLevel_parameter_bound L p g hg
      refine ⟨C, hC, fun ω ↦ ?_⟩
      let r := (complexHeckeCharacter_parameters (lift ω) v hv').exists.choose
      have hp' : max ‖r.1‖ ‖r.2‖ ≤ C * L.height ω 0 := by
        have he := hp ω
        change ‖(p₀ (lift ω)).toAdd‖ ≤ _ at he
        rw [hp₀] at he
        exact he
      simp only [uniformGammaShift, dite_eq_right hv]
      change ‖r.1 + (r.2.natAbs : ℂ) / 2‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, Complex.norm_natCast, Complex.norm_two]
      have h1 := (le_max_left _ _).trans hp'
      have h2 : (r.2.natAbs : ℝ) ≤ C * L.height ω 0 := by
        simpa only [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using (le_max_right _ _).trans hp'
      linarith
  choose C hC hγ using hplace
  let B := 1 + ∑ v, 2 * C v
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ by linarith [hC v])
  refine ⟨A, B, hB, fun ω ↦ ⟨hAlift ω, fun v ↦ ?_⟩⟩
  have hq : 0 ≤ L.height ω 0 := by unfold SpectralLevelLattice.height; positivity
  refine (hγ v ω).trans (mul_le_mul_of_nonneg_right ?_ hq)
  exact (Finset.single_le_sum (f := fun v ↦ 2 * C v) (fun w _ ↦ by linarith [hC w])
    (Finset.mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial boundary estimates propagate across the strip after division by a
polynomial whose zero lies to the left of the strip. -/
private theorem spectralFinite_bound_strip_of_boundary {D : ℂ → ℂ} (hd : Differentiable ℂ D)
    {u v Q C : ℝ} (huv : u < v) (hQ : 2 ≤ Q) (hC : 0 < C) (m : ℕ) {M : ℝ}
    (hD : D =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Icc u v)]
      fun z ↦ |z.im| ^ M)
    (hbound : ∀ z : ℂ, z.re = u ∨ z.re = v → ‖D z‖ ≤ C * (Q + |z.im|) ^ m) :
    ∀ z : ℂ, z.re ∈ Icc u v → ‖D z‖ ≤ C * (2 * (v - u + 1)) ^ m * (Q + |z.im|) ^ m := by
  let P (z : ℂ) := z - ((u - Q : ℝ) : ℂ)
  let H (z : ℂ) := D z / P z ^ m
  have hre (z : ℂ) : (P z).re = z.re - (u - Q) := by simp [P]
  have him (z : ℂ) : (P z).im = z.im := by simp [P]
  have hlower (z : ℂ) : u ≤ z.re → Q + |z.im| ≤ 2 * ‖P z‖ := by
    intro hz
    have h₁ := Complex.abs_re_le_norm (P z)
    have h₂ := Complex.abs_im_le_norm (P z)
    rw [hre, abs_of_nonneg (by linarith)] at h₁
    rw [him] at h₂
    linarith
  have hpos (z : ℂ) (hz : u ≤ z.re) : 0 < ‖P z‖ := by
    linarith [hlower z hz, abs_nonneg z.im]
  let l := comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo u v)
  have htend : Tendsto (abs ∘ Complex.im) l atTop := tendsto_inf_left tendsto_comap
  have hH : H =O[l] D := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [htend.eventually_ge_atTop 1] with z hz
    change 1 ≤ |z.im| at hz
    have hP : 1 ≤ ‖P z‖ := hz.trans (by rw [← him z]; exact Complex.abs_im_le_norm _)
    exact (by
      rw [show H z = D z / P z ^ m from rfl, norm_div, norm_pow, one_mul]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hP))
  let t := Real.pi / (v - u) / 2
  have ht : 0 < t := by positivity
  have hGrowth := hH.trans (hD.mono (inf_le_inf_left _ (principal_mono.mpr
    (preimage_mono Ioo_subset_Icc_self))))
  have hExp := hGrowth.trans ((isLittleO_rpow_exp_pos_mul_atTop M ht).isBigO.comp_tendsto htend)
  have hDiff : DiffContOnCl ℂ H (Complex.re ⁻¹' Ioo u v) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hsub : closure (Complex.re ⁻¹' Ioo u v) ⊆ Complex.re ⁻¹' Icc u v :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)
    exact ((hd z).div (((differentiable_id.sub_const _).pow m) z)
      (pow_ne_zero _ (norm_pos_iff.mp (hpos z (hsub hz).1)))).differentiableWithinAt
  have hHB (z : ℂ) (hz : z.re = u ∨ z.re = v) : ‖H z‖ ≤ C * 2 ^ m := by
    have hzu : u ≤ z.re := hz.elim (fun h ↦ h.ge) (fun h ↦ h ▸ huv.le)
    rw [show H z = D z / P z ^ m from rfl, norm_div, norm_pow,
      div_le_iff₀ (pow_pos (hpos z hzu) _), mul_assoc, ← mul_pow]
    exact (hbound z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [abs_nonneg z.im]) (hlower z hzu) _) hC.le)
  intro z hz
  have hHZ := PhragmenLindelof.vertical_strip hDiff
    ⟨t, half_lt_self (by positivity), 1, hExp.trans (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun s ↦ by
        simp only [Function.comp_apply, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (t * |s.im|)])))⟩
    (fun s hs ↦ hHB s (Or.inl hs)) (fun s hs ↦ hHB s (Or.inr hs)) hz.1 hz.2
  rw [show H z = D z / P z ^ m from rfl, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (hpos z hz.1) _)] at hHZ
  have hQz : 1 ≤ Q + |z.im| := by linarith [abs_nonneg z.im]
  have hnorm : ‖P z‖ ≤ (v - u + 1) * (Q + |z.im|) := by
    have hn := Complex.norm_le_abs_re_add_abs_im (P z)
    rw [hre, him, abs_of_nonneg (by linarith [hz.1])] at hn
    exact hn.trans (by nlinarith [hz.2, mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr hQz)])
  refine hHZ.trans ?_
  calc
    _ ≤ (C * 2 ^ m) * ((v - u + 1) * (Q + |z.im|)) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity)
    _ = _ := by simp only [mul_pow]; ring

/-- The finite factor of a nontrivial norm-one character is the entire completed
continuation times the reciprocal gamma product. -/
private theorem spectralFiniteHeckeFactor_nontrivial_eq
    (χ : PontryaginDual C𝔽) (hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1)
    {D : ℂ → ℂ} (hd : Differentiable ℂ D) (hSeries : ∀ s : halfPlane, D s = finiteHeckeL χ s) :
    Differentiable ℂ (continuedCompletedHeckeL χ) ∧
      D = continuedCompletedHeckeL χ * fun z ↦ (heckeGammaFactor χ z)⁻¹ := by
  let Z := continuedCompletedHeckeL χ
  let R (z : ℂ) := (heckeGammaFactor χ z)⁻¹
  have hZ : Differentiable ℂ Z := completedHeckeL_continuation_entire χ Z
    (continuedCompletedHeckeL_spec χ).1 (continuedCompletedHeckeL_spec χ).2 hχ
  have hG : Differentiable ℂ (Z * R) := hZ.mul (differentiable_inv_heckeGammaFactor χ)
  refine ⟨hZ, ?_⟩
  rw [spectralFiniteHeckeFactor_eq_nf hd (fun z _ ↦ (hG.analyticAt z).meromorphicAt) ?_,
    toMeromorphicNFOn_eq_self.mpr (fun z _ ↦ (hG.analyticAt z).meromorphicNFAt)]
  intro z hz
  rw [show D z = _ from hSeries ⟨z, hz⟩]
  change finiteHeckeL χ ⟨z, hz⟩ = Z z * R z
  rw [show Z z = _ from (continuedCompletedHeckeL_spec χ).2 ⟨z, hz⟩]
  change _ = (heckeGammaFactor χ z * finiteHeckeL χ ⟨z, hz⟩) * (heckeGammaFactor χ z)⁻¹
  field_simp [heckeGammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hz)]

/-- On the left of zero, the norm identity from the functional equation isolates
the reflected Euler product and the reflected gamma quotient. -/
private theorem spectralFinite_norm_reflection (χ : PontryaginDual C𝔽)
    {D : ℂ → ℂ} (hD : D = continuedCompletedHeckeL χ * fun z ↦ (heckeGammaFactor χ z)⁻¹) :
    ∀ (z : ℂ) (hz : 1 < (1 - z).re),
      ‖D z‖ = Real.exp (heckeLogDiscriminantConductor χ * (1 / 2 - z.re)) *
        ‖finiteHeckeL χ⁻¹ ⟨1 - z, hz⟩‖ *
        (‖heckeGammaFactor χ⁻¹ (1 - z)‖ * ‖(heckeGammaFactor χ z)⁻¹‖) := by
  obtain ⟨n, _, hn⟩ := exists_heckeConductorExponents χ
  obtain ⟨ε, hε, hFE⟩ :
      ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ,
        continuedCompletedHeckeL χ⁻¹ (1 - s) =
          ε * Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (s - 1 / 2)) *
            continuedCompletedHeckeL χ s := by
    unfold heckeLogDiscriminantConductor
    refine completedHeckeL_continuation_conductor_of_isLeast χ
      (continuedCompletedHeckeL χ) (continuedCompletedHeckeL χ⁻¹)
      (continuedCompletedHeckeL_spec χ).1 (continuedCompletedHeckeL_spec χ).2
      (continuedCompletedHeckeL_spec χ⁻¹).1 (continuedCompletedHeckeL_spec χ⁻¹).2 _ ?_
    intro w
    rw [(hn w).csInf_eq]
    exact hn w
  intro z hz
  let W := ε * Complex.exp ((heckeLogDiscriminantConductor χ : ℂ) * (z - 1 / 2))
  have hW : W ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mp (by rw [hε]; norm_num)) (Complex.exp_ne_zero _)
  have heq : continuedCompletedHeckeL χ z = W⁻¹ * continuedCompletedHeckeL χ⁻¹ (1 - z) := by
    rw [hFE z]
    change _ = W⁻¹ * (W * continuedCompletedHeckeL χ z)
    rw [inv_mul_cancel_left₀ hW]
  have hWnorm : ‖W⁻¹‖ = Real.exp (heckeLogDiscriminantConductor χ * (1 / 2 - z.re)) := by
    have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num [Complex.div_ofNat_re]
    rw [norm_inv, show W = _ from rfl, norm_mul, hε, one_mul, Complex.norm_exp, ← Real.exp_neg,
      Complex.re_ofReal_mul, Complex.sub_re, hhalf]
    congr 1
    ring
  rw [hD, Pi.mul_apply, heq, (continuedCompletedHeckeL_spec χ⁻¹).2 ⟨1 - z, hz⟩]
  change ‖W⁻¹ * (heckeGammaFactor χ⁻¹ (1 - z) * finiteHeckeL χ⁻¹ ⟨1 - z, hz⟩) *
    (heckeGammaFactor χ z)⁻¹‖ = _
  simp only [norm_mul, hWnorm]
  ring

/-- At a negative half-integer real part the reflected gamma quotient agrees in
norm with the polynomial from the integer gamma recurrence. -/
private theorem spectralFinite_norm_reflection_poly (χ : PontryaginDual C𝔽) (k : ℕ)
    (s : ℂ) (hs : s.re = -(k : ℝ) - 1 / 2) :
    ‖heckeGammaFactor χ⁻¹ (1 - s)‖ * ‖(heckeGammaFactor χ s)⁻¹‖ =
      ‖uniformShiftProd χ (k + 1) s‖ := by
  have hShift : ((1 - 2 * s.re : ℝ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by
    rw [hs]
    push_cast
    ring
  have hne : heckeGammaFactor χ (s + 2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
    apply heckeGammaFactor_ne_zero_of_re_pos
    norm_num [Complex.add_re, Complex.mul_re, hs]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [norm_heckeGammaFactor_inv_one_sub, hShift, inv_heckeGammaFactor_eq χ (k + 1), norm_mul,
    ← mul_assoc, ← norm_mul, mul_inv_cancel₀ hne, norm_one, one_mul]

/-- Uniform strip and contour bounds for the finite factors with a conductor bound
and a linear bound on their archimedean shifts. -/
private theorem spectralFinite_uniform_nontrivial (F : Type*) [Field F] [NumberField F]
    (b c A B : ℝ) (hB : 1 ≤ B) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧
      ∀ (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F)) (D : ℂ → ℂ) (Q : ℝ), 2 ≤ Q →
        χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 →
        heckeLogDiscriminantConductor χ ≤ A →
        (∀ w : InfinitePlace F, ‖uniformGammaShift χ w‖ ≤ B * Q) →
        Differentiable ℂ D → (∀ s : halfPlane, D s = finiteHeckeL χ s) →
        (∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ∞) ≤
          analyticOrderAt D z) ∧
        (∀ z : ℂ, z.re ∈ Icc b c → ‖D z‖ ≤ C * (Q + |z.im|) ^ m) ∧
        ∀ z : ℂ, z.re = -1 / 4 ∨ z.re = 2 → 1 ≤ C * (Q + |z.im|) ^ m * ‖D z‖ := by
  let k := ⌈|b|⌉₊
  let u := -(k : ℝ) - 1 / 2
  let v := max c 2
  let m := (2 * (k + 1)) * Fintype.card (InfinitePlace F)
  let K := |u| + B + 2 * ((k + 1 : ℕ) : ℝ) + 1
  have hk := Nat.le_ceil |b|
  have hu : u ≤ b := by dsimp [u]; linarith [neg_abs_le b]
  have huv : u < v := by dsimp [u, v]; linarith [le_max_right c 2, Nat.cast_nonneg (α := ℝ) k]
  have hK : 0 < K := by dsimp [K]; linarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) (k + 1)]
  obtain ⟨d, L, hd, _, hL, hEuler⟩ := uniform_norm_finiteHeckeL F (r := 5 / 4) (by norm_num)
  obtain ⟨G, hG, hΓ⟩ := spectralFiniteHeckeFactor_gamma_bound F
  let T := max L (Real.exp (A * (1 / 2 - u)) * L * K ^ m)
  have hT : 0 < T := zero_lt_one.trans_le (hL.trans (le_max_left _ _))
  let C := max (T * (2 * (v - u + 1)) ^ m) (max d⁻¹ (G / d))
  have hC : 0 < C := (mul_pos hT (pow_pos (by linarith) _)).trans_le (le_max_left _ _)
  refine ⟨C, m, hC, fun χ D Q hQ hχ hA hBχ hD hSeries ↦ ?_⟩
  obtain ⟨hZ, hDprod⟩ := spectralFiniteHeckeFactor_nontrivial_eq χ hχ hD hSeries
  have hnormRef := spectralFinite_norm_reflection χ hDprod
  have hq (z : ℂ) : 1 ≤ Q + |z.im| := by linarith [abs_nonneg z.im]
  have hup (z : ℂ) (hz : z.re = u ∨ z.re = v) : ‖D z‖ ≤ T * (Q + |z.im|) ^ m := by
    rcases hz with hl | hr
    · have hre : (1 - z).re = (k : ℝ) + 3 / 2 := by
        rw [Complex.sub_re, Complex.one_re, hl]
        dsimp [u]
        ring
      have hr₁ : 5 / 4 ≤ (1 - z).re := by rw [hre]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hr₂ : 1 < (1 - z).re := (by norm_num : (1 : ℝ) < 5 / 4).trans_le hr₁
      rw [hnormRef z hr₂, spectralFinite_norm_reflection_poly χ k z hl, hl]
      have hExp : Real.exp (heckeLogDiscriminantConductor χ * (1 / 2 - u)) ≤
          Real.exp (A * (1 / 2 - u)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hA (by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) k]))
      have hpoly := norm_uniformShiftProd_le χ (k + 1) z (hBχ)
      rw [← pow_mul] at hpoly
      have hzN : ‖z‖ ≤ |u| + |z.im| := by
        simpa only [hl] using Complex.norm_le_abs_re_add_abs_im z
      have hn : ‖z‖ + B * Q + 2 * ((k + 1 : ℕ) : ℝ) ≤ K * (Q + |z.im|) := by
        have hK₁ : |u| + 2 * ((k + 1 : ℕ) : ℝ) + B + 1 ≤ K := by dsimp [K]; linarith
        calc
          _ ≤ (|u| + 2 * ((k + 1 : ℕ) : ℝ)) + (B * Q + |z.im|) := by linarith
          _ ≤ _ := by
            nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr (hq z)),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) (sub_nonneg.mpr (hq z)),
              mul_nonneg (sub_nonneg.mpr (show (0 : ℝ) ≤ B by linarith)) (abs_nonneg z.im),
              abs_nonneg z.im]
      have hpoly' : ‖uniformShiftProd χ (k + 1) z‖ ≤ K ^ m * (Q + |z.im|) ^ m := by
        rw [← mul_pow]
        exact hpoly.trans (pow_le_pow_left₀ (by positivity) hn _)
      have hL' := (hEuler χ⁻¹ ⟨1 - z, hr₂⟩ hr₁).2
      refine (mul_le_mul (mul_le_mul hExp hL' (norm_nonneg _) (Real.exp_pos _).le) hpoly'
        (norm_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hr₁ : 5 / 4 ≤ z.re := by rw [hr]; linarith [le_max_right c 2]
      have hr₂ : 1 < z.re := (by norm_num : (1 : ℝ) < 5 / 4).trans_le hr₁
      rw [show D z = _ from hSeries ⟨z, hr₂⟩]
      exact (hEuler χ ⟨z, hr₂⟩ hr₁).2.trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right hT.le (one_le_pow₀ (hq z))))
  obtain ⟨M, _, hM⟩ := finiteHeckeL_continuation_isBigO_rpow χ D
    (fun z _ ↦ (hD.analyticAt z).meromorphicNFAt) hSeries u v huv
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · apply toNat_untop₀_le_analyticOrderAt (hD.analyticAt z)
    rw [hDprod, meromorphicOrderAt_mul (hZ.analyticAt z).meromorphicAt
      ((differentiable_inv_heckeGammaFactor χ).analyticAt z).meromorphicAt]
    exact le_add_of_nonneg_right ((differentiable_inv_heckeGammaFactor χ).analyticAt z).meromorphicOrderAt_nonneg
  · have up := spectralFinite_bound_strip_of_boundary hD huv hQ hT m hM hup z
      ⟨hu.trans hz.1, hz.2.trans (le_max_left _ _)⟩
    exact up.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hq' : 1 ≤ (Q + |z.im|) ^ m := one_le_pow₀ (hq z)
    have hCq : C ≤ C * (Q + |z.im|) ^ m := le_mul_of_one_le_right hC.le hq'
    rcases hz with hl | hr
    · have h₁ : (1 - z).re = 5 / 4 := by norm_num [Complex.sub_re, hl]
      have h₂ : 1 < (1 - z).re := by rw [h₁]; norm_num
      have hγ := spectralFinite_gamma_ne_zero_left χ z hl
      have hJ := heckeGammaFactor_ne_zero_of_re_pos χ⁻¹ (zero_lt_one.trans h₂)
      let r := ‖heckeGammaFactor χ⁻¹ (1 - z)‖ * ‖(heckeGammaFactor χ z)⁻¹‖
      have hG' : 1 ≤ r * G := by
        have he : r * ‖heckeGammaFactor χ z / heckeGammaFactor χ⁻¹ (1 - z)‖ = 1 := by
          dsimp [r]
          rw [norm_inv, norm_div]
          field_simp [norm_ne_zero_iff.mpr hγ, norm_ne_zero_iff.mpr hJ]
        rw [← he]
        exact mul_le_mul_of_nonneg_left (hΓ χ z hl) (by positivity)
      have hExp : 1 ≤ Real.exp (heckeLogDiscriminantConductor χ * (1 / 2 - z.re)) :=
        Real.one_le_exp (mul_nonneg (heckeLogDiscriminantConductor_nonneg χ) (by rw [hl]; norm_num))
      have hd' : d * r ≤ ‖D z‖ := by
        rw [hnormRef z h₂]
        refine mul_le_mul_of_nonneg_right ((hEuler χ⁻¹ ⟨1 - z, h₂⟩ h₁.ge).1.trans ?_) (by positivity)
        exact le_mul_of_one_le_left (norm_nonneg _) hExp
      have hlower : 1 ≤ (G / d) * ‖D z‖ := by
        refine hG'.trans ?_
        calc
          r * G = (G / d) * (d * r) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)
      exact hlower.trans (mul_le_mul_of_nonneg_right
        ((le_max_right d⁻¹ (G / d)).trans ((le_max_right _ _).trans hCq)) (norm_nonneg _))
    · have hr₁ : 5 / 4 ≤ z.re := by rw [hr]; norm_num
      have hr₂ : 1 < z.re := by rw [hr]; norm_num
      have hd' : d ≤ ‖D z‖ := by
        rw [show D z = _ from hSeries ⟨z, hr₂⟩]
        exact (hEuler χ ⟨z, hr₂⟩ hr₁).1
      calc
        1 = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
        _ ≤ C * (Q + |z.im|) ^ m * ‖D z‖ := mul_le_mul
          ((le_max_left d⁻¹ (G / d)).trans ((le_max_right _ _).trans hCq)) hd' hd.le (by positivity)

end UniformFiniteFactors

/-- Paper: Theorem 11.3.2.1, p. 599. The fixed-level finite factor has polynomial growth
on fixed strips and a polynomial lower bound on the two contour sides. -/
theorem exists_uniform_heckeMultiplier (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (L : SpectralLevelLattice F) (b c : ℝ) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ ω : lcaAnnihilator L.period,
      let χ := spectralSectionLift τ hτ ω.val
      let D := spectralFiniteHeckeFactor χ 0
      let q := L.height ω
      Differentiable ℂ D ∧
      (∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ∞) ≤
        analyticOrderAt D z) ∧
      (∀ z : ℂ, z.re ∈ Icc b c → ‖D z‖ ≤ C * q z.im ^ m) ∧
      ∀ z : ℂ, z.re = -1 / 4 ∨ z.re = 2 → 1 ≤ C * q z.im ^ m * ‖D z‖ := by
  obtain ⟨A, B, hB, hchars⟩ := spectralLevel_characters_bounds τ hτ L
  obtain ⟨C₀, m₀, hC₀, h₀⟩ := spectralFinite_uniform_nontrivial F b c A B hB
  obtain ⟨Ct, mt, hCt, hdt, hot, hut, hlt⟩ := exists_trivial_heckeMultiplier F b c
  let C := max C₀ Ct
  let m := max m₀ mt
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hscale (q A₀ : ℝ) (n : ℕ) (hq : 1 ≤ q) (hA₀ : A₀ ≤ C) (hn : n ≤ m) :
      A₀ * q ^ n ≤ C * q ^ m :=
    mul_le_mul hA₀ (pow_le_pow_right₀ hq hn) (pow_nonneg (zero_le_one.trans hq) _) hC.le
  refine ⟨C, m, hC, fun ω ↦ ?_⟩
  by_cases hω : ω = 1
  · subst ω
    dsimp only
    rw [show spectralSectionLift τ hτ (1 : lcaAnnihilator L.period).val = 1 from map_one _]
    simp only [SpectralLevelLattice.height_one]
    refine ⟨hdt, hot, fun z hz ↦ (hut z hz).trans ?_, fun z hz ↦ (hlt z hz).trans ?_⟩
    · exact hscale _ _ _ (by linarith [abs_nonneg z.im]) (le_max_right _ _) (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right
        (hscale _ _ _ (by linarith [abs_nonneg z.im]) (le_max_right _ _) (le_max_right _ _))
        (norm_nonneg _)
  · let χ := spectralSectionLift τ hτ ω.val
    let D := spectralFiniteHeckeFactor χ 0
    let Q := 2 + ∑ i, |((L.coord ω).toAdd i : ℝ)|
    have hQ : 2 ≤ Q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hQt (t : ℝ) : L.height ω t = Q + |t| := rfl
    have hQ₀ : L.height ω 0 = Q := by rw [hQt, abs_zero, add_zero]
    have hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 := by
      intro he
      apply hω
      apply Subtype.ext
      apply PontryaginDual.ext
      intro u
      exact (DFunLike.congr_fun ((spectralSectionLift_spec τ hτ).2.1 ω.val) u).symm.trans
        (DFunLike.congr_fun he u)
    have hω' : ω.val ≠ 1 := fun h ↦ hω (Subtype.ext h)
    have hD : Differentiable ℂ D := spectralFiniteHeckeFactor_differentiable χ 0
    have hE (s : halfPlane) : D s = finiteHeckeL χ s := by
      have hz : 1 < ((0 : ℝ) + (s : ℂ)).re := by
        simpa only [Complex.ofReal_zero, zero_add] using (show 1 < (s : ℂ).re from s.property)
      have h := spectralFiniteHeckeFactor_euler τ hτ ω.val 0 s hz
      rw [ite_eq_right hω'] at h
      have h' : D s = 1 * finiteHeckeL χ ⟨(0 : ℝ) + (s : ℂ), hz⟩ := h
      simpa only [Complex.ofReal_zero, zero_add, one_mul] using h'
    obtain ⟨hA, harch⟩ := hchars ω
    obtain ⟨ho, hu, hl⟩ := h₀ χ D Q hQ hχ hA (fun w ↦ hQ₀ ▸ harch w) hD hE
    refine ⟨hD, ho, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · change ‖D z‖ ≤ C * (L.height ω z.im) ^ m
      rw [hQt]
      exact (hu z hz).trans (hscale _ _ _ (by linarith [abs_nonneg z.im]) (le_max_left _ _) (le_max_left _ _))
    · change 1 ≤ C * (L.height ω z.im) ^ m * ‖D z‖
      rw [hQt]
      exact (hl z hz).trans (mul_le_mul_of_nonneg_right
        (hscale _ _ _ (by linarith [abs_nonneg z.im]) (le_max_left _ _) (le_max_left _ _))
        (norm_nonneg _))

/-- A real shift translates the strip and contour bounds and preserves the zero orders. -/
private theorem spectralFiniteHeckeFactor_shift (χ : PontryaginDual C𝔽) (a b c C : ℝ)
    (m : ℕ) (q : ℝ → ℝ)
    (hd : Differentiable ℂ (spectralFiniteHeckeFactor χ 0))
    (hord : ∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) z).untop₀.toNat : ℕ∞) ≤
      analyticOrderAt (spectralFiniteHeckeFactor χ 0) z)
    (hup : ∀ z : ℂ, z.re ∈ Icc (a + b) (a + c) →
      ‖spectralFiniteHeckeFactor χ 0 z‖ ≤ C * q z.im ^ m)
    (hlow : ∀ z : ℂ, z.re = -1 / 4 ∨ z.re = 2 →
      1 ≤ C * q z.im ^ m * ‖spectralFiniteHeckeFactor χ 0 z‖) :
    Differentiable ℂ (spectralFiniteHeckeFactor χ a) ∧
      (∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) ((a : ℂ) + z)).untop₀.toNat : ℕ∞) ≤
        analyticOrderAt (spectralFiniteHeckeFactor χ a) z) ∧
      (∀ z : ℂ, z.re ∈ Icc b c → ‖spectralFiniteHeckeFactor χ a z‖ ≤ C * q z.im ^ m) ∧
      ∀ z : ℂ, z.re = -1 / 4 - a ∨ z.re = 2 - a →
        1 ≤ C * q z.im ^ m * ‖spectralFiniteHeckeFactor χ a z‖ := by
  let g (z : ℂ) := (a : ℂ) + z
  have hab : spectralFiniteHeckeFactor χ a = spectralFiniteHeckeFactor χ 0 ∘ g := by
    funext z
    let H : ℂ → ℂ := (archRegularizedFiniteHeckeL χ
      ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
      (canonicalIdeleNormSection_rightInverse F)).val
    change H (g z) = H ((0 : ℝ) + g z)
    rw [Complex.ofReal_zero, zero_add]
  have hg : Differentiable ℂ g := differentiable_id.const_add _
  have hre (z : ℂ) : (g z).re = a + z.re := by simp [g]
  have him (z : ℂ) : (g z).im = z.im := by simp [g]
  rw [hab]
  refine ⟨hd.comp hg, fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [analyticOrderAt_comp_of_deriv_ne_zero (hg.analyticAt z) (by simp [g])]
    exact hord (g z)
  · have hz' : (g z).re ∈ Icc (a + b) (a + c) := by rw [hre]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simpa only [Function.comp_apply, him] using hup (g z) hz'
  · have hz' : (g z).re = -1 / 4 ∨ (g z).re = 2 := by
      rw [hre]
      rcases hz with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simpa only [Function.comp_apply, him] using hlow (g z) hz'

/-- Paper: Theorem 11.3.2.1, p. 599. The fixed-level finite factor has polynomial growth
on fixed strips and a polynomial lower bound on the two contour sides after the shift by a. -/
theorem exists_uniform_heckeMultiplier_strip_of_line
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (L : SpectralLevelLattice F) (a : ℝ) (b c : ℝ) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ ω : lcaAnnihilator L.period,
      let χ := spectralSectionLift τ hτ ω.val
      let D := spectralFiniteHeckeFactor χ a
      let q := L.height ω
      Differentiable ℂ D ∧
      (∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) ((a : ℂ) + z)).untop₀.toNat : ℕ∞) ≤
        analyticOrderAt D z) ∧
      (∀ z : ℂ, z.re ∈ Icc b c → ‖D z‖ ≤ C * q z.im ^ m) ∧
      ∀ z : ℂ, z.re = -1 / 4 - a ∨ z.re = 2 - a → 1 ≤ C * q z.im ^ m * ‖D z‖ := by
  obtain ⟨C, m, hC, h⟩ := exists_uniform_heckeMultiplier τ hτ L (a + b) (a + c)
  refine ⟨C, m, hC, fun ω ↦ ?_⟩
  obtain ⟨hd, hord, hup, hlow⟩ := h ω
  exact spectralFiniteHeckeFactor_shift (spectralSectionLift τ hτ ω.val) a b c C m
    (L.height ω) hd hord hup hlow

/-- Paper: Theorem 11.3.2.1, p. 599. The trivial finite factor has polynomial growth
on fixed strips and a polynomial lower bound on the two contour sides after the shift by a. -/
theorem exists_trivial_heckeMultiplier_strip_of_line (F : Type*) [Field F] [NumberField F] (a : ℝ) (b c : ℝ) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧
      let χ : PontryaginDual (IdeleClassGroup (𝓞 F) F) := 1
      let D := spectralFiniteHeckeFactor χ a
      let q (t : ℝ) := 2 + |t|
      Differentiable ℂ D ∧
      (∀ z : ℂ, ((meromorphicOrderAt (continuedCompletedHeckeL χ) ((a : ℂ) + z)).untop₀.toNat : ℕ∞) ≤
        analyticOrderAt D z) ∧
      (∀ z : ℂ, z.re ∈ Icc b c → ‖D z‖ ≤ C * q z.im ^ m) ∧
      ∀ z : ℂ, z.re = -1 / 4 - a ∨ z.re = 2 - a → 1 ≤ C * q z.im ^ m * ‖D z‖ := by
  obtain ⟨C, m, hC, hd, hord, hup, hlow⟩ := exists_trivial_heckeMultiplier F (a + b) (a + c)
  exact ⟨C, m, hC, spectralFiniteHeckeFactor_shift 1 a b c C m (fun t ↦ 2 + |t|) hd hord hup hlow⟩

/-- A polynomial bound on the disk and an inverse-polynomial bound at its center give the
Jensen estimate, with the same constant for every value of the height parameter. -/
private theorem spectralFiniteHeckeFactor_jensen {C : ℝ} (hC : 0 < C) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : ℂ → ℂ) (Q : ℝ), 2 ≤ Q → Differentiable ℂ D →
      (∀ z : ℂ, z.re ∈ Icc (-5) 9 → ‖D z‖ ≤ C * (Q + |z.im|) ^ m) →
      (∀ z : ℂ, z.re = 2 → 1 ≤ C * (Q + |z.im|) ^ m * ‖D z‖) →
      ∀ (n : ℤ) (S : Finset ℂ),
        (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, (n : ℝ) + 1 / 4⟩ : ℂ) 6) →
        ∑ z ∈ S, ((analyticOrderAt D z).toNat : ℝ) ≤ B * Real.log (Q + |(n : ℝ)|) := by
  let A := max 1 (C * 5 ^ m)
  let B := 2 * (Real.log A / Real.log 2 + m + 1) / Real.log (7 / 6)
  have hA : 1 ≤ A := le_max_left _ _
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogr : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  refine ⟨B, by dsimp [B]; positivity, fun D Q hQ hd hup hlow n S hS ↦ ?_⟩
  let w : ℂ := ⟨2, (n : ℝ) + 1 / 4⟩
  let q := Q + |(n : ℝ)|
  let U := A * q ^ m
  have hq : 2 ≤ q := hQ.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hqp : 0 < q := two_pos.trans_le hq
  have hU : 0 < U := mul_pos hAp (pow_pos hqp _)
  have hdisk (z : ℂ) (hz : z ∈ Metric.closedBall w 7) :
      z.re ∈ Icc (-5) 9 ∧ C * (Q + |z.im|) ^ m ≤ U := by
    have hz' : ‖z - w‖ ≤ 7 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hr := (Complex.abs_re_le_norm (z - w)).trans hz'
    have hi := (Complex.abs_im_le_norm (z - w)).trans hz'
    change |z.re - 2| ≤ 7 at hr
    change |z.im - ((n : ℝ) + 1 / 4)| ≤ 7 at hi
    have hi' : |z.im| ≤ |(n : ℝ)| + 7 + 1 / 4 := by
      have hi'' := abs_add_le (z.im - ((n : ℝ) + 1 / 4)) ((n : ℝ) + 1 / 4)
      rw [sub_add_cancel] at hi''
      linarith [abs_add_le (n : ℝ) (1 / 4), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have ht : Q + |z.im| ≤ 5 * q := by dsimp [q] at hq ⊢; linarith
    refine ⟨⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2]⟩, ?_⟩
    calc
      _ ≤ C * (5 * q) ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [abs_nonneg z.im]) ht _) hC.le
      _ = (C * 5 ^ m) * q ^ m := by rw [mul_pow, mul_assoc]
      _ ≤ U := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hqp.le _)
  have hlow' : 1 ≤ U * ‖D w‖ :=
    (hlow w rfl).trans (mul_le_mul_of_nonneg_right
      (hdisk w (Metric.mem_closedBall_self (by norm_num))).2 (norm_nonneg _))
  have hne : D w ≠ 0 := by
    intro hzero
    norm_num [hzero] at hlow'
  have hratio (z : ℂ) (hz : z ∈ Metric.closedBall w 7) : ‖D z / D w‖ ≤ U ^ 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne), pow_two, mul_assoc]
    exact ((hup z (hdisk z hz).1).trans (hdisk z hz).2).trans
      (le_mul_of_one_le_right hU.le hlow')
  have hMer : MeromorphicOn D univ := fun z _ ↦ (hd.analyticAt z).meromorphicAt
  have hJ := sum_divisor_le_log_of_disk_bound hMer (fun _ ↦ le_rfl)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (6 : ℝ) < 7)
    (fun z _ ↦ hd.analyticAt z) hne hratio S hS
  have hord (z : ℂ) : ((analyticOrderAt D z).toNat : ℝ) = (MeromorphicOn.divisor D univ z : ℝ) := by
    rw [MeromorphicOn.divisor_apply hMer (mem_univ z), (hd.analyticAt z).meromorphicOrderAt_eq]
    generalize analyticOrderAt D z = r
    induction r using ENat.recTopCoe with
    | top => simp
    | coe n => simp
  simp_rw [hord]
  refine hJ.trans ?_
  have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos hq
  have hdiag : Real.log A ≤ Real.log A / Real.log 2 * Real.log q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogq hlogA
  have hlogU : Real.log U = Real.log A + m * Real.log q := by
    dsimp [U]
    rw [Real.log_mul hAp.ne' (pow_ne_zero _ hqp.ne'), Real.log_pow]
  dsimp [B]
  rw [Real.log_pow, hlogU, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hlogr.le
  nlinarith [hlog2.le.trans hlogq]

/-- Paper: Theorem 11.3.2.1, p. 599. Jensen bounds the multiplicities of all zeros of
the pole-cleared finite factor in the radius-six disk at the specified height. -/
theorem continuedCompletedHeckeL_closedBall_zeros_le_log_uniform
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (L : SpectralLevelLattice F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : lcaAnnihilator L.period) (n : ℤ) (S : Finset ℂ),
      (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, (n : ℝ) + 1 / 4⟩ : ℂ) 6) →
      ∑ z ∈ S, ((analyticOrderAt (spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) 0) z).toNat : ℝ) ≤
        C * Real.log (L.height ω n) := by
  obtain ⟨C, m, hC, h⟩ := exists_uniform_heckeMultiplier τ hτ L (-5) 9
  obtain ⟨B, hB, hJ⟩ := spectralFiniteHeckeFactor_jensen hC m
  refine ⟨B, hB, fun ω ↦ ?_⟩
  obtain ⟨hd, _, hup, hlow⟩ := h ω
  let Q := 2 + ∑ i, |((L.coord ω).toAdd i : ℝ)|
  have hQ : 2 ≤ Q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact hJ _ Q hQ hd hup (fun z hz ↦ hlow z (Or.inr hz))

/-- Paper: Theorem 11.3.2.1, p. 599. Jensen bounds the multiplicities of all zeros of
the pole-cleared finite factor in the radius-six disk at the specified height. -/
theorem continuedCompletedHeckeL_one_closedBall_zeros_le_log (F : Type*) [Field F] [NumberField F] :
    let D := spectralFiniteHeckeFactor (1 : PontryaginDual (IdeleClassGroup (𝓞 F) F)) 0
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (S : Finset ℂ),
      (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, (n : ℝ) + 1 / 4⟩ : ℂ) 6) →
      ∑ z ∈ S, ((analyticOrderAt D z).toNat : ℝ) ≤
        C * Real.log (2 + |(n : ℝ)|) := by
  obtain ⟨C, m, hC, hd, _, hup, hlow⟩ := exists_trivial_heckeMultiplier F (-5) 9
  obtain ⟨B, hB, hJ⟩ := spectralFiniteHeckeFactor_jensen hC m
  exact ⟨B, hB, hJ _ 2 le_rfl hd hup (fun z hz ↦ hlow z (Or.inr hz))⟩

end FiniteFactor

end RiemannMasullo
