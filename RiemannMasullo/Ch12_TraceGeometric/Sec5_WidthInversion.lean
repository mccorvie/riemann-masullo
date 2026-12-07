module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WidthSquareLimit
public import RiemannMasullo.Ch12_TraceGeometric.RamanujanSum
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Inversion on the classical side of the width comparison

Pair the full strip labels by the completed functional equation before
returning their sum to the smoothed orbital observable. This involution
acts on the test and the character as well as on the zero.
-/

public noncomputable section
open Filter Function MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology
namespace RiemannMasullo.Chapter12

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "M(" φ ", " c ")" => modulatedFourierMellin m𝔽 univ
  ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 (φ : BruhatCompactSupport C𝔽).val c
local notation "ord(" χ ", " s ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) s
local notation "u(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "three_gt_one" => (Nat.one_lt_cast.mpr (Nat.one_lt_succ_succ 1) : (1:ℝ) < 3)
local notation "three_nonnegative" => (le_of_lt (zero_lt_one.trans three_gt_one))
local notation "tensor(" h ", " φ ")" =>
  stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1/2) h three_nonnegative φ
local notation "geom(" h ", " φ ")" =>
  globalStripGeometricKernel (F := F) (1/2) h three_gt_one φ (tensor(h, φ))

private theorem inverse_order (χ : PontryaginDual C𝔽) (s : ℂ) :
    ord(χ⁻¹, 1-s) = ord(χ, s) := by
  obtain ⟨hL, he⟩ := continuedCompletedHeckeL_spec χ
  obtain ⟨hD, hd⟩ := continuedCompletedHeckeL_spec χ⁻¹
  obtain ⟨ε, ha, hn, hfe⟩ := completedHeckeL_continuation_functionalEquation χ _ _ hL he hD hd
  have hc : meromorphicOrderAt (fun z ↦ continuedCompletedHeckeL χ⁻¹ (1-z)) s = ord(χ⁻¹, 1-s) := by
    simpa [Function.comp_def] using meromorphicOrderAt_comp_of_deriv_ne_zero
      (f := continuedCompletedHeckeL χ⁻¹) (show AnalyticAt ℂ (fun z : ℂ ↦ 1-z) s by fun_prop)
      (show deriv (fun z : ℂ ↦ 1-z) s ≠ 0 by simp)
  have hε := ((ha.analyticAt s).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr (hn s)
  rw [show (fun z ↦ continuedCompletedHeckeL χ⁻¹ (1-z)) = ε * continuedCompletedHeckeL χ from
    funext hfe, meromorphicOrderAt_mul (ha.analyticAt s).meromorphicAt
    (hL (mem_univ _)).meromorphicAt, hε, zero_add] at hc
  exact hc.symm

private theorem inverse_twist (χ : PontryaginDual C𝔽) (s : ℂ) (g : C𝔽) :
    ideleClassNormTwist χ⁻¹ (-s) g = ideleClassNormTwist χ s g⁻¹ := by
  change (((χ⁻¹ g : Circle)) : ℂ) * ((((ideleClassNorm F g : ℝ≥0) : ℝ)) : ℂ) ^ (-s) =
    ((χ g⁻¹ : Circle) : ℂ) * ((((ideleClassNorm F g⁻¹ : ℝ≥0) : ℝ)) : ℂ) ^ s
  have hp : 0 < ((ideleClassNorm F g : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have harg : (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hp.le]; exact Real.pi_ne_zero.symm
  rw [map_inv χ g, map_inv (ideleClassNorm F) g, Units.val_inv_eq_inv_val, NNReal.coe_inv,
    Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
  congr 1

private theorem oddMoment (φ : BruhatCompactSupport C𝔽) (ho : ∀ g, φ.val g⁻¹ = -φ.val g)
    (χ : PontryaginDual C𝔽) (s : ℂ) :
    M(φ, ideleClassNormTwist χ⁻¹ (-s)) = -M(φ, ideleClassNormTwist χ s) := by
  simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ]
  rw [← integral_inv_eq_self _ μ𝔽, ← integral_neg]
  congr 1
  funext g
  rw [ho, inverse_twist, inv_inv, neg_mul]

private theorem inverseChart (F : Type*) [Field F] [NumberField F] :
    ∃ χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual (IdeleClassGroup (𝓞 F) F),
      IsSpectralBasepointChoice χ ∧ ∀ ω, χ ω⁻¹ = (χ ω)⁻¹ := by
  let C := IdeleClassGroup (𝓞 F) F
  let σ : ℝ≥0ˣ →ₜ* C := (⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩ :
    IdeleGroup (𝓞 F) F →ₜ* C).comp ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hσ : RightInverse σ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  let P : C →ₜ* C := ContinuousMonoidHom.id C / σ.comp (continuousIdeleClassNorm F)
  have hP (g : C) : P g ∈ (ideleClassNorm F).ker := by
    change ideleClassNorm F (g / σ (ideleClassNorm F g)) = 1
    rw [map_div, hσ, div_self']
  let r : C →ₜ* (ideleClassNorm F).ker := ⟨P.toMonoidHom.codRestrict _ hP, P.continuous.subtype_mk _⟩
  refine ⟨fun ω ↦ ω.comp r, fun ω ↦ ?_, fun _ ↦ rfl⟩
  ext x : 1
  apply congrArg ω
  apply Subtype.ext
  change (x : C) / σ (ideleClassNorm F x) = x
  rw [show ideleClassNorm F (x : C) = 1 from x.property, map_one, div_one]

local notation "divord(" χ ", " z ")" => MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ z

private theorem sumOdd {ι : Type*} (f : ι → ℂ) (e : ι ≃ ι) (ho : ∀ i, f (e i) = -f i)
    {s : ℂ} (hs : HasSum f s) : s = 0 := by
  have hp : HasSum (fun i ↦ f (e i)) s := e.hasSum_iff.mpr hs
  simp only [ho] at hp
  have hneg := hs.neg.unique hp
  linear_combination -hneg / 2

private theorem summableOdd_zero {ι : Type*} (f : ι → ℂ) (e : ι ≃ ι)
    (ho : ∀ i, f (e i) = -f i) (hs : Summable f) : HasSum f 0 :=
  (sumOdd f e ho hs.hasSum) ▸ hs.hasSum

local notation "labels(" τ ")" => {χ : PontryaginDual C𝔽 // ∀ t, χ (τ t) = 1} × ℂ
local notation "extZ(" τ ", " α ")" => {z : labels(τ) //
  0 < divord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1/2|}
local notation "term(" φ ", " z ")" => (divord((z).1.val, (z).2) : ℂ) *
  M(φ, ideleClassNormTwist (z).1.val ((z).2-1/2))

local notation "fullZ(" τ ")" => {z : labels(τ) // 0 < divord(z.1.val, z.2) ∧ |z.2.re - 1/2| < 2}

set_option maxHeartbeats 800000 in
/-- The reference strip of half-width two includes every normalized zero
and gives a summable family for every compact Bruhat test. -/
theorem widthFullZeroTerms_summable (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) :
    Summable (fun z : fullZ(τ) ↦ term(φ, z.val)) := by
  obtain ⟨_, _, _, _, _, hall⟩ := traceFormula_of_half_le τ hτ φ (by norm_num : (1/2:ℝ) ≤ 2)
  exact hall.summable

private theorem restrictSummable {X : Type*} (f : X → ℂ) {S T : Set X} (hst : S ⊆ T)
    (h : Summable (fun x : T ↦ f x.val)) : Summable (fun x : S ↦ f x.val) :=
  h.comp_injective (Set.inclusion_injective hst)

/-- Exterior terms are summable for every test, with no exterior cancellation hypothesis. -/
theorem widthExteriorZeroTerms_summable (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (α : ℝ) :
    Summable (fun z : extZ(τ, α) ↦ term(φ, z.val)) := by
  refine restrictSummable (fun z : labels(τ) ↦ term(φ,z))
    (S := {x | 0 < divord(x.1.val,x.2) ∧ α ≤ |x.2.re-1/2|})
    (T := {x | 0 < divord(x.1.val,x.2) ∧ |x.2.re-1/2| < 2})
    ?_ (widthFullZeroTerms_summable τ hτ φ)
  intro x hx
  have hr := explicitFormulaCompletedHeckeL_zero_re_mem (F := F) x.1.val (s := x.2) hx.1
  exact ⟨hx.1, abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩

private theorem inverse_divord (ψ : PontryaginDual C𝔽) (s : ℂ) :
    divord(ψ⁻¹, 1-s) = divord(ψ,s) := by
  rw [MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec ψ⁻¹).1.meromorphicOn (mem_univ _),
    MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec ψ).1.meromorphicOn (mem_univ _),
    inverse_order]

private def flipExterior (τ : ℝ≥0ˣ →ₜ* C𝔽) (α : ℝ) (z : extZ(τ, α)) : extZ(τ, α) :=
  ⟨(⟨z.val.1.val⁻¹, fun t ↦ by
      change (z.val.1.val (τ t))⁻¹ = 1
      rw [z.val.1.property, inv_one]⟩, 1-z.val.2), by
    refine ⟨z.property.1.trans_eq (inverse_divord _ _).symm, ?_⟩
    change α ≤ |(1-z.val.2).re - 1/2|
    rw [Complex.sub_re, Complex.one_re, show 1-z.val.2.re-1/2 = -(z.val.2.re-1/2) by ring, abs_neg]
    exact z.property.2⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520, restricted to inversion-odd tests.
The full-width explicit formula gives summability; reflection cancels the
exterior subseries for every positive half-width and every norm section. -/
theorem exteriorZeroSum_inversionOdd (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (ho : ∀ g, φ.val g⁻¹ = -φ.val g) (α : ℝ) :
    HasSum (fun z : extZ(τ, α) ↦ term(φ, z.val)) 0 := by
  let flip := flipExterior τ α
  have invol (z : extZ(τ, α)) : flip (flip z) = z := Subtype.ext (Prod.ext
    (Subtype.ext (inv_inv _)) (sub_sub_cancel _ _))
  let e : extZ(τ, α) ≃ extZ(τ, α) := ⟨flip, flip, invol, invol⟩
  refine summableOdd_zero _ e (fun z ↦ ?_) (widthExteriorZeroTerms_summable τ hτ φ α)
  change (divord(z.val.1.val⁻¹, 1-z.val.2) : ℂ) *
    M(φ, ideleClassNormTwist z.val.1.val⁻¹ (1-z.val.2-1/2)) = -term(φ, z.val)
  rw [inverse_divord, show (1-z.val.2-1/2 : ℂ) = -(z.val.2-1/2) by ring, oddMoment φ ho, mul_neg]

/-- Inversion-odd admissible tests have zero smoothed geometric Haar mass
at every positive width, including widths with zeros on their boundary. -/
theorem widthHaar_oddTest_zero {α : ℝ} (hα : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) (ho : ∀ g, φ.val g⁻¹ = -φ.val g)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    (∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, φ)) (x,x) ∂μ𝔽) = 0 := by
  classical
  obtain ⟨χ, hχ, hInv⟩ := inverseChart F
  let L := PontryaginDual C₁ × ℝ × ℝ
  let p (z : L) := u(z.2.1, z.2.2)
  let s (z : L) := u(1/2 + z.2.1, z.2.2)
  let inv (z : L) : L := (z.1⁻¹, -z.2.1, -z.2.2)
  let Z := {z : L | z.2.1 ∈ Icc (-α) α ∧ 0 < ord(χ z.1, s z)}
  have hp (z : L) : p (inv z) = -p z := by dsimp [p, inv]; push_cast; ring
  have hs (z : L) : s (inv z) = 1-s z := by dsimp [s, inv]; push_cast; ring
  have horder (z : L) : ord(χ (inv z).1, s (inv z)) = ord(χ z.1, s z) := by
    rw [hs, show χ (inv z).1 = (χ z.1)⁻¹ from hInv _, inverse_order]
  have hmem (z : L) (hz : z ∈ Z) : inv z ∈ Z :=
    ⟨⟨by change -α ≤ -z.2.1; linarith [hz.1.2],
      by change -z.2.1 ≤ α; linarith [hz.1.1]⟩, (horder z).symm ▸ hz.2⟩
  let e : Z ≃ Z :=
    { toFun z := ⟨inv z.val, hmem _ z.property⟩
      invFun z := ⟨inv z.val, hmem _ z.property⟩
      left_inv z := Subtype.ext (by simp [inv])
      right_inv z := Subtype.ext (by simp [inv]) }
  let mult (z : L) := spectralStripMultiplicity α 3 z.2.1 (ord(χ z.1, s z)).untop₀.toNat
  have hmult (z : L) : mult (inv z) = mult z := by
    unfold mult
    rw [horder]
    change spectralStripMultiplicity α 3 (-z.2.1) _ = spectralStripMultiplicity α 3 z.2.1 _
    unfold spectralStripMultiplicity
    split_ifs <;> first | rfl | exfalso; grind
  let f (z : Z) := (mult z.val : ℂ) * M(φ, ideleClassNormTwist (χ z.val.1) (p z.val))
  have hf (z : Z) : f (e z) = -f z := by
    change (mult (inv z.val) : ℂ) * M(φ, ideleClassNormTwist (χ (inv z.val).1) (p (inv z.val))) = _
    rw [hmult, hp, show χ (inv z.val).1 = (χ z.val.1)⁻¹ from hInv _, oddMoment φ ho, mul_neg]
  let mass := ∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, φ)) (x,x) ∂μ𝔽
  have hsum : HasSum f (-mass) := (hasSum_stripZeros_neg_integral_smoothenedDiagonal
    (F := F) φ hφ χ hχ hα (le_rfl (a := (3 : ℝ))) (tensor(hα.le, φ)) U hU hm).2.2
  exact neg_eq_zero.mp (sumOdd f e hf hsum)

private theorem smooth_inverse {G : Type*} [CommGroup G] [TopologicalSpace G]
    {f : G → ℂ} {p : ℕ} (hf : IsBruhatContDiff p f) :
    IsBruhatContDiff p (fun g ↦ f g⁻¹) := by
  obtain ⟨k, hk, hinv, hdesc⟩ := hf
  refine ⟨k, hk, fun h x ↦ ?_, fun a ha ↦ ?_⟩
  · simpa only [mul_inv_rev, Subgroup.coe_inv, mul_comm] using hinv h⁻¹ x⁻¹
  · obtain ⟨f₀, hf₀, hd⟩ := hdesc a ha
    refine ⟨fun x ↦ f₀ x⁻¹, fun x ↦ hf₀ x⁻¹, fun e z b ↦ ?_⟩
    have hcov (t) : (e.equiv.symm (Multiplicative.ofAdd (elementaryCover t z b)))⁻¹ =
          e.equiv.symm (Multiplicative.ofAdd (elementaryCover (-t) (-z) (-b))) := by
      rw [← map_inv]
      apply congrArg e.equiv.symm
      apply congrArg Multiplicative.ofAdd
      exact Prod.ext rfl (Prod.ext (funext fun i ↦ (AddCircle.coe_neg (1 : ℝ)).symm) rfl)
    simp only [hcov]
    exact (hd e (-z) (-b)).comp contDiff_neg

private def inverseTest {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (φ : BruhatCompactSupport G) : BruhatCompactSupport G :=
  ⟨fun g ↦ φ.val g⁻¹, (mem_bruhatSmoothSubmodule_iff _).mpr fun p ↦
    smooth_inverse ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1 p),
    (show HasCompactSupport φ.val from φ.property.2).comp_homeomorph (Homeomorph.inv _)⟩

/-- Ramanujan analysis on the two inversion samples, ordered as inverse
then original. The divisors 1 and 2 select the even and odd components. -/
def inversionRamanujanTest (q : ℕ) (φ : BruhatCompactSupport C𝔽) : BruhatCompactSupport C𝔽 :=
  ((ramanujanSum q 1 : ℂ) / 2) • inverseTest φ + ((ramanujanSum q 2 : ℂ) / 2) • φ

private theorem periodTwoWeights : ramanujanSum 2 1 = -1 ∧ ramanujanSum 2 2 = 1 := by
  have hd : Nat.divisors 2 = {1,2} := by decide
  constructor <;> norm_num [ramanujanSum, hd, ArithmeticFunction.moebius_apply_prime Nat.prime_two]

private theorem parityValues (φ : BruhatCompactSupport C𝔽) (g : C𝔽) :
    (inversionRamanujanTest 1 φ).val g = (φ.val g + φ.val g⁻¹)/2 ∧
    (inversionRamanujanTest 2 φ).val g = (φ.val g - φ.val g⁻¹)/2 := by
  constructor
  · change (ramanujanSum 1 1 : ℂ) / 2 * φ.val g⁻¹ + (ramanujanSum 1 2 : ℂ) / 2 * φ.val g = _
    simp only [ramanujanSum_one, Int.cast_one]; ring
  · change (ramanujanSum 2 1 : ℂ) / 2 * φ.val g⁻¹ + (ramanujanSum 2 2 : ℂ) / 2 * φ.val g = _
    rw [periodTwoWeights.1, periodTwoWeights.2]
    push_cast
    ring

/-- The retained period-two component is invariant under group inversion. -/
theorem inversionRamanujanTest_even (φ : BruhatCompactSupport C𝔽) (g : C𝔽) :
    (inversionRamanujanTest 1 φ).val g⁻¹ = (inversionRamanujanTest 1 φ).val g := by
  rw [(parityValues φ g⁻¹).1, (parityValues φ g).1, inv_inv, add_comm]

/-- The even component of an admissible test still vanishes on norm one. -/
theorem inversionRamanujanTest_even_admissible (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) (g : C₁) : (inversionRamanujanTest 1 φ).val g = 0 := by
  rw [(parityValues φ g).1, hφ g, show φ.val (g.val)⁻¹ = 0 from hφ g⁻¹]; ring

/-- Restricting the full exterior sum to its period-two even test leaves
its value unchanged for every norm section and every width. -/
theorem exteriorZeroSum_eq_even (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (α : ℝ) :
    (∑' z : extZ(τ, α), term(φ,z.val)) =
      ∑' z : extZ(τ, α), term(inversionRamanujanTest 1 φ,z.val) := by
  let E := inversionRamanujanTest 1 φ
  let O := inversionRamanujanTest 2 φ
  have ho (g : C𝔽) : O.val g⁻¹ = -O.val g := by
    rw [(parityValues φ g⁻¹).2, (parityValues φ g).2, inv_inv]; ring
  have hrec (g : C𝔽) : E.val g + O.val g = φ.val g := by
    rw [(parityValues φ g).1, (parityValues φ g).2]; ring
  have hM (c : QuasiCharacter C𝔽) : M(E,c) + M(O,c) = M(φ,c) := by
    have hi (f : BruhatCompactSupport C𝔽) : Integrable (fun g ↦ f.val g * c g) μ𝔽 :=
      ((continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp f.property.1)).mul
        c.continuous).integrable_of_hasCompactSupport
          (show HasCompactSupport f.val from f.property.2).mul_right
    simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ]
    rw [← integral_add (hi E) (hi O)]
    exact integral_congr_ae (.of_forall fun g ↦
      (add_mul (E.val g) (O.val g) (c g)).symm.trans (congrArg (· * c g) (hrec g)))
  have he := (widthExteriorZeroTerms_summable τ hτ E α).hasSum.add
    (exteriorZeroSum_inversionOdd τ hτ O ho α)
  have hx (z : extZ(τ, α)) : term(E,z.val) + term(O,z.val) = term(φ,z.val) := by
    rw [← mul_add, hM]
  simpa only [add_zero] using (he.congr_fun fun z ↦ (hx z).symm).tsum_eq

/-- The two classical channels recompose the original test pointwise. The
second channel has zero Haar mass in the actual smoothed curve comparison. -/
theorem widthHaar_ramanujan_recompose {α : ℝ} (hα : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) {U : ℕ → Set C𝔽}
    (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    let E := inversionRamanujanTest 1 φ
    let O := inversionRamanujanTest 2 φ
    (∀ g, E.val g + O.val g = φ.val g) ∧ (∀ g : C₁, E.val g = 0) ∧
      (∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, O)) (x,x) ∂μ𝔽) = 0 := by
  intro E O
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, widthHaar_oddTest_zero hα O ?_ ?_ hU hm⟩
  · rw [(parityValues φ g).1, (parityValues φ g).2]; ring
  · rw [(parityValues φ g).1, hφ g, show φ.val (g.val)⁻¹ = 0 from hφ g⁻¹]; ring
  · intro g
    rw [(parityValues φ g).2, hφ g, show φ.val (g.val)⁻¹ = 0 from hφ g⁻¹]; ring
  · intro g
    rw [(parityValues φ g⁻¹).2, (parityValues φ g).2, inv_inv]; ring

local notation "T(" h ", " φ ")" => (⟨spectralConvolution (F := F) (1/2) (neg_le_self h)
  three_nonnegative φ, spectralStripConvolution_nuclear_of_projectiveKernel h
    three_gt_one φ (tensor(h, φ))⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1/2) (neg_le_self h) three_nonnegative))

private theorem trace_recompose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E O T : nuclearEndomorphisms H} (ht : E+O=T) (hz : hilbertTrace O=0) :
    hilbertTrace T = hilbertTrace E := by
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [← ht, ← htr (E+O), map_add, htr, htr, hz, add_zero]

set_option maxHeartbeats 800000 in
/-- Recomposition leaves exactly the divisor-one component in the scalar
Haar observable at each width. The character sum includes inverse angular
types together. -/
theorem widthHaar_eq_ramanujan_even {α : ℝ} (hα : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) {U : ℕ → Set C𝔽}
    (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    let E := inversionRamanujanTest 1 φ
    (∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, φ)) (x,x) ∂μ𝔽) =
    (∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, E)) (x,x) ∂μ𝔽) := by
  intro E
  let O := inversionRamanujanTest 2 φ
  obtain ⟨hrec, hE, hzero⟩ := widthHaar_ramanujan_recompose hα φ hφ hU hm
  have hO (g : C₁) : O.val g = 0 := by
    simpa only [hφ g, hE g, zero_add] using hrec g
  have hsum : E + O = φ := Subtype.ext (funext hrec)
  have ht : T(hα.le, E) + T(hα.le, O) = T(hα.le, φ) := Subtype.ext
      (((spectralConvolution_isLinear (F := F) (1/2) (neg_le_self hα.le)
      (by norm_num : (0:ℝ) ≤ 3)).map_add E O).symm.trans
      (congrArg (spectralConvolution (F := F) (1/2) (neg_le_self hα.le)
        (by norm_num : (0:ℝ) ≤ 3)) hsum))
  have hZ : hilbertTrace (T(hα.le, O)) = 0 := by
    have hh := (widthSquare_haar_at_width hα O hO hU hm).2
    exact neg_eq_zero.mp (hh.symm.trans hzero)
  have ht' := trace_recompose ht hZ
  exact (widthSquare_haar_at_width hα φ hφ hU hm).2.trans
    ((congrArg Neg.neg ht').trans (widthSquare_haar_at_width hα E hE hU hm).2.symm)

/-- Abel summation of normalized powers isolates every entry at the
chosen maximal value. Jet orders can be listed as separate indices, so
coincident squared Mellin values contribute their full multiplicity. -/
theorem abel_width_power_count {ι : Type*} (z : ι → ℂ) (hs : Summable (fun i ↦ ‖z i‖))
    (hb : ∀ i, ‖z i‖ ≤ 1) :
    Tendsto (fun r : ℝ ↦ ∑' i, (1 - (r : ℂ)) * z i / (1 - (r : ℂ) * z i))
      (𝓝[<] 1) (𝓝 (∑' i, if z i = 1 then (1:ℂ) else 0)) := by
  apply tendsto_tsum_of_dominated_convergence hs
  · intro i
    by_cases hi : z i = 1
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
      have hn : (1:ℂ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
      simp [hi, hn]
    · rw [ite_eq_right hi]
      have hn : (1:ℂ) - (1:ℝ) * z i ≠ 0 := by simpa [sub_ne_zero] using Ne.symm hi
      have hc : ContinuousAt (fun r : ℝ ↦ (1-(r:ℂ))*z i/(1-(r:ℂ)*z i)) 1 :=
        ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).continuousAt.div
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt hn
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)] with r (hr : r < 1) hr0 i
    have hsmall : ‖(r:ℂ) * z i‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (hb i)
    have hden : 1-r ≤ ‖(1:ℂ) - (r:ℂ) * z i‖ := by
      simpa only [norm_one] using (sub_le_sub_left hsmall 1).trans
        (by simpa only [norm_one] using norm_sub_norm_le (1:ℂ) ((r:ℂ) * z i))
    have hrnorm : ‖(1:ℂ) - (r:ℂ)‖ = 1-r := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [norm_div, norm_mul, hrnorm, div_le_iff₀ (lt_of_lt_of_le (by linarith) hden)]
    exact (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans_eq (mul_comm ..)

end RiemannMasullo.Chapter12
