module

public import RiemannMasullo.Ch10_TraceSpectral.Sec2
import RiemannMasullo.Ch10_TraceSpectral.Sec3
import RiemannMasullo.Ch03_IdelicZeta.Sec2
import RiemannMasullo.Ch09_HardySobolev.Sec2

/-! # Logarithmic jet moments on the order-zero theta quotient

Translation mixes only derivative orders at the same zero. Interpolation reconstructs a
finite-support quotient class from these moments.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal Topology

namespace RiemannMasullo.QuotientJet

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "half" => (1 / 2 : ℝ)
local notation "W" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-half) half 0
local notation "hI" => (show -half ≤ half by norm_num)
local notation "hH" => (show 0 ≤ half by norm_num)
local notation "Θ" => globalThetaSobolev F half hI (le_refl (0 : ℝ))
local notation "T" => hardySobolevTranslation μ𝔽 m𝔽 (-half) half 0 hI (le_refl (0 : ℝ))

local notation "Basepoints" => PontryaginDual C₁ → PontryaginDual C𝔽

local notation "J(" χ ")" => SpectralStripJetIndex (F := F) χ half half 0
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jetLp(" χ ", " j ")" =>
  (spectralStripJet_memLp (F := F) (a := half) (α := half) (s := 0) χ hH (le_refl 0) j).toLp (raw(χ, j))
local notation "dualIso" => (modulatedIntervalSobolev_dual m𝔽
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 (-half) half 0 hI (le_refl 0)).exists.choose

/-- The continuous functional represented by a logarithmic jet. -/
def jetMoment (χ : Basepoints) (j : J(χ)) : W →L[ℂ] ℂ := (dualIso).symm (jetLp(χ, j))

/-- The jet functional agrees with the canonical Sobolev pairing. -/
theorem jetMoment_pairing (χ : Basepoints) (j : J(χ)) (x : W) :
    jetMoment χ j x = spectralSobolevPairing (F := F) x (jetLp(χ, j)) :=
  (spectralSobolevPairing_dual (F := F) hI (le_refl 0) (jetMoment χ j) x).2.trans
    (congrArg (spectralSobolevPairing (F := F) x) ((dualIso).apply_symm_apply _))

/-- The moment is the absolutely convergent Tamagawa integral against the raw jet. -/
theorem jetMoment_integral (χ : Basepoints) (j : J(χ)) (x : W) :
    Integrable (fun y ↦ x y * raw(χ, j) y) μ𝔽 ∧ jetMoment χ j x = ∫ y, x y * raw(χ, j) y ∂μ𝔽 := by
  let w (g : C𝔽) := intervalSobolevDensity (-half) half 0 (logIdeleClassNorm F g)
  have hw : Measurable w := by
    have hD : Continuous (intervalSobolevDensity (-half) half 0) := by unfold intervalSobolevDensity; fun_prop
    exact hD.measurable.comp ((NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).measurable.log)
  have hac : μ𝔽 ≪ (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g)⁻¹) := by
    refine withDensity_absolutelyContinuous' hw.inv.ennreal_ofReal.aemeasurable (.of_forall fun g ↦ ?_)
    exact ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr
      (mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)))
  have hae : (jetLp(χ, j) : C𝔽 → ℂ) =ᵐ[μ𝔽] raw(χ, j) := hac.ae_le (MemLp.coeFn_toLp _)
  have he := spectralSobolevPairing_dual (F := F) hI (le_refl 0) (jetMoment χ j) x
  change Integrable (fun y ↦ x y * (dualIso ((dualIso).symm (jetLp(χ, j)))) y) μ𝔽 ∧
    jetMoment χ j x = spectralSobolevPairing (F := F) x (dualIso ((dualIso).symm (jetLp(χ, j)))) at he
  rw [(dualIso).apply_symm_apply] at he
  have hh := hae.mono fun y hy ↦ congrArg (x y * ·) hy
  exact ⟨he.1.congr hh, he.2.trans (integral_congr_ae hh)⟩

/-- The number of admitted derivative orders at the selected zero. -/
abbrev blockLength (χ : Basepoints) (j : J(χ)) : ℕ :=
  spectralStripMultiplicity half 0 j.val.2.1
    (meromorphicOrderAt (continuedCompletedHeckeL (F := F) (χ j.val.1))
      (((half + j.val.2.1 : ℝ) : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I)).untop₀.toNat

/-- Select a derivative in the same multiplicity block. -/
def atOrder (χ : Basepoints) (j : J(χ)) (i : Fin (blockLength χ j)) : J(χ) :=
  ⟨(j.val.1, j.val.2.1, j.val.2.2.1, i.val), i.isLt⟩

/-- Select a derivative of at most the given order. -/
abbrev lowerJet (χ : Basepoints) (j : J(χ)) (i : Fin (j.val.2.2.2 + 1)) : J(χ) :=
  atOrder χ j ⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt j.property⟩

/-- Left translation on a block is triangular in the derivative order. -/
theorem jetMoment_translate (χ : Basepoints) (j : J(χ)) (g : C𝔽) (x : W) :
    jetMoment χ j (T g x) = ∑ i : Fin (j.val.2.2.2 + 1),
      (ideleClassNormTwist (χ j.val.1) ((j.val.2.1 : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I) g *
        (logIdeleClassNorm F g : ℂ) ^ (j.val.2.2.2 - i.val) * (j.val.2.2.2.choose i.val : ℂ)) *
          jetMoment χ (lowerJet χ j i) x := by
  have hint (i : ℕ) (hi : i ≤ j.val.2.2.2) : Integrable
      (fun y ↦ x y * spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 i y) μ𝔽 :=
    (jetMoment_integral χ (atOrder χ j ⟨i, hi.trans_lt j.property⟩) x).1
  have h := stripJet_all_translated_moments (F := F) (α := half) (s := 0) (χ j.val.1)
    j.val.2.1 j.val.2.2.1 j.val.2.2.2 x hint g
  refine (jetMoment_integral χ j (T g x)).2.trans ((integral_congr_ae
    ((hardySobolevTranslation_apply μ𝔽 m𝔽 (-half) half 0 hI (le_refl 0) g x).mono
      fun y hy ↦ congrArg (· * raw(χ, j) y) hy)).trans (h.trans ?_))
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) (jetMoment_integral χ (lowerJet χ j i) x).2.symm

/-- All translates of a vector with finite moment support use the same finite set of blocks. -/
theorem exists_finite_translate_support (χ : Basepoints) (x : W)
    (hx : (support (fun j : J(χ) ↦ jetMoment χ j x)).Finite) :
    ∃ S : Finset J(χ), ∀ g j, j ∉ S → jetMoment χ j (T g x) = 0 := by
  classical
  let S := hx.toFinset.biUnion fun k ↦ Finset.univ.image (atOrder χ k)
  refine ⟨S, fun g j hj ↦ ?_⟩
  rw [jetMoment_translate]
  refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_
  by_contra hn
  let k := lowerJet χ j i
  have hk : k ∈ hx.toFinset := hx.mem_toFinset.mpr hn
  apply hj
  apply Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
  exact Finset.mem_image.mpr ⟨⟨j.val.2.2.2, j.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩

/-- Recover a quotient class with finite moment support from its single-jet interpolants. -/
theorem quotient_eq_sum_of_jet_support (χ : Basepoints) (hχ : IsSpectralBasepointChoice χ)
    (z : W) (S : Finset J(χ)) (hz : ∀ j, j ∉ S → jetMoment χ j z = 0) :
    let v (j : J(χ)) := (spectralStripJet_singleInterpolant (F := F) χ hχ hH (le_refl 0) j).choose
    (Θ).mkQ z = ∑ i ∈ S, jetMoment χ i z • (Θ).mkQ (v i) := by
  classical
  intro v
  let y : W := ∑ i ∈ S, jetMoment χ i z • v i
  suffices hh : (Θ).mkQ (z - y) = 0 by
    rw [map_sub, sub_eq_zero] at hh
    simpa [y] using hh
  apply (spectralSobolevQuotient_eq_zero (F := F) half hI (le_refl 0) _).mpr
  apply (spectralStripJet_commonKernel (F := F) χ hχ hH (le_refl 0) _).mpr
  intro j
  rw [← jetMoment_pairing, map_sub, sub_eq_zero]
  have hδ (i : J(χ)) : jetMoment χ j (v i) = if j = i then 1 else 0 :=
    (jetMoment_pairing χ j (v i)).trans
      ((spectralStripJet_singleInterpolant (F := F) χ hχ hH (le_refl 0) i).choose_spec j)
  simp only [y, map_sum, map_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ S <;> simp [hj, hz]

end RiemannMasullo.QuotientJet
