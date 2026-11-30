module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_QuotientJetBlocks
import RiemannMasullo.Ch10_TraceSpectral.Sec2_Basepoint

/-! # Injectivity and dense range away from evaluated jet characters -/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal Topology

namespace RiemannMasullo

open QuotientJet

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
local notation "σg(" χ ", " j ", " g ")" => ideleClassNormTwist (χ (j).val.1)
  (((j).val.2.1 : ℂ) + ((j).val.2.2.1 : ℂ) * Complex.I) g

/-- Outside the countable family of evaluated jet characters the theta quotient
has no nonzero translation eigenvectors. The assertion includes every admitted multiplicity. -/
theorem thetaQuotientTranslation_eigenvector_eq_zero_of_ne_jet_values
    (χ : Basepoints) (hχ : IsSpectralBasepointChoice χ) (g : C𝔽) (z : ℂ)
    (hz : ∀ j : J(χ), σg(χ, j, g) ≠ z) (x : W)
    (hx : (Θ).mkQ (T g x) = z • (Θ).mkQ x) : (Θ).mkQ x = 0 := by
  classical
  have hmem : T g x - z • x ∈ Θ := (spectralSobolevQuotient_eq_zero half hI (le_refl 0) _).mp (by
    rw [map_sub, map_smul, hx, sub_self])
  have hei (k : J(χ)) : jetMoment χ k (T g x) = z * jetMoment χ k x := by
    have h := (jetMoment_pairing χ k _).trans (spectralStripJet_commonKernel_forward
      χ hH (le_refl 0) (T g x - z • x) hmem k)
    simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using h
  apply (spectralSobolevQuotient_eq_zero half hI (le_refl 0) _).mpr
  apply (spectralStripJet_commonKernel χ hχ hH (le_refl 0) _).mpr
  intro j
  rw [← jetMoment_pairing]
  suffices hall : ∀ m (k : J(χ)), k.val.2.2.2 = m → jetMoment χ k x = 0 from hall _ j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hm
    have htri : jetMoment χ k (T g x) = σg(χ, k, g) * jetMoment χ k x := by
      rw [jetMoment_translate]
      let last := Fin.last k.val.2.2.2
      rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
      · have hlast : lowerJet χ k last = k := Subtype.ext rfl
        simp [hlast, last]
      · intro i _ hi
        have hne : i.val ≠ k.val.2.2.2 := fun h ↦ hi (Fin.ext h)
        have hlt : i.val < m := by have := i.isLt; omega
        rw [ih i.val hlt (lowerJet χ k i) rfl, mul_zero]
    have hh : (σg(χ, k, g) - z) * jetMoment χ k x = 0 := by
      rw [sub_mul, ← htri, hei, sub_self]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hz k))


local notation "Q" => spectralSobolevQuotient F half hI (le_refl 0)

/-- On the theta quotient, the translation pencil is injective and has dense range
away from the countable set of evaluated strip-jet characters. -/
theorem thetaQuotientTranslation_injective_denseRange_off_jet_values
    (χ : Basepoints) (hχ : IsSpectralBasepointChoice χ) (g : C𝔽)
    (U : Q →L[ℂ] Q) (hU : ∀ x : W, U ((Θ).mkQ x) = (Θ).mkQ (T g x)) (z : ℂ)
    (hz : ∀ j : J(χ), σg(χ, j, g) ≠ z) :
    Injective (fun y : Q ↦ (algebraMap ℂ (Q →L[ℂ] Q) z - U) y) ∧
      DenseRange (fun y : Q ↦ (algebraMap ℂ (Q →L[ℂ] Q) z - U) y) := by
  classical
  let B := algebraMap ℂ (Q →L[ℂ] Q) z - U
  have hB (y : Q) : B y = z • y - U y := rfl
  have hinj : Injective (fun y : Q ↦ B y) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := (Θ).mkQ_surjective y
    change B _ = 0 at hy
    rw [hB, hU, sub_eq_zero] at hy
    exact thetaQuotientTranslation_eigenvector_eq_zero_of_ne_jet_values χ hχ g z hz x hy.symm
  refine ⟨hinj, ?_⟩
  let X := {x : W | (support fun j : J(χ) ↦ jetMoment χ j x).Finite}
  have hd : Dense X := by
    simpa only [X, jetMoment_pairing] using
      (spectralStripJet_dense_finite_moment_support (F := F) χ hχ half half 0 hH (le_refl 0))
  have hdq := (Θ).mkQ_surjective.denseRange.dense_image (Θ).mkQL.continuous hd
  apply hdq.mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨S, hS⟩ := exists_finite_translate_support χ x hx
  let orbit (h : C𝔽) : Q := (Θ).mkQ (T h x)
  let V := Submodule.span ℂ (range orbit)
  have hm (h : C𝔽) : orbit h ∈ V := Submodule.subset_span ⟨h, rfl⟩
  have hInv : V ≤ V.comap U.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change U ((Θ).mkQ (T h x)) ∈ V
    rw [hU]
    simpa only [orbit, map_mul, mul_apply_eq_comp] using hm (g * h)
  have hxV : (Θ).mkQ x ∈ V := by simpa [orbit] using hm 1
  let v (j : J(χ)) := (spectralStripJet_singleInterpolant (F := F) χ hχ hH (le_refl 0) j).choose
  let Y := (fun j : J(χ) ↦ (Θ).mkQ (v j)) '' (S : Set J(χ))
  have hY : Y.Finite := S.finite_toSet.image _
  have hle : V ≤ Submodule.span ℂ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change (Θ).mkQ (T h x) ∈ _
    rw [quotient_eq_sum_of_jet_support χ hχ _ S (hS h)]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  let : FiniteDimensional ℂ (Submodule.span ℂ Y) := Module.Finite.span_of_finite ℂ hY
  let : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hle
  let C : V →ₗ[ℂ] V := B.toLinearMap.restrict (fun y hy ↦ by
    change B y ∈ V
    rw [hB]
    exact V.sub_mem (V.smul_mem _ hy) (hInv hy))
  have hCi : Injective C := fun u v he ↦ Subtype.ext (hinj (congrArg Subtype.val he))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hCi) (⟨_, hxV⟩ : V)
  exact ⟨u.val, congrArg Subtype.val hu⟩


/-- The single-jet interpolant at the highest surviving order is a primal eigenvector.
Consequently every evaluated jet character occurs in the point spectrum. -/
theorem exists_thetaQuotientTranslation_eigenvector_of_jet (χ : Basepoints)
    (hχ : IsSpectralBasepointChoice χ) (g : C𝔽) (j : J(χ)) :
    ∃ x : W, (Θ).mkQ x ≠ 0 ∧ (Θ).mkQ (T g x) = σg(χ, j, g) • (Θ).mkQ x := by
  classical
  have hpos : 0 < blockLength χ j := (Nat.zero_le _).trans_lt j.property
  let k := atOrder χ j ⟨blockLength χ j - 1, by omega⟩
  have hmax : blockLength χ k = k.val.2.2.2 + 1 := by
    change blockLength χ j = blockLength χ j - 1 + 1
    omega
  have hlast {l : J(χ)} (i : Fin (l.val.2.2.2 + 1)) (h : lowerJet χ l i = k) : l = k := by
    have hw : l.val.1 = k.val.1 := by
      exact congrArg (a₁ := lowerJet χ l i) (a₂ := k) (fun z : J(χ) ↦ z.val.1) h
    have hb : l.val.2.1 = k.val.2.1 := by
      exact congrArg (a₁ := lowerJet χ l i) (a₂ := k) (fun z : J(χ) ↦ z.val.2.1) h
    have ht : l.val.2.2.1 = k.val.2.2.1 := by
      exact congrArg (a₁ := lowerJet χ l i) (a₂ := k) (fun z : J(χ) ↦ z.val.2.2.1) h
    have hm : i.val = k.val.2.2.2 := congrArg (fun z : J(χ) ↦ z.val.2.2.2) h
    have hN : blockLength χ l = blockLength χ k := by simp only [blockLength, hw, hb, ht]
    have hlt : l.val.2.2.2 < blockLength χ l := l.property
    have hle := Nat.le_of_lt_succ i.isLt
    exact Subtype.ext (Prod.ext hw (Prod.ext hb (Prod.ext ht (by omega))))
  obtain ⟨x, hx⟩ := spectralStripJet_singleInterpolant (F := F) χ hχ hH (le_refl 0) k
  have hδ (l : J(χ)) : jetMoment χ l x = if l = k then 1 else 0 := (jetMoment_pairing χ l x).trans (hx l)
  refine ⟨x, ?_, ?_⟩
  · intro e
    have hmem := (spectralSobolevQuotient_eq_zero half hI (le_refl 0) x).mp e
    have h := spectralStripJet_commonKernel_forward χ hH (le_refl 0) x hmem k
    simp only [hx k, ite_true, one_ne_zero] at h
  · rw [← map_smul, ← sub_eq_zero, ← map_sub]
    apply (spectralSobolevQuotient_eq_zero half hI (le_refl 0) _).mpr
    apply (spectralStripJet_commonKernel χ hχ hH (le_refl 0) _).mpr
    intro l
    rw [← jetMoment_pairing, map_sub, map_smul, smul_eq_mul, sub_eq_zero, jetMoment_translate]
    by_cases e : l = k
    · subst l
      let last := Fin.last k.val.2.2.2
      rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
      · simp [last, k, atOrder]
      · intro i _ hi
        have hne : lowerJet χ k i ≠ k := fun h ↦ hi (Fin.ext (congrArg (fun z : J(χ) ↦ z.val.2.2.2) h))
        simp only [hδ, hne, ↓reduceIte, mul_zero]
    · simp only [hδ, e, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi : lowerJet χ l i ≠ k := fun h ↦ e (hlast i h)
        simp only [hi, ↓reduceIte, mul_zero]


/-- The zeroth moment at a surviving center descends to a nonzero eigenfunctional
for the complex-linear transpose of quotient translation. -/
theorem exists_thetaQuotientTranslation_eigenfunctional_of_jet (χ : Basepoints)
    (hχ : IsSpectralBasepointChoice χ) (g : C𝔽) (j : J(χ)) :
    ∃ E : Q →L[ℂ] ℂ, E ≠ 0 ∧ ∀ x : W, E ((Θ).mkQ (T g x)) = σg(χ, j, g) * E ((Θ).mkQ x) := by
  classical
  let k := atOrder χ j ⟨0, (Nat.zero_le _).trans_lt j.property⟩
  have hker : Θ ≤ (jetMoment χ k).ker := fun x hx ↦ (jetMoment_pairing χ k x).trans
    (spectralStripJet_commonKernel_forward χ hH (le_refl 0) x hx k)
  let E := (Θ).liftQL (jetMoment χ k) hker
  have hE (x : W) : E ((Θ).mkQ x) = jetMoment χ k x := rfl
  refine ⟨E, ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := spectralStripJet_singleInterpolant (F := F) χ hχ hH (le_refl 0) k
    have h₁ : E ((Θ).mkQ x) = 1 := (hE x).trans ((jetMoment_pairing χ k x).trans (by simpa using hx k))
    intro e
    simp [e] at h₁
  · rw [hE, hE, jetMoment_translate]
    change (∑ i : Fin 1, _) = _
    rw [Fin.sum_univ_one]
    change (σg(χ, j, g) * _ ^ (0 - 0 : ℕ) * ((0 : ℕ).choose 0 : ℂ)) * jetMoment χ k x = _
    simp

end RiemannMasullo
