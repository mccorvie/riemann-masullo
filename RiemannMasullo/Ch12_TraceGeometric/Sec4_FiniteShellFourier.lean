module

public import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.IsOpenUnits

open IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ENNReal NNReal NumberField.AdeleRing Pointwise

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "μv" => finiteLocalAdditiveTamagawaMeasure F v
local notation "ψ" => finiteLocalStandardCharacter F v
local notation "R" => ((v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)))
local notation "disk(" a ")" => {x : K | ‖x‖ ≤ ‖a‖}
local notation "unitTest(" B ")" => (B : Set K).indicator (fun _ ↦ (1 : ℂ))

local instance finiteShellMeasurableSpace : MeasurableSpace K := borel _
local instance finiteShellBorelSpace : BorelSpace K := ⟨rfl⟩
local instance finiteShellProperSpace : ProperSpace K := properSpace_adicCompletion v
local instance finiteShellIsAddHaarMeasure : (μv).IsAddHaarMeasure :=
  finiteLocalAdditiveTamagawaMeasure_isAddHaar F v

private theorem finiteChar_add (x y : K) : ψ (x + y) = ψ x * ψ y := by
  obtain ⟨c, hc, _⟩ := finiteLocalStandardCharacter_exists_continuousMonoidHom F v
  exact (hc _).symm.trans ((map_mul c (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)).trans
    (congrArg₂ (· * ·) (hc x) (hc y)))

private theorem finiteChar_trivial_on_integers (z : K) :
    (∀ x ∈ (O : Set K), ψ (x * z) = 1) ↔ ‖z‖ ≤ R :=
  Set.ext_iff.mp (finiteLocalStandardCharacter_annihilator_integers F v) z

private theorem finiteFourier_of_additive_period {f : K → ℂ} {t y : K}
    (hPeriod : ∀ x, f (t + x) = f x) (hFourier : tamagawaFourier μv ψ f y ≠ 0) :
    ψ (t * y) = 1 := by
  let g (x : K) := f x * star (ψ (x * y) : ℂ)
  change (∫ x, g x ∂μv) ≠ 0 at hFourier
  have hShift (x : K) : g (t + x) = star (ψ (t * y) : ℂ) * g x := by
    simp [g, hPeriod, add_mul, finiteChar_add, Circle.coe_mul, mul_left_comm]
  have h := integral_add_left_eq_self (μ := μv) g t
  simp_rw [hShift, integral_const_mul] at h
  have he := mul_right_cancel₀ hFourier (h.trans (one_mul _).symm)
  exact Circle.coe_injective (star_injective (he.trans (star_one ℂ).symm))

private theorem finiteFourier_disk_indicator_period (a t : K) (ht : ‖t‖ ≤ ‖a‖) :
    ∀ x, unitTest(disk(a)) (t + x) = unitTest(disk(a)) x := by
  intro x
  have hmem : t + x ∈ disk(a) ↔ x ∈ disk(a) := by
    change ‖t + x‖ ≤ ‖a‖ ↔ ‖x‖ ≤ ‖a‖
    constructor
    · intro hx
      have hh := IsUltrametricDist.norm_add_le_max (-t) (t + x)
      rw [neg_add_cancel_left, norm_neg] at hh
      exact hh.trans (max_le ht hx)
    · exact fun hx ↦ (IsUltrametricDist.norm_add_le_max t x).trans (max_le ht hx)
  by_cases hx : x ∈ disk(a)
  · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (hmem.mp h)), indicator_of_notMem hx]

set_option maxHeartbeats 600000 in
/-- The Fourier transform of a local ball of radius the norm of a nonzero
scalar is its Tamagawa mass on the inverse-different annihilator. -/
theorem finiteLocalTamagawaFourier_disk (a y : K) (ha : a ≠ 0) :
    tamagawaFourier μv ψ unitTest(disk(a)) y =
      if ‖a * y‖ ≤ R then ((μv).real (disk(a)) : ℂ) else 0 := by
  classical
  by_cases hy : ‖a * y‖ ≤ R
  · simp only [hy, ↓reduceIte]
    have hChar (u : K) (hu : u ∈ disk(a)) : ψ (u * y) = 1 := by
      have hz : u / a ∈ (O : Set K) := by
        apply ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).trans
          Valued.toNormedField.norm_le_one_iff.symm).mpr
        rw [norm_div]
        exact div_le_one_of_le₀ hu (norm_nonneg _)
      have h := (finiteChar_trivial_on_integers v (a * y)).mpr hy (u / a) hz
      rwa [← mul_assoc, div_mul_cancel₀ _ ha] at h
    unfold tamagawaFourier
    calc
      _ = ∫ u, unitTest(disk(a)) u ∂μv := by
        apply integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ disk(a)
        · rw [hChar u hu, Circle.coe_one, star_one, mul_one]
        · rw [indicator_of_notMem hu, zero_mul]
      _ = _ := by
        rw [integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet,
          Complex.real_smul, mul_one]
  · simp only [hy, ↓reduceIte]
    by_contra hn
    apply hy
    apply (finiteChar_trivial_on_integers v (a * y)).mp
    intro z hz
    have hz' : ‖z‖ ≤ 1 := ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).trans
      Valued.toNormedField.norm_le_one_iff.symm).mp hz
    have htz : ‖a * z‖ ≤ ‖a‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hz'
    have h := finiteFourier_of_additive_period v (finiteFourier_disk_indicator_period v a (a * z) htz) hn
    rw [show z * (a * y) = (a * z) * y by ring]
    exact h

set_option maxHeartbeats 600000 in
/-- Removing the inner local ball subtracts its exact signed Fourier term.
In particular the shell vanishes beyond the inverse-different annihilator
of the inner ball. Its Fourier magnitude is bounded by the shell mass. -/
theorem finiteLocalTamagawaFourier_shell (a b y : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖b‖ ≤ ‖a‖) :
    let S := disk(a) \ disk(b)
    tamagawaFourier μv ψ unitTest(S) y =
      (if ‖a * y‖ ≤ R then ((μv).real (disk(a)) : ℂ) else 0) -
        (if ‖b * y‖ ≤ R then ((μv).real (disk(b)) : ℂ) else 0) ∧
    (R < ‖b * y‖ → tamagawaFourier μv ψ unitTest(S) y = 0) ∧
    ‖tamagawaFourier μv ψ unitTest(S) y‖ ≤ (μv).real S := by
  classical
  intro S
  have hm (r : K) : MeasurableSet (disk(r)) :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hSm : MeasurableSet S := (hm a).diff (hm b)
  let k (x : K) := star (ψ (x * y) : ℂ)
  have hk : Continuous k := by
    obtain ⟨c, hc, _⟩ := finiteLocalStandardCharacter_exists_continuousMonoidHom F v
    have heq : k = fun x ↦ star (c (Multiplicative.ofAdd (x * y)) : ℂ) :=
      funext fun x ↦ congrArg (fun u : Circle ↦ star (u : ℂ)) (hc (x * y)).symm
    rw [heq]
    exact (continuous_subtype_val.comp
      (c.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))).star
  have hkNorm (x : K) : ‖k x‖ = 1 := by simp [k]
  have hi (r : K) : Integrable (fun x : K ↦ unitTest(disk(r)) x * k x) μv := by
    have hC : IsCompact (disk(r)) := by
      convert isCompact_closedBall (0 : K) ‖r‖ using 1
      ext x
      simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have hInt : Integrable (unitTest(disk(r))) μv :=
      (integrable_indicator_iff (hm r)).mpr (integrableOn_const hC.measure_ne_top)
    exact hInt.mul_bdd hk.aestronglyMeasurable (ae_of_all _ fun x ↦ (hkNorm x).le)
  have hPoint (x : K) : unitTest(S) x = unitTest(disk(a)) x - unitTest(disk(b)) x := by
    by_cases hB : x ∈ disk(b)
    · have hA : x ∈ disk(a) := hB.trans hab
      rw [indicator_of_notMem (show x ∉ S from fun h ↦ h.2 hB),
        indicator_of_mem hA, indicator_of_mem hB, sub_self]
    · by_cases hA : x ∈ disk(a)
      · rw [indicator_of_mem (show x ∈ S from ⟨hA, hB⟩),
          indicator_of_mem hA, indicator_of_notMem hB, sub_zero]
      · rw [indicator_of_notMem (show x ∉ S from fun h ↦ hA h.1),
          indicator_of_notMem hA, indicator_of_notMem hB, sub_self]
  have hExact : tamagawaFourier μv ψ unitTest(S) y =
      (if ‖a * y‖ ≤ R then ((μv).real (disk(a)) : ℂ) else 0) -
        (if ‖b * y‖ ≤ R then ((μv).real (disk(b)) : ℂ) else 0) := by
    calc
      _ = tamagawaFourier μv ψ unitTest(disk(a)) y -
          tamagawaFourier μv ψ unitTest(disk(b)) y := by
        simp_rw [tamagawaFourier, hPoint, sub_mul]
        exact integral_sub (hi a) (hi b)
      _ = _ := by
        rw [finiteLocalTamagawaFourier_disk v a y ha, finiteLocalTamagawaFourier_disk v b y hb]
  refine ⟨hExact, ?_, ?_⟩
  · intro h
    have houter : ¬ ‖a * y‖ ≤ R := by
      intro h'
      have hle : ‖b * y‖ ≤ ‖a * y‖ := by
        simpa only [norm_mul] using mul_le_mul_of_nonneg_right hab (norm_nonneg y)
      exact h.not_ge (hle.trans h')
    simp only [hExact, h.not_ge, houter, ↓reduceIte, sub_self]
  · change ‖∫ x, unitTest(S) x * k x ∂μv‖ ≤ (μv).real S
    calc
      _ ≤ ∫ x, ‖unitTest(S) x * k x‖ ∂μv := norm_integral_le_integral_norm _
      _ = ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μv := by
        apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ S <;> simp [hx, hkNorm]
      _ = _ := by rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one]

set_option maxHeartbeats 600000 in
/-- The factor by which a finite-place unit scales additive Tamagawa measure
is its normalized absolute value. -/
theorem finiteLocalTamagawa_distribHaarChar (a : Kˣ) :
    distribHaarChar K a = ‖a.val‖₊ := by
  let : MeasurableSpace Kˣ := borel _
  let : BorelSpace Kˣ := ⟨rfl⟩
  let : (μv).Regular := finiteLocalAdditiveTamagawaMeasure_regular F v
  let ν := finiteLocalMultiplicativeTamagawaMeasure F v
  let : ν.IsHaarMeasure := finiteLocalMultiplicative_isHaar F v
  let V (a : Kˣ) := {x : K | ‖x‖ = ‖a.val‖}
  let U (a : Kˣ) := {u : Kˣ | ‖u.val‖ = ‖a.val‖}
  let Q : ℝ≥0∞ := v.asIdeal.absNorm
  let c := Q / (Q - 1)
  have hQ : 1 < Q := by
    change 1 < (v.asIdeal.absNorm : ℝ≥0∞)
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hc : c ≠ 0 :=
    (ENNReal.div_ne_zero).2 ⟨(zero_lt_one.trans hQ).ne', tsub_le_self.trans_lt (by simp [Q]) |>.ne⟩
  have hcf : c ≠ ⊤ := ENNReal.div_ne_top (by simp [Q]) (tsub_pos_of_lt hQ).ne'
  have he := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  have hn (a : Kˣ) : ‖a.val‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
  have hVm (a : Kˣ) : MeasurableSet (V a) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hUm (a : Kˣ) : MeasurableSet (U a) :=
    (isClosed_eq (continuous_norm.comp Units.continuous_val) continuous_const).measurableSet
  have himage (a : Kˣ) : Units.val '' U a = V a := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp ((show ‖x‖ = ‖a.val‖ from hx).trans_ne (hn a))
      exact ⟨Units.mk0 x hx0, hx, rfl⟩
  have hEval (a : Kˣ) :
      ν (U a) = c * ((↑‖a.val‖₊ : ℝ≥0∞)⁻¹ * μv (V a)) := by
    have hν : ν = c • ((μv).withDensity (fun x ↦ (↑‖x‖₊ : ℝ≥0∞)⁻¹)).comap Units.val :=
      finiteLocalMultiplicativeTamagawaMeasure_eq_withDensity F v
    rw [hν, smul_apply, smul_eq_mul, he.comap_apply, himage,
      withDensity_apply _ (hVm a)]
    congr 1
    calc
      _ = ∫⁻ _ in V a, (↑‖a.val‖₊ : ℝ≥0∞)⁻¹ ∂μv := by
        apply setLIntegral_congr_fun (hVm a)
        intro x hx
        have hn' : ‖x‖₊ = ‖a.val‖₊ := NNReal.eq hx
        change (↑‖x‖₊ : ℝ≥0∞)⁻¹ = (↑‖a.val‖₊ : ℝ≥0∞)⁻¹
        rw [hn']
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hU : a • U 1 = U a := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hh : ‖z.val‖ = 1 := by simpa only [U, mem_ofPred_eq, Units.val_one, norm_one] using hz
      change ‖(a * z).val‖ = ‖a.val‖
      rw [Units.val_mul, norm_mul, hh, mul_one]
    · intro hu
      refine ⟨a⁻¹ * u, ?_, by simp⟩
      change ‖(a⁻¹ * u).val‖ = ‖(1 : Kˣ).val‖
      rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
        show ‖u.val‖ = ‖a.val‖ from hu, inv_mul_cancel₀ (hn a), Units.val_one, norm_one]
  have hV : a • V 1 = V a := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hh : ‖z‖ = 1 := by simpa only [V, mem_ofPred_eq, Units.val_one, norm_one] using hz
      change ‖a.val * z‖ = ‖a.val‖
      rw [norm_mul, hh, mul_one]
    · intro hu
      refine ⟨a⁻¹ • u, ?_, by
        change a • (a⁻¹ • u) = u
        rw [smul_smul, mul_inv_cancel, one_smul]⟩
      change ‖(a⁻¹).val * u‖ = ‖(1 : Kˣ).val‖
      rw [Units.val_inv_eq_inv_val, norm_mul, norm_inv,
        show ‖u‖ = ‖a.val‖ from hu, inv_mul_cancel₀ (hn a), Units.val_one, norm_one]
  have hVOpen : IsOpen (V 1) := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ⟨1, zero_lt_one, ?_⟩
    intro z hz
    have hx' : ‖x‖ = 1 := by simpa only [V, mem_ofPred_eq, Units.val_one, norm_one] using hx
    have hd : ‖z - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have he := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := z - x) (y := x) (by rw [hx']; exact hd.ne)
    change ‖z‖ = ‖(1 : Kˣ).val‖
    simpa only [sub_add_cancel, hx', max_eq_right hd.le, Units.val_one, norm_one] using he
  have hV0 : μv (V 1) ≠ 0 :=
    (hVOpen.measure_pos μv ⟨1, rfl⟩).ne'
  have hVf : μv (V 1) ≠ ⊤ := by
    apply IsCompact.measure_ne_top
    refine (isCompact_closedBall (0 : K) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const) ?_
    intro x hx
    have hNorm : ‖x‖ = 1 := by simpa only [V, mem_ofPred_eq, Units.val_one, norm_one] using hx
    rw [Metric.mem_closedBall, dist_zero_right, hNorm]
  have hMass := measure_smul (μ := ν) a (U 1)
  rw [hU, hEval a, hEval 1] at hMass
  simp only [Units.val_one, nnNorm_one, ENNReal.coe_one, inv_one, one_mul] at hMass
  have hRatio : (↑‖a.val‖₊ : ℝ≥0∞)⁻¹ * μv (V a) = μv (V 1) :=
    (ENNReal.mul_left_inj hc hcf).mp (by simpa only [mul_comm _ c] using hMass)
  have hA0 : (↑‖a.val‖₊ : ℝ≥0∞) ≠ 0 := by simp [a.ne_zero]
  have hMassV : μv (V a) = (↑‖a.val‖₊ : ℝ≥0∞) * μv (V 1) := by
    calc
      _ = (↑‖a.val‖₊ : ℝ≥0∞) * ((↑‖a.val‖₊ : ℝ≥0∞)⁻¹ * μv (V a)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 ENNReal.coe_ne_top, one_mul]
      _ = _ := by rw [hRatio]
  apply distribHaarChar_eq_of_measure_smul_eq_mul hV0 hVf
  rw [hV]
  exact hMassV

/-- The additive Tamagawa mass of a finite-place closed ball scales linearly
with its radius in the normalized absolute value. -/
theorem finiteLocalAdditiveTamagawaMeasure_disk (a : K) (ha : a ≠ 0) :
    μv (disk(a)) = (↑‖a‖₊ : ℝ≥0∞) * μv (O : Set K) := by
  let : (μv).Regular := finiteLocalAdditiveTamagawaMeasure_regular F v
  let u := Units.mk0 a ha
  have hSet : u • (O : Set K) = disk(a) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).trans
        Valued.toNormedField.norm_le_one_iff.symm).mp hz
      change ‖a * z‖ ≤ ‖a‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h
    · intro hx
      refine ⟨u⁻¹ • x, ?_, by
        change u • (u⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel, one_smul]⟩
      apply ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).trans
        Valued.toNormedField.norm_le_one_iff.symm).mpr
      change ‖a⁻¹ * x‖ ≤ 1
      rw [norm_mul, norm_inv, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ hx (norm_nonneg _)
  rw [← hSet, ← distribHaarChar_mul μv, finiteLocalTamagawa_distribHaarChar]
  rfl

set_option maxHeartbeats 600000 in
/-- A sum of disjoint local shells with bounded coefficients has an inverse
frequency bound, provided consecutive radii in each shell differ by at most
the residue-field cardinality. The constant uses the actual Tamagawa mass of
the integer ring and the inverse different. -/
theorem norm_sum_finiteLocalTamagawaFourier_shell_le
    {ι : Type*} (J : Finset ι) (a b : ι → K) (c : ι → ℂ) (y : K) (hy : y ≠ 0)
    (ha : ∀ j ∈ J, a j ≠ 0) (hb : ∀ j ∈ J, b j ≠ 0)
    (hab : ∀ j ∈ J, ‖b j‖ ≤ ‖a j‖)
    (hRatio : ∀ j ∈ J, ‖a j‖ ≤ (v.asIdeal.absNorm : ℝ) * ‖b j‖)
    (hc : ∀ j ∈ J, ‖c j‖ ≤ 1)
    (hDisj : (J : Set ι).PairwiseDisjoint (fun j ↦ disk(a j) \ disk(b j))) :
    ‖∑ j ∈ J, c j * tamagawaFourier μv ψ unitTest(disk(a j) \ disk(b j)) y‖ ≤
      (v.asIdeal.absNorm : ℝ) * R * (μv).real (O : Set K) / ‖y‖ := by
  classical
  let S (j : ι) := disk(a j) \ disk(b j)
  let T := J.filter (fun j ↦ ‖b j * y‖ ≤ R)
  let E (j : ι) := c j * tamagawaFourier μv ψ unitTest(S j) y
  have hShell (j : ι) (hj : j ∈ J) :=
    finiteLocalTamagawaFourier_shell v (a j) (b j) y (ha j hj) (hb j hj) (hab j hj)
  have heq : (∑ j ∈ T, E j) = ∑ j ∈ J, E j := by
    change (∑ j ∈ J.filter (fun j ↦ ‖b j * y‖ ≤ R), E j) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases h : ‖b j * y‖ ≤ R
    · simp only [h, ↓reduceIte]
    · have h0 := (hShell j hj).2.1 (lt_of_not_ge h)
      simp only [h, ↓reduceIte, E, S, h0, mul_zero]
  change ‖∑ j ∈ J, E j‖ ≤ _
  rw [← heq]
  by_cases hT : T.Nonempty
  · obtain ⟨m, hm, hmax⟩ := T.exists_max_image (fun j ↦ ‖a j‖) hT
    have hmJ : m ∈ J := (Finset.mem_filter.mp hm).1
    have hTiny : ‖b m‖ ≤ R / ‖y‖ := by
      refine (le_div_iff₀ (norm_pos_iff.mpr hy)).2 ?_
      simpa only [norm_mul] using (Finset.mem_filter.mp hm).2
    have hBall (z : K) : (μv) (disk(z)) ≠ ⊤ := by
      have hC : IsCompact (disk(z)) := by
        convert isCompact_closedBall (0 : K) ‖z‖ using 1
        ext x
        simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      exact hC.measure_ne_top
    have hSubset : (⋃ j ∈ T, S j) ⊆ disk(a m) := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨j, hj, hjx⟩
      exact hjx.1.trans (hmax j hj)
    have hDisj' : (T : Set ι).PairwiseDisjoint S := by
      intro i hi j hj hij
      exact hDisj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
    have hMeas (j : ι) : MeasurableSet (S j) :=
      (isClosed_le continuous_norm continuous_const).measurableSet.diff
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hFin (j : ι) : (μv) (S j) ≠ ⊤ :=
      ne_top_of_le_ne_top (hBall (a j)) (measure_mono sdiff_subset)
    calc
      _ ≤ ∑ j ∈ T, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ T, (μv).real (S j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjJ := (Finset.mem_filter.mp hj).1
        dsimp only [E]
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc j hjJ)).trans (hShell j hjJ).2.2
      _ = (μv).real (⋃ j ∈ T, S j) :=
        (measureReal_biUnion_finset hDisj' (fun j _ ↦ hMeas j) (fun j _ ↦ hFin j)).symm
      _ ≤ (μv).real (disk(a m)) := measureReal_mono hSubset (hBall (a m))
      _ = ‖a m‖ * (μv).real (O : Set K) := by
        rw [measureReal_def, finiteLocalAdditiveTamagawaMeasure_disk v _ (ha m hmJ),
          ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, measureReal_def]
      _ ≤ (v.asIdeal.absNorm : ℝ) * R * (μv).real (O : Set K) / ‖y‖ := by
        calc
          _ ≤ ((v.asIdeal.absNorm : ℝ) * (R / ‖y‖)) * (μv).real (O : Set K) :=
            mul_le_mul_of_nonneg_right
              ((hRatio m hmJ).trans (mul_le_mul_of_nonneg_left hTiny (by positivity)))
              measureReal_nonneg
          _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (norm_nonneg _)


set_option maxHeartbeats 600000 in
/-- A bounded local step multiplier supported on disjoint shells inside a
fixed ball has an integrable half-density Fourier bound. The estimate uses
its outer support for small frequencies and shell cancellation for large
frequencies. -/
theorem norm_finiteLocalTamagawaFourier_sum_shell_le
    {ι : Type*} (J : Finset ι) (a b : ι → K) (c : ι → ℂ) (d y : K)
    (ha : ∀ j ∈ J, a j ≠ 0) (hb : ∀ j ∈ J, b j ≠ 0)
    (hab : ∀ j ∈ J, ‖b j‖ ≤ ‖a j‖)
    (hOuter : ∀ j ∈ J, ‖a j‖ ≤ ‖d‖)
    (hRatio : ∀ j ∈ J, ‖a j‖ ≤ (v.asIdeal.absNorm : ℝ) * ‖b j‖)
    (hc : ∀ j ∈ J, ‖c j‖ ≤ 1)
    (hDisj : (J : Set ι).PairwiseDisjoint (fun j ↦ disk(a j) \ disk(b j))) :
    ‖tamagawaFourier μv ψ (fun x ↦ ∑ j ∈ J, c j * unitTest(disk(a j) \ disk(b j)) x) y‖ ≤
      ((μv).real (disk(d)) + (v.asIdeal.absNorm : ℝ) * R * (μv).real (O : Set K)) /
        (1 + ‖y‖) := by
  classical
  let S (j : ι) := disk(a j) \ disk(b j)
  let k (x : K) := star (ψ (x * y) : ℂ)
  let E (j : ι) := c j * tamagawaFourier μv ψ unitTest(S j) y
  let C₀ := (μv).real (disk(d))
  let C₁ := (v.asIdeal.absNorm : ℝ) * R * (μv).real (O : Set K)
  have hBall (z : K) : (μv) (disk(z)) ≠ ⊤ := by
    have hC : IsCompact (disk(z)) := by
      convert isCompact_closedBall (0 : K) ‖z‖ using 1
      ext x
      simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    exact hC.measure_ne_top
  have hMeas (j : ι) : MeasurableSet (S j) :=
    (isClosed_le continuous_norm continuous_const).measurableSet.diff
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hFin (j : ι) : (μv) (S j) ≠ ⊤ :=
    ne_top_of_le_ne_top (hBall (a j)) (measure_mono sdiff_subset)
  have hk : Continuous k := by
    obtain ⟨e, he, _⟩ := finiteLocalStandardCharacter_exists_continuousMonoidHom F v
    have heq : k = fun x ↦ star (e (Multiplicative.ofAdd (x * y)) : ℂ) :=
      funext fun x ↦ congrArg (fun u : Circle ↦ star (u : ℂ)) (he (x * y)).symm
    rw [heq]
    exact (continuous_subtype_val.comp
      (e.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))).star
  have hi (j : ι) : Integrable (fun x ↦ c j * unitTest(S j) x * k x) μv := by
    have hTest : Integrable (unitTest(S j)) μv :=
      (integrable_indicator_iff (hMeas j)).mpr (integrableOn_const (hFin j))
    exact (hTest.const_mul (c j)).mul_bdd (c := 1) hk.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [k])
  have hLinear : tamagawaFourier μv ψ (fun x ↦ ∑ j ∈ J, c j * unitTest(S j) x) y =
      ∑ j ∈ J, E j := by
    change (∫ x, (∑ j ∈ J, c j * unitTest(S j) x) * k x ∂μv) = _
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum J (fun j _ ↦ hi j)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [E, tamagawaFourier, ← integral_const_mul, mul_assoc, k]
  have hBound : ‖∑ j ∈ J, E j‖ ≤ C₀ := by
    have hSubset : (⋃ j ∈ J, S j) ⊆ disk(d) := by
      intro x hx
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx
      exact hjx.1.trans (hOuter j hj)
    calc
      _ ≤ ∑ j ∈ J, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ J, (μv).real (S j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        dsimp only [E]
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc j hj)).trans
          (finiteLocalTamagawaFourier_shell v (a j) (b j) y (ha j hj) (hb j hj) (hab j hj)).2.2
      _ = (μv).real (⋃ j ∈ J, S j) :=
        (measureReal_biUnion_finset hDisj (fun j _ ↦ hMeas j) (fun j _ ↦ hFin j)).symm
      _ ≤ C₀ := measureReal_mono hSubset (hBall d)
  change ‖tamagawaFourier μv ψ (fun x ↦ ∑ j ∈ J, c j * unitTest(S j) x) y‖ ≤
    (C₀ + C₁) / (1 + ‖y‖)
  rw [hLinear, le_div_iff₀ (by positivity : 0 < 1 + ‖y‖), mul_add, mul_one]
  have hDecay : ‖∑ j ∈ J, E j‖ * ‖y‖ ≤ C₁ := by
    by_cases h : y = 0
    · simpa only [h, norm_zero, mul_zero] using (show 0 ≤ C₁ by positivity)
    · exact (le_div_iff₀ (norm_pos_iff.mpr h)).mp
        (norm_sum_finiteLocalTamagawaFourier_shell_le v J a b c y h ha hb hab hRatio hc hDisj)
  exact add_le_add hBound hDecay


/-- A function periodic under translations in a local ball has zero Fourier
transform outside the inverse-different annihilator of that ball. -/
theorem finiteLocalTamagawaFourier_eq_zero_of_ball_period
    (a y : K) {f : K → ℂ}
    (hPeriod : ∀ t : K, ‖t‖ ≤ ‖a‖ → ∀ x, f (t + x) = f x)
    (hy : R < ‖a * y‖) :
    tamagawaFourier μv ψ f y = 0 := by
  by_contra hn
  apply (not_le_of_gt hy)
  apply (finiteChar_trivial_on_integers v (a * y)).mp
  intro u hu
  have hu' := ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).trans
    Valued.toNormedField.norm_le_one_iff.symm).mp hu
  have ht : ‖a * u‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu'
  have h := finiteFourier_of_additive_period v (t := a * u) (y := y) (hPeriod (a * u) ht) hn
  simpa only [mul_assoc, mul_left_comm] using h

/-- The compactly supported periodic part of a local multiplier has the
same form of Fourier bound as its shell part. Its frequency support is
bounded by the inverse different and the period ball. -/
theorem norm_finiteLocalTamagawaFourier_of_ball_period_le
    (a d y : K) (ha : a ≠ 0) {f : K → ℂ}
    (hPeriod : ∀ t : K, ‖t‖ ≤ ‖a‖ → ∀ x, f (t + x) = f x)
    (hf : ∀ x, ‖f x‖ ≤ (disk(d) : Set K).indicator (fun _ ↦ (1 : ℝ)) x) :
    ‖tamagawaFourier μv ψ f y‖ ≤
      (1 + R / ‖a‖) * (μv).real (disk(d)) / (1 + ‖y‖) := by
  have hR : 0 ≤ R := by positivity
  have hD : MeasurableSet (disk(d) : Set K) :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hC : IsCompact (disk(d) : Set K) := by
    convert isCompact_closedBall (0 : K) ‖d‖ using 1
    ext x
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  have hBound : ‖tamagawaFourier μv ψ f y‖ ≤ (μv).real (disk(d)) := by
    unfold tamagawaFourier
    calc
      _ ≤ ∫ x, ‖f x * star (ψ (x * y) : ℂ)‖ ∂μv := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ ∂μv := by simp only [norm_mul, norm_star, Circle.norm_coe, mul_one]
      _ ≤ ∫ x, (disk(d) : Set K).indicator (fun _ ↦ (1 : ℝ)) x ∂μv :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ norm_nonneg (f x))
          ((integrable_indicator_iff hD).mpr (integrableOn_const hC.measure_ne_top))
          (ae_of_all _ hf)
      _ = _ := by rw [integral_indicator_const _ hD, smul_eq_mul, mul_one]
  rcases le_or_gt ‖a * y‖ R with hy | hy
  · have hy' : ‖y‖ ≤ R / ‖a‖ :=
      (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr (by simpa only [norm_mul, mul_comm] using hy)
    apply (le_div_iff₀ (by positivity : 0 < 1 + ‖y‖)).mpr
    calc
      _ ≤ (μv).real (disk(d)) * (1 + ‖y‖) := mul_le_mul_of_nonneg_right hBound (by positivity)
      _ ≤ (μv).real (disk(d)) * (1 + R / ‖a‖) :=
        mul_le_mul_of_nonneg_left (by linarith only [hy']) measureReal_nonneg
      _ = _ := mul_comm _ _
  · rw [finiteLocalTamagawaFourier_eq_zero_of_ball_period v a y hPeriod hy, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)

/-- The sum of the absolute Fourier transforms of a finite disjoint shell family
has the same frequency bound as a step multiplier with bounded coefficients. -/
theorem sum_norm_finiteLocalTamagawaFourier_shell_le
    {ι : Type*} (J : Finset ι) (a b : ι → K) (d y : K)
    (ha : ∀ j ∈ J, a j ≠ 0) (hb : ∀ j ∈ J, b j ≠ 0)
    (hab : ∀ j ∈ J, ‖b j‖ ≤ ‖a j‖) (hOuter : ∀ j ∈ J, ‖a j‖ ≤ ‖d‖)
    (hRatio : ∀ j ∈ J, ‖a j‖ ≤ (v.asIdeal.absNorm : ℝ) * ‖b j‖)
    (hDisj : (J : Set ι).PairwiseDisjoint (fun j => disk(a j) \ disk(b j))) :
    (∑ j ∈ J, ‖tamagawaFourier μv ψ unitTest(disk(a j) \ disk(b j)) y‖) ≤
      ((μv).real (disk(d)) + (v.asIdeal.absNorm : ℝ) * R * (μv).real (O : Set K)) /
        (1 + ‖y‖) := by
  classical
  let S (j : ι) := disk(a j) \ disk(b j)
  let T (j : ι) := tamagawaFourier μv ψ unitTest(S j) y
  let c (j : ι) := if T j = 0 then 0 else (‖T j‖ : ℂ) / T j
  have hc (j : ι) : ‖c j‖ ≤ 1 := by
    by_cases h : T j = 0
    · simp [c, h]
    · simp [c, h, norm_ne_zero_iff.mpr h]
  have hcT (j : ι) : c j * T j = (‖T j‖ : ℂ) := by
    by_cases h : T j = 0
    · simp [c, h]
    · dsimp only [c]
      rw [ite_eq_right h, div_mul_cancel₀ _ h]
  let k (x : K) := star (ψ (x * y) : ℂ)
  have hk : Continuous k := by
    obtain ⟨e, he, _⟩ := finiteLocalStandardCharacter_exists_continuousMonoidHom F v
    have heq : k = fun x ↦ star (e (Multiplicative.ofAdd (x * y)) : ℂ) :=
      funext fun x ↦ congrArg (fun u : Circle ↦ star (u : ℂ)) (he (x * y)).symm
    rw [heq]
    exact (continuous_subtype_val.comp
      (e.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))).star
  have hi (j : ι) : Integrable (fun x ↦ c j * unitTest(S j) x * k x) μv := by
    have hm (r : K) : MeasurableSet (disk(r)) :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hCompact : IsCompact (disk(a j)) := by
      convert isCompact_closedBall (0 : K) ‖a j‖ using 1
      ext x
      simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have hFin : μv (S j) ≠ ⊤ :=
      ne_top_of_le_ne_top hCompact.measure_ne_top (measure_mono sdiff_subset)
    have hInt : Integrable (unitTest(S j)) μv :=
      (integrable_indicator_iff ((hm _).diff (hm _))).mpr (integrableOn_const hFin)
    exact (hInt.const_mul (c j)).mul_bdd (c := 1) hk.aestronglyMeasurable
      (ae_of_all _ fun x => by simp [k])
  have hlin : tamagawaFourier μv ψ (fun x ↦ ∑ j ∈ J, c j * unitTest(S j) x) y =
      ∑ j ∈ J, c j * T j := by
    change (∫ x, (∑ j ∈ J, c j * unitTest(S j) x) * k x ∂μv) = _
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum J (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [T, tamagawaFourier, ← integral_const_mul, mul_assoc, k]
  calc
    _ = ‖tamagawaFourier μv ψ (fun x ↦ ∑ j ∈ J, c j * unitTest(S j) x) y‖ := by
      rw [hlin]
      simp_rw [hcT]
      rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    _ ≤ _ := norm_finiteLocalTamagawaFourier_sum_shell_le v J a b c d y
      ha hb hab hOuter hRatio (fun j _ => hc j) hDisj

end RiemannMasullo
