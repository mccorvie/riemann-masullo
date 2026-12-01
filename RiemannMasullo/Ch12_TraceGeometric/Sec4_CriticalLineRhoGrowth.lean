module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3b
import RiemannMasullo.ForMathlib.Analysis.Distribution.TemperateGrowth
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Temperate S-local rho on the critical line -/

public noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "normChart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ))
local notation "ρₛ(" χ ", " s ")" => sLocalRhoFactor (F := F) (S := S) (normChart(χ) (s))

local notation "overlapInterval" => Ioo (0 : ℝ) 1

-- The periodicity and epsilon estimates are adapted from Ch03 Sec3b.
/-- The norm powers of a nonarchimedean local character are periodic in height. -/
private theorem rhoGrowth_finite_periodic (v : HeightOneSpectrum (𝓞 F))
    (η : PontryaginDual (v.adicCompletion F)ˣ) :
    ∃ T : ℝ, 0 < T ∧ Periodic (quasiCharacterNormTwist (Units.map nnNormHom.toMonoidHom) (continuous_finiteLocalModule v)
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η)) ((T : ℂ) * Complex.I) := by
  let q := (v.asIdeal.absNorm : ℝ)
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  let T := 2 * Real.pi / Real.log q
  refine ⟨T, div_pos (by positivity) (Real.log_pos hq), fun z ↦ ?_⟩
  ext1 u
  let k := WithZero.log (Valued.v u.val)
  have hnorm : ‖u.val‖ = q ^ k := by
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _
      ((Valuation.ne_zero_iff _).mpr u.ne_zero)]
    push_cast
    rfl
  have hu : 0 < ‖u.val‖ := norm_pos_iff.mpr u.ne_zero
  have hlog : Complex.log (‖u.val‖ : ℂ) = (k : ℂ) * (Real.log q : ℂ) := by
    rw [← Complex.ofReal_log hu.le, hnorm, Real.log_zpow, Complex.ofReal_mul,
      Complex.ofReal_intCast]
  have hprod : (Real.log q : ℂ) * ((T : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    dsimp only [T]
    push_cast
    field_simp [(Real.log_pos hq).ne']
  have hpow : (‖u.val‖ : ℂ) ^ ((T : ℂ) * Complex.I) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), hlog, mul_assoc, hprod,
      Complex.exp_int_mul_two_pi_mul_I]
  change (η u : ℂ) * (‖u.val‖ : ℂ) ^ (z + (T : ℂ) * Complex.I) =
    (η u : ℂ) * (‖u.val‖ : ℂ) ^ z
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne'), hpow, mul_one]

/-- A continuous function periodic in the imaginary direction is bounded on closed strips. -/
private theorem rhoGrowth_periodic_bound {p : ℂ → ℂ} {T : ℝ}
    (hT : 0 < T) (hperiod : Periodic p ((T : ℂ) * Complex.I))
    (hp : Continuous p) (a b : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b → ‖p z‖ ≤ C := by
  let K := Complex.reProdIm (Icc a b) (Icc 0 T)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hp.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
  let n := ⌊z.im / T⌋
  let v := (n : ℂ) * ((T : ℂ) * Complex.I)
  have hvre : v.re = 0 := by simp [v, Complex.mul_re, Complex.mul_im]
  have hvim : v.im = (n : ℝ) * T := by simp [v, Complex.mul_re, Complex.mul_im]
  have hzK : z - v ∈ K := by
    have hfloor := (le_div_iff₀ hT).mp (Int.floor_le (z.im / T))
    have hceil := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (z.im / T))
    change (z - v).re ∈ Icc a b ∧ (z - v).im ∈ Icc 0 T
    rw [Complex.sub_re, hvre, sub_zero, Complex.sub_im, hvim]
    exact ⟨hz, ⟨by dsimp [n]; linarith, by dsimp [n]; linarith⟩⟩
  have hper : p z = p (z - v) := by
    simpa only [v, zsmul_eq_mul, sub_add_cancel] using (hperiod.zsmul n (z - v))
  rw [hper]
  exact (hC ⟨z - v, hzK, rfl⟩).trans (le_max_left _ _)

/-- The archimedean epsilon factors have norm one, and periodicity of each finite factor
gives a bound for their product on every closed strip. -/
private theorem rhoGrowth_epsilon_bound (χ : PontryaginDual Jₛ) (a b : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b → ‖sLocalEpsilonFactor (normChart(χ) z)‖ ≤ C := by
  classical
  have hfinite (v : S) : ∃ C ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      ‖finiteLocalEpsilonFactor v.val (sLocalFiniteRestriction v (normChart(χ) z))‖ ≤ C := by
    obtain ⟨η, hη, _⟩ := sLocalFiniteRestriction_exists_normTwistChart χ v
    obtain ⟨T, hT, hperiod⟩ := rhoGrowth_finite_periodic v.val η
    have hE : Periodic (finiteLocalEpsilonFactor v.val ∘ (quasiCharacterNormTwist (Units.map nnNormHom.toMonoidHom) (continuous_finiteLocalModule v.val)
        ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η)))
        ((T : ℂ) * Complex.I) := fun z ↦ congrArg (finiteLocalEpsilonFactor v.val) (hperiod z)
    simpa only [hη, Function.comp_apply] using
      rhoGrowth_periodic_bound hT hE
        (continuous_iff_continuousAt.mpr fun z ↦
          ((finiteLocalEpsilonFactor_entire v.val η) z (mem_univ z)).continuousAt) a b
  choose C hC hbound using hfinite
  refine ⟨∏ v : S, C v, Finset.prod_nonneg fun v _ ↦ hC v, fun z hz ↦ ?_⟩
  have harch (w : InfinitePlace F) :
      ‖infiniteLocalEpsilonFactor w (sLocalInfiniteRestriction w (normChart(χ) z))‖ = 1 := by
    unfold infiniteLocalEpsilonFactor
    split <;> rw [norm_pow, Complex.norm_I, one_pow]
  rw [sLocalEpsilonFactor, norm_mul, norm_prod, norm_prod]
  simp only [harch, Finset.prod_const_one, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hbound v z hz)

-- The inverse lift restricts to the inverse character (Ch03 Sec3b, cleared_inverse_factors).
private theorem rhoGrowth_dual_lift (χ : PontryaginDual Jₛ) (η : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (h : ideleClassNormTwist η 0 ∈ unramifiedOutside F S)
    (he : sIdeleRestriction F S ⟨ideleClassNormTwist η 0,h⟩ = normChart(χ) 0) (w : ℂ) :
    sLocalHeckeL (normChart(χ⁻¹) w) = heckeGammaFactor η⁻¹ w * ∏ v : S, finiteHeckeEulerFactor η⁻¹ v.val w := by
  have hη (g : IdeleClassGroup (𝓞 F) F) :
      ideleClassNormTwist η⁻¹ 0 g = (ideleClassNormTwist η 0 g)⁻¹ := by
    change (((η g)⁻¹ : Circle) : ℂ) * _ ^ (0 : ℂ) = ((η g : ℂ) * _ ^ (0 : ℂ))⁻¹
    simp
  have hr : ideleClassNormTwist η⁻¹ 0 ∈ unramifiedOutside F S := by
    rw [mem_unramifiedOutside_iff] at h ⊢
    intro v hv u
    have hu := h v hv u
    exact (hη _).trans ((congrArg Inv.inv hu).trans inv_one)
  apply sLocalHeckeL_eq_partialEulerProduct _ _ hr
  ext1 x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have hbase := DFunLike.congr_fun he (QuotientGroup.mk g)
  rw [sIdeleRestriction_mk] at hbase ⊢
  rw [hη, hbase]
  change ((χ _ : ℂ) * _ ^ (0 : ℂ))⁻¹ = (((χ _)⁻¹ : Circle) : ℂ) * _ ^ (0 : ℂ)
  simp

/-- On a positive half-plane both the finite Euler product and its reciprocal are bounded. -/
private theorem rhoGrowth_finite_bound (η : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (a : ℝ) (ha : 0 < a) :
    ∃ C ≥ (1 : ℝ), ∀ z : ℂ, a ≤ z.re →
      ‖∏ v : S, finiteHeckeEulerFactor η v.val z‖ ≤ C ∧
      ‖(∏ v : S, finiteHeckeEulerFactor η v.val z)⁻¹‖ ≤ C := by
  classical
  let D (v : S) := max 2 (1 - (v.val.asIdeal.absNorm : ℝ) ^ (-a))⁻¹
  have hD (v : S) : 1 ≤ D v := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨∏ v, D v, Finset.one_le_prod₀ (fun v _ ↦ hD v), fun z hz ↦ ?_⟩
  have hl (v : S) : ‖finiteHeckeEulerFactor η v.val z‖ ≤ D v ∧
      ‖(finiteHeckeEulerFactor η v.val z)⁻¹‖ ≤ D v := by
    let q := (v.val.asIdeal.absNorm : ℝ)
    have hq : 1 < q := by dsimp only [q]; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
    have hr : q ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr ha)
    let w := (ideleClassNormTwist η 0).localValue v.val * (q : ℂ) ^ (-z)
    have hw : ‖w‖ ≤ q ^ (-a) := by
      rw [norm_mul, norm_ideleClassNormTwist_zero_localValue, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hz)
    rw [finiteHeckeEulerFactor]
    split_ifs
    · change ‖(1 - w)⁻¹‖ ≤ D v ∧ ‖((1 - w)⁻¹)⁻¹‖ ≤ D v
      have hlow : 1 - q ^ (-a) ≤ ‖1-w‖ := by
        have h := norm_sub_norm_le (1 : ℂ) w
        rw [norm_one] at h
        linarith
      rw [norm_inv, inv_inv]
      exact ⟨(inv_anti₀ (sub_pos.mpr hr) hlow).trans (le_max_right _ _),
        ((norm_sub_le _ _).trans (by rw [norm_one]; linarith [hw.trans hr.le] :
          ‖(1 : ℂ)‖ + ‖w‖ ≤ 2)).trans (le_max_left _ _)⟩
    · simpa using hD v
  rw [← Finset.prod_inv_distrib, norm_prod, norm_prod]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ (hl v).1),
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ (hl v).2)⟩

/-- The S-local correcting factor has polynomial growth on every closed substrip
of the overlap. The degree may depend on the substrip and the character. -/
private theorem existsUnique_sLocalZetaMatchingDifference_rhoGrowth (χ : PontryaginDual Jₛ)
    (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ overlapInterval) :
    ∃ C ≥ (0 : ℝ), ∃ m : ℕ, ∀ z ∈ Complex.re ⁻¹' Icc a b, ‖ρₛ(χ, z)‖ ≤ C * ‖z‖ ^ m := by
  classical
  let l := a / 2
  let r := (1 + b) / 2
  have ha := (hsub (left_mem_Icc.mpr hab)).1
  have hb := (hsub (right_mem_Icc.mpr hab)).2
  have hl : 0 < l := half_pos ha
  have hal : l < a := half_lt_self ha
  have hbr : b < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  obtain ⟨η, hη, he, _⟩ := sLocal_character_extension χ
  obtain ⟨E, hE, hε⟩ := rhoGrowth_epsilon_bound χ l r
  obtain ⟨G, T, hG, _, hΓ⟩ := heckeGamma_reflection_bound η⁻¹ (1-r) (1-l)
  obtain ⟨A, hA, h₁⟩ := rhoGrowth_finite_bound (S := S) η l hl
  obtain ⟨B, hB, h₂⟩ := rhoGrowth_finite_bound (S := S) η⁻¹ (1-r) (sub_pos.mpr hr)
  let n := Module.finrank ℚ F
  let C := E * G * (A * B)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hE hG.le) (mul_nonneg (by linarith) (by linarith))
  let R (z : ℂ) := ρₛ(χ,z)
  have hc {z : ℂ} (hz : 0 < z.re) : ContinuousAt R z := by
    have h := sLocalRhoFactor_iteratedDeriv_analyticOn (F := F) (S := S) χ 0 z hz
    rw [iteratedDeriv_zero] at h
    exact h.continuousAt
  have high : ∀ᶠ z : ℂ in codiscrete ℂ, z.re ∈ Icc l r → max T 1 ≤ |z.im| →
      ‖R z‖ ≤ C * ‖z‖ ^ n := by
    filter_upwards [sLocalRhoFactor_eq_epsilon_mul χ] with z hz hs ht
    have hy : 1 ≤ |z.im| := (le_max_right T 1).trans ht
    have hy' : |(1-z).im| = |z.im| := by simp
    have hx' : (1-z).re = 1-z.re := by simp
    have hg := hΓ (1-z) (by rw [hx']; linarith [hs.2]) (by rw [hx']; linarith [hs.1])
      (hy' ▸ (le_max_left _ _).trans ht)
    rw [inv_inv, sub_sub_cancel, hx', hy'] at hg
    have hn : (n : ℝ) * (1/2 - (1-z.re)) ≤ n := by
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      linarith [hs.2]
    have hp := Real.rpow_le_rpow_of_exponent_le hy hn
    rw [Real.rpow_natCast] at hp
    have hΓ' : ‖heckeGammaFactor η z / heckeGammaFactor η⁻¹ (1-z)‖ ≤ G * ‖z‖ ^ n :=
      hg.trans (mul_le_mul_of_nonneg_left (hp.trans (pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_im_le_norm z) n)) hG.le)
    dsimp only at hz
    rw [sLocalNormTwistChart_dual, sLocalHeckeL_eq_partialEulerProduct χ η hη he,
      rhoGrowth_dual_lift χ η hη he, mul_div_mul_comm] at hz
    change ‖ρₛ(χ,z)‖ ≤ _
    rw [hz, norm_mul, norm_mul, div_eq_mul_inv (∏ v : S, _) _, norm_mul]
    have heul := mul_le_mul (h₁ z hs.1).1 ((h₂ (1-z) (by rw [hx']; linarith [hs.2])).2)
      (norm_nonneg _) (by linarith : 0 ≤ A)
    calc
      _ ≤ E * ((G * ‖z‖ ^ n) * (A * B)) := by gcongr; exact hε z hs
      _ = _ := by dsimp [C]; ring
  let K := Complex.reProdIm (Icc a b) (Icc (-(max T 1)) (max T 1))
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦ R z / z ^ n)
    (fun z hz ↦ ((hc (lt_of_lt_of_le ha hz.1.1)).div (continuousAt_id.pow n)
      (pow_ne_zero _ (fun h ↦ (lt_of_lt_of_le ha hz.1.1).ne' (congrArg Complex.re h)))).continuousWithinAt)
  refine ⟨max C D, hC.trans (le_max_left _ _), n, fun z hz ↦ ?_⟩
  have hz0 : 0 < z.re := lt_of_lt_of_le ha hz.1
  by_cases ht : |z.im| ≤ max T 1
  · have hd := hD z ⟨hz, abs_le.mp ht⟩
    rw [norm_div, norm_pow] at hd
    have hnz : z ≠ 0 := fun h ↦ hz0.ne' (congrArg Complex.re h)
    exact ((div_le_iff₀ (pow_pos (norm_pos_iff.mpr hnz) _)).mp hd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hnear := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hal.trans_le hz.1)
    have hnear' := (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (hz.2.trans_lt hbr)
    have ht' := (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)).mem_nhds
      (lt_of_not_ge ht)
    have hbound : ∀ᶠ y in 𝓝[≠] z, ‖R y‖ ≤ C * ‖y‖ ^ n := by
      filter_upwards [nhdsNE_le_codiscrete z high, nhdsWithin_le_nhds hnear,
        nhdsWithin_le_nhds hnear', nhdsWithin_le_nhds ht'] with y h h₁ h₂ h₃
      exact h ⟨le_of_lt h₁, le_of_lt h₂⟩ (le_of_lt h₃)
    exact (le_of_tendsto_of_tendsto (hc hz0).norm.continuousWithinAt
      ((continuous_const.mul (continuous_norm.pow n)).continuousAt.continuousWithinAt) hbound).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg z) n))

/-- Paper: Proposition 3.3.1.5(3), p. 132. For a fixed unitary character,
the S-local correcting factor restricted to the critical line is a
temperate multiplier in the real frequency variable.
Deviation: Use the proved polynomial bound on a closed substrip for
(3.3.1.11), erratum F16. Allow any fixed real frequency normalization. -/
theorem sLocalRhoFactor_hasTemperateGrowth_criticalLine (χ : PontryaginDual Jₛ) (b : ℝ) :
    Function.HasTemperateGrowth
      (fun t : ℝ ↦ ρₛ(χ, (1 / 2 : ℂ) + (t : ℂ) * ((b : ℂ) * Complex.I))) := by
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ overlapInterval := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C, hC, n, hbound⟩ :=
    existsUnique_sLocalZetaMatchingDifference_rhoGrowth χ (1 / 4) (3 / 4) (by norm_num) hsub
  have hstrip (z : ℂ) (hz : |z.re - 1 / 2| ≤ 1 / 4) : z.re ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    exact ⟨by linarith, by linarith⟩
  have hρ := sLocalRhoFactor_iteratedDeriv_analyticOn χ 0
  rw [iteratedDeriv_zero] at hρ
  have hTem := hasTemperateGrowth_vertical_of_polynomial_strip
    (f := fun z ↦ ρₛ(χ,z)) (a := 1 / 2) (δ := 1 / 4) (k := n) b (by norm_num) hC
    (hρ.mono fun z hz ↦ (hsub (hstrip z hz)).1)
    (fun z hz ↦ (hbound z (hstrip z hz)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (by linarith) n) hC))
  with_unfolding_all
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hTem

end RiemannMasullo
