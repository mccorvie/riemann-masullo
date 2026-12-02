module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_StageTrace_PositiveBox
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Synthesis
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Trace
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box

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

local notation "J(" m ")" => {j : ℝ × ℕ // j.2 < (m : ℝ → ℕ) j.1}

private def blockIndex (m : ℝ → ℕ) (t : ℝ) (n : Fin (m t)) : J(m) := ⟨(t, n.val), n.isLt⟩

private def blockLift {E : Type*} [AddCommMonoid E] [Module ℂ E] (m : ℝ → ℕ)
    (v : J(m) → E) (t : ℝ) (c : J(m) → ℂ) : E :=
  ∑ n : Fin (m t), c (blockIndex m t n) • v (blockIndex m t n)

open Classical in
private theorem blockLift_apply {E : Type*} [AddCommMonoid E] [Module ℂ E] (m : ℝ → ℕ)
    (v : J(m) → E) (i : J(m)) (Λ : E →ₗ[ℂ] ℂ)
    (hΛ : ∀ j, Λ (v j) = if i = j then 1 else 0) (t : ℝ) (c : J(m) → ℂ) :
    Λ (blockLift m v t c) = if i.val.1 = t then c i else 0 := by
  simp only [blockLift, map_sum, map_smul, smul_eq_mul, hΛ]
  by_cases ht : i.val.1 = t
  · subst t
    let ni : Fin (m i.val.1) := ⟨i.val.2, i.property⟩
    have hni : blockIndex m i.val.1 ni = i := Subtype.ext (Prod.ext rfl rfl)
    rw [Finset.sum_eq_single ni]
    · simp [hni]
    · intro n _ hn
      have hne : i ≠ blockIndex m i.val.1 n := fun h ↦ hn
        (Fin.ext (congrArg (fun j : J(m) ↦ j.val.2) h).symm)
      simp [hne]
    · simp
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro n _
    have hne : i ≠ blockIndex m t n := fun h ↦ ht (congrArg (fun j : J(m) ↦ j.val.1) h)
    simp [hne]

private theorem norm_blockLift_le {E H : Type*} [AddCommMonoid E] [Module ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (m : ℝ → ℕ) (v : J(m) → E)
    (t : ℝ) (c : J(m) → ℂ) (u : E →ₗ[ℂ] H) {A C : ℝ} (hA : 0 ≤ A) (N : ℕ)
    (hc : ∀ j, ‖c j‖ ≤ A) (hv : ∀ j : J(m), ‖u (v j)‖ ≤ C * (1 + |j.val.1|) ^ N) :
    ‖u (blockLift m v t c)‖ ≤ (m t : ℝ) * A * C * (1 + |t|) ^ N := by
  simp only [blockLift, map_sum, map_smul]
  calc
    _ ≤ ∑ n : Fin (m t), ‖c (blockIndex m t n) • u (v (blockIndex m t n))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n : Fin (m t), A * (C * (1 + |t|) ^ N) := by
      exact Finset.sum_le_sum fun n _ ↦ by
        rw [norm_smul]
        exact mul_le_mul (hc _) (hv (blockIndex m t n)) (norm_nonneg _) hA
    _ = _ := by simp; ring


open Classical in
private theorem translatedCardinal_bound (χ : PontryaginDual C𝔽) (P : Finset V) (d : ℝ)
    (v : OrbitalJetIndex χ P d → P₀)
    (hbi : ∀ i j : OrbitalJetIndex χ P d,
      jet(χ, i.val.1, i.val.2, v j) = if i = j then 1 else 0) (g : I𝔽) :
    ∃ B ≥ (0 : ℝ), ∀ i j : OrbitalJetIndex χ P d,
      ‖jet(χ, i.val.1, i.val.2, adelePolarUnitTranslate g (v j))‖ ≤ B := by
  let A := max 1 ‖(L cl(g) : ℂ)‖
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨((P.card : ℝ) + 1) * ((2 : ℝ) ^ P.card * A ^ P.card), by positivity, fun i j ↦ ?_⟩
  have hi := (orbitalJetIndex_lt_card_and_exists_root χ P i).1.le
  have hp : ‖(χ cl(g) : ℂ) * Complex.exp ((L cl(g) : ℂ) * ((i.val.1 : ℂ) * Complex.I))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [orbitalJet_adelePolarUnitTranslate, norm_mul, hp, one_mul]
  calc
    _ ≤ ∑ l ∈ Finset.range (i.val.2 + 1), ‖(i.val.2.choose l : ℂ) * (L cl(g) : ℂ) ^ (i.val.2 - l) *
        jet(χ, i.val.1, l, v j)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ Finset.range (i.val.2 + 1), (2 : ℝ) ^ P.card * A ^ P.card := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl' : l ≤ i.val.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      let i' : OrbitalJetIndex χ P d := ⟨(i.val.1, l), lt_of_le_of_lt hl' i.property⟩
      have hδ : ‖jet(χ, i.val.1, l, v j)‖ ≤ 1 := by
        change ‖jet(χ, i'.val.1, i'.val.2, v j)‖ ≤ 1
        rw [hbi]
        split <;> simp
      have hc : ‖(i.val.2.choose l : ℂ)‖ ≤ (2 : ℝ) ^ P.card := by
        rw [Complex.norm_natCast]
        exact (by exact_mod_cast Nat.choose_le_two_pow i.val.2 l :
          (i.val.2.choose l : ℝ) ≤ 2 ^ i.val.2).trans (pow_le_pow_right₀ (by norm_num) hi)
      have hpow : ‖(L cl(g) : ℂ) ^ (i.val.2 - l)‖ ≤ A ^ P.card := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hA ((Nat.sub_le _ _).trans hi))
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans (by
        rw [mul_one]
        exact mul_le_mul hc hpow (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        using mul_le_mul_of_nonneg_right (show (i.val.2 : ℝ) + 1 ≤ (P.card : ℝ) + 1 by exact_mod_cast Nat.succ_le_succ hi)
          (show 0 ≤ (2 : ℝ) ^ P.card * A ^ P.card by positivity)

open Classical in
private theorem translatedCardinal_zero_of_ne (χ : PontryaginDual C𝔽) (P : Finset V) (d : ℝ)
    (v : OrbitalJetIndex χ P d → P₀)
    (hbi : ∀ i j : OrbitalJetIndex χ P d,
      jet(χ, i.val.1, i.val.2, v j) = if i = j then 1 else 0) (g : I𝔽)
    (i j : OrbitalJetIndex χ P d) (hne : i.val.1 ≠ j.val.1) :
    jet(χ, i.val.1, i.val.2, adelePolarUnitTranslate g (v j)) = 0 := by
  rw [orbitalJet_adelePolarUnitTranslate]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl' : l ≤ i.val.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  let i' : OrbitalJetIndex χ P d := ⟨(i.val.1, l), lt_of_le_of_lt hl' i.property⟩
  have hn : i' ≠ j := by
    intro h
    have ht := congrArg (fun z : OrbitalJetIndex χ P d ↦ z.val.1) h
    exact hne ht
  have hz : jet(χ, i.val.1, l, v j) = 0 := by simpa only [ite_eq_right hn] using hbi i' j
  rw [hz, mul_zero]


local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "pv(" T ")" => adelePolarPrincipalValue (F := F) T
local notation "tr(" hα ", " hs ")" =>
  hardySobolevTranslation μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs

private theorem strip_stage_translate_bound (χ : PontryaginDual C𝔽) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s)) (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (T : Finset V) (g : I𝔽) :
    ∃ B ≥ (0 : ℝ), ∀ f, ‖u (pv(T) (adelePolarUnitTranslate g f))‖ ≤ B * ‖u (pv(T) f)‖ := by
  let r : ℝ := ((ideleClassNorm F cl(g)⁻¹).val : ℝ≥0)
  let c : ℂ := (r ^ (1 / 2 : ℝ) : ℝ)
  let A := tr(hα, hs) cl(g)
  have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  refine ⟨‖c⁻¹‖ * ‖A‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun f ↦ ?_⟩
  have he : u (pv(T) (adelePolarUnitTranslate g f)) = c⁻¹ • A (u (pv(T) f)) := by
    change _ = c⁻¹ • tr(hα, hs) cl(g) (u (pv(T) f))
    rw [stripTranslation_adelePolarPrincipalValue χ hα hs u hu]
    change _ = c⁻¹ • c • _
    rw [← mul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [he, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)

set_option maxHeartbeats 1200000 in
open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. Every positive Fourier box contains a single
family of smooth lifts of the original undepleted orbital jet basis for the successive stage.
Its stage images grow at most polynomially in the ordinate on each half-twisted strip.
Reconstruction: expand the inverse translates of the cardinal lifts from the wide box in
their finite jet blocks. Their coefficients are uniformly bounded, and the forward translate
of each resulting combination has precisely the requested original jet coordinates. -/
theorem primaryDivisorialAbsolutePW_stageCardinalLifts_of_pos (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ) {d X : ℝ}
    (hcard : 2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ) ≤ d) (hX : 0 < X) :
    let p := primaryDivisorialPrime (F := F) S k
    let J := OrbitalJetIndex χ above(p) d
    let T := primaryDivisorialPlaces F S k
    ∃ w : J → PW(S, X),
      (∀ i j : J, jet(χ, i.val.1, i.val.2, (w j).val) = if i = j then 1 else 0) ∧
        ∀ {α s : ℝ}, 0 ≤ α → 0 ≤ s → ∀ u : P₀ →ₗ[ℂ] Strip(α, s),
          (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
            modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val)) →
          ∃ (C : ℝ) (N : ℕ), ∀ j : J, ‖u (pv(T) (w j).val)‖ ≤ C * (1 + |j.val.1|) ^ N := by
  intro p J T
  let m := fun t : ℝ ↦ spectralBoundaryMultiplicity d (orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I))
  have hwide := primaryDivisorialAbsolutePW_stageBasis S hPic χ hω k hcard
  obtain ⟨Y, hY, v, hbi, hlarge⟩ := hwide
  obtain ⟨a, ha⟩ := exists_sLocalPWBox_dilation (F := F) (S := S) hX hY
  let g := sIdeleInsertion F S a
  let pre (i j : J) := jet(χ, i.val.1, i.val.2, adelePolarUnitTranslate g⁻¹ (v j).val)
  let b (j : J) : PW(S, Y) := blockLift m v j.val.1 (fun i ↦ pre i j)
  let w (j : J) : PW(S, X) :=
    ⟨adelePolarUnitTranslate g (b j).val, adelePolarUnitTranslate_mem_absolutePWTests S a ha (b j).property⟩
  have hz (i j : J) (hne : i.val.1 ≠ j.val.1) : pre i j = 0 :=
    translatedCardinal_zero_of_ne χ above(p) d (fun l ↦ (v l).val) hbi g⁻¹ i j hne
  obtain ⟨B, hB, hpre⟩ := translatedCardinal_bound χ above(p) d (fun l ↦ (v l).val) hbi g⁻¹
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨u, hu, -⟩ := orbitalLift_stripBound S χ (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    have hmodel := hlarge (X := Y) le_rfl (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) u hu
    obtain ⟨A, _, _, _, hA, -, _, _, _, _, _⟩ := hmodel
    let uk := u.comp (pv(T))
    let Λ (i : J) := (A i).toLinearMap.comp (uk.comp PW(S, Y).subtype)
    have hJ (i : J) (f : PW(S, Y)) : Λ i f = jet(χ, i.val.1, i.val.2, f.val) := by
      dsimp only [Λ, uk, T, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
      exact hA i f.val f.property
    have hδ (i j : J) : Λ i (v j) = if i = j then 1 else 0 := by
      rw [hJ]
      exact hbi i j
    intro i j
    have hcoeff (l : J) : jet(χ, l.val.1, l.val.2, (b j).val) = pre l j := by
      rw [← hJ]
      change Λ l (blockLift m v j.val.1 (fun n ↦ pre n j)) = _
      rw [blockLift_apply m v l (Λ l) (hδ l)]
      split
      · rfl
      · rename_i hne
        exact (hz l j hne).symm
    have he := orbitalJet_congr_unitTranslate χ above(p) d g hcoeff i
    rw [adelePolarUnitTranslate_inverse] at he
    exact he.trans (hbi i j)
  · intro α s hα hs u hu
    have hmodel := hlarge (X := Y) le_rfl hα hs u hu
    obtain ⟨_, C, N, _, _, _, _, hv, _, _, _⟩ := hmodel
    obtain ⟨A, hA, hbound⟩ := strip_stage_translate_bound χ hα hs u hu T g
    let uk := u.comp (pv(T))
    let C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have hv' (i : J) : ‖(uk.comp PW(S, Y).subtype) (v i)‖ ≤ C₀ * (1 + |i.val.1|) ^ N := by
      dsimp only [uk, T, LinearMap.comp_apply, Submodule.subtype_apply]
      apply le_trans (hv i)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hm (t : ℝ) : m t ≤ above(p).card := by
      by_cases h : m t = 0
      · simp [h]
      · let j : J := ⟨(t, m t - 1), Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one⟩
        have hj := (orbitalJetIndex_lt_card_and_exists_root χ above(p) j).1
        change m t - 1 < above(p).card at hj
        omega
    refine ⟨A * ((above(p)).card * B * C₀), N, fun j ↦ ?_⟩
    have hb := norm_blockLift_le m v j.val.1 (fun i ↦ pre i j) (uk.comp PW(S, Y).subtype)
      hB N (fun i ↦ hpre i j) hv'
    calc
      _ ≤ A * ‖uk (b j).val‖ := hbound (b j).val
      _ ≤ A * ((m j.val.1 : ℝ) * B * C₀ * (1 + |j.val.1|) ^ N) := mul_le_mul_of_nonneg_left hb hA
      _ ≤ _ := by
        have hc : (m j.val.1 : ℝ) ≤ above(p).card := by exact_mod_cast hm j.val.1
        rw [mul_assoc A]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc hB) hC₀) (by positivity)) hA

/-- Translation of a polar test by an idèle cancels translation by its inverse. -/
alias adelePolarUnitTranslate_inv_cancel := adelePolarUnitTranslate_inverse

end RiemannMasullo
