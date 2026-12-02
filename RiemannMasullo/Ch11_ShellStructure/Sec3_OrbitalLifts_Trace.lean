module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts
import RiemannMasullo.Ch11_ShellStructure.Sec3_FixedBox

/-! # The trace corollary of the orbital lifts

Masullo, (11.3.1.3)–(11.3.1.4), pp. 494–496, and (11.2.2.12).

`primaryDivisorialAbsolutePW_orbitalLifts_trace` is the infinite form of
`primaryDivisorialAbsolutePW_translatedFiniteTrace`. On every half-twisted strip, the cutoff jets
of `primaryDivisorial_cutoffOrbitalJet` are bounded coordinate functionals for the lifted
vectors of `primaryDivisorialAbsolutePW_orbitalLifts`. For every coefficient sequence that
decays like `(1 + |t|)^{-(N + 2)}` in the ordinate, the rank-one series is a nuclear operator
whose trace is the sum of the coefficients. The weight `(1 + |t|)^{-2}` is summable over the
admitted jets (`orbitalJetIndex_summable`): their ordinates lie in finitely many translates of
`(2π / log q_v) ℤ` and their orders are below the number of places above `p`.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

set_option quotPrecheck false

namespace RiemannMasullo

section OrbitalLifts

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "ℬ𝔸" => SchwartzBruhat (Multiplicative (AdeleRing (𝓞 F) F))
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "zeroₛ" => Multiplicative.ofAdd (0 : SAdeleRing F _)
local notation "classOf" => QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 F) F)

/-- Paper: Definition D.3.3.1, p. 804, and (10.2.1.5), p. 440. The half twist of a function
and the half twist of the jet row cancel: `|g|^{1/2} θ(g)` times the zero jet with real offset
`-1/2` is `θ(g)` times the zero jet on the zero line.
Reconstruction: the paper pairs the half-twisted theta functions of (11.3.1.4), p. 494, with
the jets on the zero line without saying so; this is `|g|^{1/2} |g|^{-1/2 + it} = |g|^{it}`. -/
theorem modulationWeight_half_mul_spectralZeroJet (χ : PontryaginDual C𝔽) (t : ℝ) (k : ℕ)
    (θ : C𝔽 → ℂ) (g : C𝔽) :
    modulationWeight m𝔽 (1/2) θ g * spectralZeroJet χ (-(1/2)) t k g =
      θ g * spectralZeroJet χ 0 t k g := by
  let q : ℝ := ((ideleClassNorm F g).val : ℝ)
  have hpos : 0 < q := NNReal.coe_pos.mpr (Units.zero_lt _)
  change ((q ^ (1/2 : ℝ) : ℝ) : ℂ) * θ g *
    ((χ g : ℂ) * (q : ℂ) ^ (((-(1/2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) * _) =
    θ g * ((χ g : ℂ) * (q : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * _)
  have hq : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.ofReal_cpow hpos.le]
  have he : ((q : ℂ) ^ ((1/2 : ℝ) : ℂ)) *
      (q : ℂ) ^ (((-(1/2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (q : ℂ) ^ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← Complex.cpow_add _ _ hq]
    congr 1
    push_cast
    ring
  rw [← he]
  ring

/-- Paper: Equation (3.2.1.2), p. 123, and Theorem 11.2.0.2(1), p. 485. Two ordinates at which
the reciprocal of the same local Euler factor vanishes differ by an integer multiple of
`2π / log q_v`.
Reconstruction: at an unramified place the reciprocal factor is `1 - χ(π_v) q_v^{-s}`, whose
zeros on the zero line form one coset of `(2π / log q_v) ℤ`; at a ramified place the factor is
one and has no zeros. -/
theorem finiteHeckeEulerFactor_root_ordinate_step (χ : PontryaginDual C𝔽) (v : V) {t t' : ℝ}
    (ht : (finiteHeckeEulerFactor χ v ((t : ℂ) * Complex.I))⁻¹ = 0)
    (ht' : (finiteHeckeEulerFactor χ v ((t' : ℂ) * Complex.I))⁻¹ = 0) :
    ∃ n : ℤ, t' = t + n * (2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
  classical
  by_cases hv : (ideleClassNormTwist χ 0).IsUnramifiedAt v
  · rw [finiteHeckeEulerFactor, ite_eq_left hv, inv_inv, sub_eq_zero] at ht ht'
    have hq1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hℓ : 0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_pos hq1
    have hc : (ideleClassNormTwist χ 0).localValue v ≠ 0 := by
      intro h
      rw [h, zero_mul] at ht
      exact one_ne_zero ht
    have hpow := mul_left_cancel₀ hc (ht.symm.trans ht')
    have hq0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
    rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0,
      Complex.exp_eq_exp_iff_exists_int] at hpow
    obtain ⟨n, hn⟩ := hpow
    have hlog : Complex.log (Ideal.absNorm v.asIdeal : ℂ) =
        (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hlog] at hn
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.neg_im, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    refine ⟨n, ?_⟩
    field_simp
    nlinarith
  · rw [finiteHeckeEulerFactor, ite_eq_right hv, inv_one] at ht
    exact absurd ht one_ne_zero

/-- Paper: Theorem 11.2.0.2(1)–(2), p. 485. An admitted jet of a finite set of places `T` has
order below the number of places of `T`, and its ordinate is a zero of the reciprocal local
Euler factor at one of them.
Reconstruction: the multiplicity at a point is the number of places of `T` whose reciprocal
Euler factor vanishes there (`orbitalEulerMultiplicity_eq_card`), and an admitted order is
below the multiplicity. -/
theorem orbitalJetIndex_lt_card_and_exists_root (χ : PontryaginDual C𝔽) (T : Finset V) {d : ℝ}
    (j : OrbitalJetIndex χ T d) :
    j.val.2 < T.card ∧
      ∃ v ∈ T, (finiteHeckeEulerFactor χ v ((j.val.1 : ℂ) * Complex.I))⁻¹ = 0 := by
  classical
  have h := ((lt_spectralBoundaryMultiplicity _ _ _).mp j.property).1
  rw [orbitalEulerMultiplicity_eq_card] at h
  refine ⟨h.trans_le (Finset.card_filter_le _ _), ?_⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
  exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩

/-- The inverse square weight is summable along an arithmetic progression. -/
private theorem orbitalLiftTrace_summable_int (a ρ : ℝ) (hρ : 0 < ρ) :
    Summable (fun n : ℤ ↦ ((1 + |a + n * ρ|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine h.congr fun n ↦ ?_
    push_cast
    ring_nf
  have hbase : Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
    refine Summable.of_nat_of_neg (hnat.congr fun n ↦ ?_) (hnat.congr fun n ↦ ?_)
    · simp
    · simp
  let m := min ρ 1
  have hm : 0 < m := lt_min hρ one_pos
  refine (hbase.mul_left (((1 + |a|) / m) ^ 2)).of_nonneg_of_le (fun n ↦ by positivity)
    fun n ↦ ?_
  have hA : 0 < 1 + |a + n * ρ| := by positivity
  have hB : 0 < 1 + |(n : ℝ)| := by positivity
  have h1 : m * (1 + |(n : ℝ)|) ≤ 1 + ρ * |(n : ℝ)| := by
    have := min_le_left ρ 1
    have := min_le_right ρ 1
    nlinarith [abs_nonneg (n : ℝ)]
  have h2 : ρ * |(n : ℝ)| ≤ |a + n * ρ| + |a| := by
    have e : ρ * |(n : ℝ)| = |(a + n * ρ) - a| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ, mul_comm]
    rw [e]
    exact abs_sub _ _
  have hkey : m * (1 + |(n : ℝ)|) ≤ (1 + |a + n * ρ|) * (1 + |a|) := by
    nlinarith [abs_nonneg a, abs_nonneg (a + n * ρ)]
  have e : ((1 + |a|) / m) ^ 2 * ((1 + |(n : ℝ)|) ^ 2)⁻¹ =
      ((m * (1 + |(n : ℝ)|) / (1 + |a|)) ^ 2)⁻¹ := by
    field_simp
  rw [e]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_iff₀ (by positivity)).mpr hkey

/-- Paper: Theorem 11.2.0.2, p. 485, and (11.3.1.4), p. 494. The inverse square weight of the
ordinate is summable over the admitted jets of any finite set of places.
Reconstruction: at a place `v` the ordinates of the zeros of the local Euler factor form one
arithmetic progression of step `2π / log q_v` (`finiteHeckeEulerFactor_root_ordinate_step`),
and the orders of the admitted jets are below the number of places, so the admitted jets inject
into finitely many copies of `ℤ`, along each of which the weight is summable. -/
theorem orbitalJetIndex_summable (χ : PontryaginDual C𝔽) (T : Finset V) (d : ℝ) :
    Summable (fun j : OrbitalJetIndex χ T d ↦ ((1 + |j.val.1|) ^ 2)⁻¹) := by
  classical
  let root (v : V) (t : ℝ) : Prop :=
    (finiteHeckeEulerFactor χ v ((t : ℂ) * Complex.I))⁻¹ = 0
  let ρ (v : V) : ℝ := 2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ)
  let t₀ (v : V) : ℝ := if h : ∃ t, root v t then h.choose else 0
  have hρ (v : V) : 0 < ρ v := div_pos (by positivity)
    (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v))
  choose hk v hvT hv using fun j : OrbitalJetIndex χ T d ↦
    orbitalJetIndex_lt_card_and_exists_root χ T j
  have hn (j : OrbitalJetIndex χ T d) : ∃ n : ℤ, j.val.1 = t₀ (v j) + n * ρ (v j) := by
    have hex : ∃ t, root (v j) t := ⟨_, hv j⟩
    have h0 : root (v j) (t₀ (v j)) := by
      simp only [t₀, dite_eq_left hex]
      exact hex.choose_spec
    exact finiteHeckeEulerFactor_root_ordinate_step χ (v j) h0 (hv j)
  choose n hn using hn
  let φ (j : OrbitalJetIndex χ T d) : (↥T × Fin T.card) × ℤ :=
    ((⟨v j, hvT j⟩, ⟨j.val.2, hk j⟩), n j)
  have hφ : Injective φ := by
    intro i j hij
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at hij
    obtain ⟨⟨hv', hk'⟩, hn'⟩ := hij
    apply Subtype.ext
    apply Prod.ext
    · rw [hn i, hn j, hv', hn']
    · exact hk'
  let g (x : (↥T × Fin T.card) × ℤ) : ℝ := ((1 + |t₀ x.1.1.val + x.2 * ρ x.1.1.val|) ^ 2)⁻¹
  have hg0 : 0 ≤ g := fun x ↦ inv_nonneg.mpr (pow_nonneg (by positivity) 2)
  have hslice (x : ↥T × Fin T.card) : Summable (fun y : ℤ ↦ g (x, y)) :=
    orbitalLiftTrace_summable_int (t₀ x.1.val) (ρ x.1.val) (hρ _)
  have hfinite : Summable (fun x : ↥T × Fin T.card ↦ ∑' y : ℤ, g (x, y)) := Summable.of_finite
  have hg : Summable g := (summable_prod_of_nonneg hg0).mpr ⟨hslice, hfinite⟩
  refine (hg.comp_injective hφ).congr fun j ↦ ?_
  simp only [comp_apply, g, φ]
  rw [← hn j]

open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), pp. 494–496, and (11.2.2.12). On every half-twisted strip,
bounded coordinate functionals and the lifted vectors give, for every rapidly decreasing
coefficient sequence, a nuclear operator whose trace is the sum of the coefficients.
Reconstruction: the infinite form of `primaryDivisorialAbsolutePW_translatedFiniteTrace`; the
functionals are the cutoff jets of `primaryDivisorial_cutoffOrbitalJet`. -/
theorem primaryDivisorialAbsolutePW_orbitalLifts_trace (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hd : 0 ≤ d) (hcard : 2 * ((above(p)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    ∃ X > (0 : ℝ),
      ∃ f : OrbitalJetIndex χ above(p) d → primaryDivisorialAbsolutePWTests (F := F) S X,
      ∀ {α s : ℝ}, 0 ≤ α → 0 ≤ s →
        ∃ (u : P₀ →ₗ[ℂ] CompactIntervalSobolev μ𝔽 L (-α) α s)
          (A : OrbitalJetIndex χ above(p) d → StrongDual ℂ (CompactIntervalSobolev μ𝔽 L (-α) α s))
          (N : ℕ),
          (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
            modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) ∧
          (∀ i j, A i (u (f j).val) = if i = j then 1 else 0) ∧
          ∀ c : OrbitalJetIndex χ above(p) d → ℂ,
            (∃ C : ℝ, ∀ j, (1 + |j.val.1|) ^ (N + 2) * ‖c j‖ ≤ C) →
            ∃ R : nuclearEndomorphisms (CompactIntervalSobolev μ𝔽 L (-α) α s),
              (∀ x, R.val x = ∑' j, (c j * A j x) • u (f j).val) ∧
              hilbertTrace R = ∑' j, c j := by
  classical
  intro ω
  obtain ⟨X, hX, f, hbi, hgrow⟩ :=
    primaryDivisorialAbsolutePW_orbitalLifts S hPic χ hω p hpS hχ hd hcard
  refine ⟨X, hX, f, fun {α s} hα hs ↦ ?_⟩
  obtain ⟨u, Cu, N, hu, hub⟩ := hgrow hα hs
  obtain ⟨B, hB, hbox⟩ := primaryDivisorialAbsolutePW_support S hPic ω hω hX
  let b₀ := Real.log B⁻¹
  let E := L ⁻¹' Ici b₀
  have hE : MeasurableSet E := orbitalJet_logNorm_continuous.measurable measurableSet_Ici
  choose Ck hCk using fun k : ℕ ↦ primaryDivisorial_cutoffOrbitalJet (F := F) b₀ k hα hs
  choose A hA hrow using fun i : OrbitalJetIndex χ above(p) d ↦ hCk i.val.2 χ i.val.1
  let CA := ∑ k ∈ Finset.range (above(p)).card, max (Ck k) 0
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hAb (i : OrbitalJetIndex χ above(p) d) : ‖A i‖ ≤ CA :=
    (hA i).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (f := fun k ↦ max (Ck k) 0) (fun k _ ↦ le_max_right _ _)
      (Finset.mem_range.mpr (orbitalJetIndex_lt_card_and_exists_root χ _ i).1)))
  have hrep (i : OrbitalJetIndex χ above(p) d)
      (b : primaryDivisorialAbsolutePWTests (F := F) S X) :
      A i (u b.val) = ∫ g, homogeneousAdelicTheta ω b.val.val g *
        spectralZeroJet χ 0 i.val.1 i.val.2 g ∂μ𝔽 := by
    rw [hrow, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hu b.val] with g hg
    by_cases h : g ∈ E
    · rw [indicator_of_mem h, hg]
      exact modulationWeight_half_mul_spectralZeroJet χ _ _ _ g
    · rw [indicator_of_notMem h]
      have hz : homogeneousAdelicTheta ω b.val.val g = 0 := not_not.mp fun hn ↦ h
        (Real.log_le_log (inv_pos.mpr hB) (hbox b.val b.property (subset_tsupport _ hn)))
      rw [hz, zero_mul]
  have hdelta (i j : OrbitalJetIndex χ above(p) d) :
      A i (u (f j).val) = if i = j then 1 else 0 :=
    (hrep i (f j)).trans (hbi i j)
  refine ⟨u, A, N, hu, hdelta, fun c ⟨Cc, hCc⟩ ↦ ?_⟩
  let w (j : OrbitalJetIndex χ above(p) d) : ℝ := ((1 + |j.val.1|) ^ 2)⁻¹
  have hw : Summable w := orbitalJetIndex_summable χ above(p) d
  have hw0 (j : OrbitalJetIndex χ above(p) d) : 0 ≤ w j := inv_nonneg.mpr (by positivity)
  have hcN (j : OrbitalJetIndex χ above(p) d) :
      (1 + |j.val.1|) ^ N * ‖c j‖ ≤ max Cc 0 * w j := by
    have hpos : 0 < (1 + |j.val.1|) ^ 2 := by positivity
    have e : (1 + |j.val.1|) ^ N * ‖c j‖ = ((1 + |j.val.1|) ^ (N + 2) * ‖c j‖) * w j := by
      simp only [w, pow_add]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right ((hCc j).trans (le_max_left _ _)) (hw0 j)
  have hc (j : OrbitalJetIndex χ above(p) d) : ‖c j‖ ≤ max Cc 0 * w j :=
    (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by linarith [abs_nonneg j.val.1]))).trans (hcN j)
  let M := CA * max Cu 0 * max Cc 0
  have hterm (j : OrbitalJetIndex χ above(p) d) :
      ‖c j • A j‖ * ‖u (f j).val‖ ≤ M * w j := by
    rw [norm_smul]
    calc ‖c j‖ * ‖A j‖ * ‖u (f j).val‖
        ≤ ‖c j‖ * CA * (max Cu 0 * (1 + |j.val.1|) ^ N) := by
          gcongr
          · exact hAb j
          · exact (hub j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = CA * max Cu 0 * ((1 + |j.val.1|) ^ N * ‖c j‖) := by ring
      _ ≤ CA * max Cu 0 * (max Cc 0 * w j) :=
          mul_le_mul_of_nonneg_left (hcN j) (mul_nonneg hCA (le_max_right _ _))
      _ = M * w j := by ring
  let Rk (j : OrbitalJetIndex χ above(p) d) :
      nuclearEndomorphisms (CompactIntervalSobolev μ𝔽 L (-α) α s) :=
    ⟨(c j • A j).smulRight (u (f j).val), smulRight_mem_nuclearEndomorphisms _ _⟩
  have hRk (j : OrbitalJetIndex χ above(p) d) : traceNorm (Rk j) ≤ M * w j := by
    rw [traceNorm_smulRight]
    exact hterm j
  have hsum : Summable (fun j ↦ (Rk j).val) :=
    Summable.of_norm_bounded (hw.mul_left M) fun j ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact hterm j
  have hHas := hsum.hasSum
  obtain ⟨hnuc, -⟩ := traceNorm_le_of_hasSum Rk _ hHas (fun j ↦ M * w j) (hw.mul_left M) hRk
  let R : nuclearEndomorphisms (CompactIntervalSobolev μ𝔽 L (-α) α s) := ⟨_, hnuc⟩
  refine ⟨R, fun x ↦ ?_, ?_⟩
  · change (∑' j, (Rk j).val) x = _
    refine ((ContinuousLinearMap.apply ℂ _ x).hasSum hHas).tsum_eq.symm.trans
      (tsum_congr fun j ↦ ?_)
    rfl
  · obtain ⟨hT, hK, -, hlim⟩ := traceNorm_tendsto_of_hasSum_subseries Rk _ hHas
      (fun j ↦ M * w j) (hw.mul_left M) hRk
      (fun I : Finset (OrbitalJetIndex χ above(p) d) ↦ (I : Set (OrbitalJetIndex χ above(p) d)))
      atTop (fun i ↦ Filter.eventually_atTop.mpr ⟨{i}, fun I hI ↦ hI (Finset.mem_singleton_self i)⟩)
    let K (I : Finset (OrbitalJetIndex χ above(p) d)) :
        nuclearEndomorphisms (CompactIntervalSobolev μ𝔽 L (-α) α s) := ⟨_, hK I⟩
    change Tendsto (fun I ↦ traceNorm (R - K I)) atTop (𝓝 0) at hlim
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := CompactIntervalSobolev μ𝔽 L (-α) α s)
    have hfin (I : Finset (OrbitalJetIndex χ above(p) d)) :
        hilbertTrace (K I) = ∑ i ∈ I, c i := by
      have he : K I = ∑ i ∈ I, Rk i := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact Finset.tsum_subtype I (fun i ↦ (Rk i).val)
      rw [he, ← htr, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [htr]
      change hilbertTrace ⟨(c i • A i).smulRight (u (f i).val), _⟩ = _
      rw [hilbertTrace_smulRight]
      change c i * A i (u (f i).val) = c i
      rw [hdelta, ite_eq_left rfl, mul_one]
    have hconv : Tendsto (fun I : Finset (OrbitalJetIndex χ above(p) d) ↦ ∑ i ∈ I, c i) atTop
        (𝓝 (hilbertTrace R)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun I ↦ ?_) hlim
      have hsub : hilbertTrace R - hilbertTrace (K I) = hilbertTrace (R - K I) := by
        rw [← htr, ← htr, ← htr]
        exact (tr.map_sub R (K I)).symm
      calc ‖∑ i ∈ I, c i - hilbertTrace R‖ = ‖hilbertTrace R - ∑ i ∈ I, c i‖ :=
            norm_sub_rev _ _
        _ = ‖hilbertTrace R - hilbertTrace (K I)‖ := by rw [hfin I]
        _ = ‖hilbertTrace (R - K I)‖ := congrArg (fun z : ℂ ↦ ‖z‖) hsub
        _ ≤ traceNorm (R - K I) := norm_hilbertTrace_le _
    have hcs : Summable c := Summable.of_norm_bounded (hw.mul_left (max Cc 0)) hc
    exact tendsto_nhds_unique hconv hcs.hasSum

end OrbitalLifts

end RiemannMasullo
