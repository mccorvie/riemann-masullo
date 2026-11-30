module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import RiemannMasullo.Ch07_SchauderBasesZeta.Sec3b
import RiemannMasullo.Ch11_ShellStructure.Sec3_FixedBox
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Trace
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Division
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Jets

/-! # Synthesis in one Fourier box and the smooth expansion of one packet

Masullo, (11.3.1.3)–(11.3.1.4), p. 494 ("we are going to omit all of this").

* `primaryDivisorialAbsolutePW_orbitalSynthesis`: the Fourier-side lifts `h j` of
  `primaryDivisorialAbsolutePW_orbitalLiftsFourier` grow at most polynomially against every
  continuous seminorm, so `∑ c j • h j` converges in the complete space of S-adelic tests for
  every rapidly decreasing family `c`. The sum `H` vanishes off the compact box and is polar
  (polarity is two continuous conditions), so `boxTestOfFourier S H` is a box test. On the
  closed subspace of the S-adelic tests whose box test is polar, every half-twisted strip map is
  continuous (`orbitalLift_stripBound`), and on box tests every jet is a bounded functional of
  the strip image (`primaryDivisorial_cutoffOrbitalJet`); so the strip image of `H` is the sum
  of the images of the lifts and the jets of `H` are the `c j`.
* `primaryDivisorialAbsolutePW_packetExpansion`: for a box test `f`, the jets `c j` of `f`
  decay rapidly (`polarTest_orbitalJet_rapidDecay`); synthesis gives `f_c` with the same jets;
  `g = f - f_c` has no jets, so it lies in the smooth denominator
  (`mem_divisorialThetaStage_iff_orbitalJet_eq_zero`).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal

set_option quotPrecheck false

namespace RiemannMasullo

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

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
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽
/-- The homogeneous theta class of a polar test. -/
local notation "θq(" χ ")" =>
  ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ
/-- The theta denominator of one prime packet, pulled back to the polar tests. -/
local notation "Den(" χ ", " p ")" =>
  ((divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap θq(χ) : Submodule ℂ P₀)

/-! ## Helpers -/

/-- The half twist of the vector and the half twist of the row cancel. (A copy of the private
`orbitalLiftTrace_row_cancel` of `Sec3_OrbitalLifts_Trace.lean`.) -/
private theorem synthesis_row_cancel (χ : PontryaginDual C𝔽) (t : ℝ) (k : ℕ)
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

/-- Two half-twisted strip maps of the polar tests agree: elements of the strip space that
agree almost everywhere are equal. -/
private theorem synthesis_stripMap_eq (χ : PontryaginDual C𝔽) {α s : ℝ}
    (u u' : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (hu' : ∀ b, (u' b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (b : P₀) : u b = u' b :=
  Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hu b).trans (hu' b).symm))

/-- Every half-twisted strip map is bounded on the polar box tests of Fourier-side tests by
one continuous seminorm of the Fourier-side test. -/
private theorem synthesis_stripBound (S : Finset V) (χ : PontryaginDual C𝔽) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    ∃ q : Seminorm ℂ B(S), Continuous q ∧
      ∀ (h : B(S)) (b : P₀), b.val = boxTestOfFourier S h → ‖u b‖ ≤ q h := by
  obtain ⟨u', hu', q, hqc, hq⟩ := orbitalLift_stripBound S χ hα hs
  refine ⟨q, hqc, fun h b hb ↦ ?_⟩
  obtain ⟨b, hbp⟩ := b
  simp only at hb
  subst hb
  rw [synthesis_stripMap_eq χ u u' hu hu']
  exact hq h hbp

/-- On the tests of a fixed box, every orbital jet is a bounded functional of the image in
every half-twisted strip: the theta functions of the box are supported above one norm, where
the jet is the cutoff jet of `primaryDivisorial_cutoffOrbitalJet`. -/
private theorem synthesis_jetFunctional (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) {X : ℝ} (hX : 0 < X)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (t : ℝ) (k : ℕ) :
    ∃ Λ : StrongDual ℂ Strip(α, s), ∀ f ∈ primaryDivisorialAbsolutePWTests (F := F) S X,
      Λ (u f) = jet(χ, t, k, f) := by
  obtain ⟨B, hB, hbox⟩ := primaryDivisorialAbsolutePW_support S hPic (χ.comp res) hω hX
  let b₀ := Real.log B⁻¹
  let E := L ⁻¹' Ici b₀
  have hE : MeasurableSet E := orbitalJet_logNorm_continuous.measurable measurableSet_Ici
  obtain ⟨_, hC⟩ := primaryDivisorial_cutoffOrbitalJet (F := F) b₀ k hα hs
  obtain ⟨Λ, -, hrow⟩ := hC χ t
  refine ⟨Λ, fun f hf ↦ ?_⟩
  rw [hrow, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [hu f] with g hg
  by_cases h : g ∈ E
  · rw [indicator_of_mem h, hg]
    exact synthesis_row_cancel χ _ _ _ g
  · rw [indicator_of_notMem h]
    have hz : homogeneousAdelicTheta (χ.comp res) f.val g = 0 := not_not.mp fun hn ↦ h
      (Real.log_le_log (inv_pos.mpr hB) (hbox f hf (subset_tsupport _ hn)))
    rw [hz, zero_mul]

/-- A family of S-adelic tests that every continuous seminorm bounds by a summable weight is
summable: the space is complete and its topology is given by seminorms. -/
private theorem synthesis_summable (S : Finset V) {ι : Type*} (a : ι → B(S)) (w : ι → ℝ)
    (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (h : ∀ q : Seminorm ℂ B(S), Continuous q → ∃ C : ℝ, ∀ i, q (a i) ≤ C * w i) :
    Summable a := by
  have := sAdeleSchwartz_complete (F := F) S
  have hp := SchwartzBruhat.withSeminorms (Multiplicative (SAdeleRing F S))
  choose C hC using fun i ↦
    h (SchwartzBruhat.seminormFamily (Multiplicative (SAdeleRing F S)) i) (hp.continuous_seminorm i)
  refine summable_iff_vanishing.mpr fun e he ↦ ?_
  obtain ⟨s, r, hr, hball⟩ := (hp.mem_nhds_iff 0 e).mp he
  let K : ℝ := ∑ i ∈ s, |C i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨t₀, ht₀⟩ := hw.vanishing (Metric.ball_mem_nhds (0 : ℝ)
    (show 0 < r / (K + 1) by positivity))
  refine ⟨t₀, fun t ht ↦ hball ?_⟩
  rw [Seminorm.mem_ball_zero]
  have hwt : ∑ j ∈ t, w j < r / (K + 1) := by
    have := ht₀ t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans_lt this
  have hle (j : ι) : (s.sup (SchwartzBruhat.seminormFamily _)) (a j) ≤ K * w j :=
    Seminorm.finset_sup_apply_le (mul_nonneg hK (hw0 j)) fun i hi ↦
      (hC i j).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) hi)) (hw0 j))
  have hlt : K * (r / (K + 1)) < r := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  calc (s.sup (SchwartzBruhat.seminormFamily _)) (∑ j ∈ t, a j)
      ≤ ∑ j ∈ t, (s.sup (SchwartzBruhat.seminormFamily _)) (a j) :=
        Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) t a
    _ ≤ ∑ j ∈ t, K * w j := Finset.sum_le_sum fun j _ ↦ hle j
    _ = K * ∑ j ∈ t, w j := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (r / (K + 1)) := mul_le_mul_of_nonneg_left hwt.le hK
    _ < r := hlt

/-- The Fourier boxes increase with their size. -/
private theorem synthesis_box_mono (S : Finset V) {X Y : ℝ} (h : X ≤ Y) :
    sLocalPWBox S X ⊆ sLocalPWBox S Y :=
  fun _ hx ↦ ⟨fun w ↦ (hx.1 w).trans h, fun v ↦ (hx.2 v).trans h⟩

/-- The absolute Paley–Wiener levels increase with the size of the box. -/
private theorem synthesis_tests_mono (S : Finset V) {X Y : ℝ} (h : X ≤ Y) :
    primaryDivisorialAbsolutePWTests (F := F) S X ≤
      primaryDivisorialAbsolutePWTests (F := F) S Y := by
  intro f hf
  obtain ⟨g', hg', hgf⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hf)
  obtain ⟨g, hg, hc, hs⟩ := (mem_sLocalPWTests le_rfl _ g').mp hg'
  exact Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨g', (mem_sLocalPWTests le_rfl _ g').mpr
    ⟨g, hg, hc, hs.trans (preimage_mono (synthesis_box_mono S h))⟩, hgf⟩)

/-! ## Synthesis and the smooth expansion -/

open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. Synthesis in one box: every rapidly decreasing family
of jets is the family of jets of one box test, whose strip image is the norm-convergent sum of
the coefficients times the images of the lifts.
Reconstruction: sum the Fourier-side tests of `primaryDivisorialAbsolutePW_orbitalLiftsFourier`
in the complete space of S-adelic tests (`sAdeleSchwartz_complete`); the box is compact
(`isCompact_sLocalPWBox`), polarity and jets are continuous. -/
theorem primaryDivisorialAbsolutePW_orbitalSynthesis (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    let J := OrbitalJetIndex χ above(p) d
    ∃ X₀ > (0 : ℝ), ∃ v : J → primaryDivisorialAbsolutePWTests (F := F) S X₀,
      (∀ i j : J, jet(χ, i.val.1, i.val.2, (v j).val) = if i = j then 1 else 0) ∧
      (∀ {α s : ℝ}, 0 ≤ α → 0 ≤ s → ∀ u : P₀ →ₗ[ℂ] Strip(α, s),
        (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
        ∃ (C : ℝ) (N : ℕ), ∀ j : J, ‖u (v j).val‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
      ∀ c : J → ℂ, (∀ M : ℕ, ∃ C : ℝ, ∀ j : J, (1 + |j.val.1|) ^ M * ‖c j‖ ≤ C) →
        ∃ f ∈ primaryDivisorialAbsolutePWTests (F := F) S X₀,
          (∀ j : J, jet(χ, j.val.1, j.val.2, f) = c j) ∧
          ∀ {α s : ℝ}, 0 ≤ α → 0 ≤ s → ∀ u : P₀ →ₗ[ℂ] Strip(α, s),
            (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
              modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
            HasSum (fun j : J ↦ c j • u (v j).val) (u f) := by
  intro ω J
  have hd : 0 ≤ d := le_trans (by positivity) hcard
  obtain ⟨X, hX, h, hh, hbi, hgrow⟩ :=
    primaryDivisorialAbsolutePW_orbitalLiftsFourier S hPic χ hω p hpS hχ hd hcard
  -- The lifts.
  have hmem (j : J) : (⟨boxTestOfFourier S (h j), (hh j).2.2⟩ : P₀) ∈
      primaryDivisorialAbsolutePWTests (F := F) S X :=
    boxTestOfFourier_mem_absolutePWTests S (h j) (hh j).1 (hh j).2.1 (hh j).2.2
  let v : J → primaryDivisorialAbsolutePWTests (F := F) S X := fun j ↦ ⟨_, hmem j⟩
  -- The box test map is linear, and its polar part is a closed subspace.
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let box : B(S) →ₗ[ℂ] ℬ𝔸 := (sAdeleSchwartzToGlobal F S).comp (T.comp (T.comp T)).toLinearMap
  have hbox (x : B(S)) : box x = boxTestOfFourier S x := by
    change sAdeleSchwartzToGlobal F S (T (T (T x))) = _
    rw [hT, hT, hT]
    rfl
  let Pol : Submodule ℂ B(S) := (adelePolarSubspace F).comap box
  have hPol (x : B(S)) : x ∈ Pol ↔ x zeroₛ = 0 ∧ sAdeleSchwartzFourier x zeroₛ = 0 := by
    change box x ∈ P₀ ↔ _
    rw [hbox]
    exact boxTestOfFourier_mem_polar_iff S x
  have hPolc : IsClosed (Pol : Set B(S)) := by
    have e : (Pol : Set B(S)) =
        {x : B(S) | x zeroₛ = 0} ∩ {x : B(S) | sAdeleSchwartzFourier x zeroₛ = 0} :=
      Set.ext fun x ↦ hPol x
    rw [e]
    exact (isClosed_eq (continuous_sAdeleSchwartz_eval 0) continuous_const).inter
      (isClosed_eq (continuous_sAdeleSchwartzFourier_apply_zero S) continuous_const)
  let Φ : Pol →ₗ[ℂ] P₀ := (box.domRestrict Pol).codRestrict P₀ fun x ↦ x.2
  have hΦ (x : Pol) : (Φ x).val = boxTestOfFourier S x.val := hbox x.val
  have hhPol (j : J) : h j ∈ Pol := by
    change box (h j) ∈ P₀
    rw [hbox]
    exact (hh j).2.2
  have hΦv (j : J) : Φ ⟨h j, hhPol j⟩ = (v j).val := Subtype.ext (hΦ _)
  -- Every strip map is continuous on the polar part.
  have hcont {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
      (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
        modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) :
      Continuous (u.comp Φ) := by
    obtain ⟨q, hqc, hq⟩ := synthesis_stripBound S χ hα hs u hu
    refine continuous_of_continuousAt_zero (u.comp Φ) ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hq0 : Tendsto (fun x : Pol ↦ q x.val) (𝓝 0) (𝓝 0) := by
      have := (hqc.comp continuous_subtype_val).tendsto (0 : Pol)
      simpa [Function.comp_def] using this
    filter_upwards [hq0.eventually (gt_mem_nhds hε)] with x hx
    rw [dist_zero_right]
    exact (hq x.val (Φ x) (hΦ x)).trans_lt hx
  refine ⟨X, hX, v, fun i j ↦ hbi i j, fun {α s} hα hs u hu ↦ ?_, fun c hc ↦ ?_⟩
  · -- Polynomial growth of the lifts.
    obtain ⟨q, hqc, hq⟩ := synthesis_stripBound S χ hα hs u hu
    obtain ⟨C, N, hCN⟩ := hgrow q hqc
    exact ⟨C, N, fun j ↦ (hq (h j) (v j).val rfl).trans (hCN j)⟩
  · -- Synthesis: the series of the Fourier-side tests converges.
    let w : J → ℝ := fun j ↦ ((1 + |j.val.1|) ^ 2)⁻¹
    have hw : Summable w := orbitalJetIndex_summable χ above(p) d
    have hw0 (j : J) : 0 ≤ w j := inv_nonneg.mpr (by positivity)
    have hsum : Summable (fun j ↦ c j • h j) := by
      refine synthesis_summable S _ w hw hw0 fun q hq ↦ ?_
      obtain ⟨Cq, N, hCN⟩ := hgrow q hq
      obtain ⟨Cc, hCc⟩ := hc (N + 2)
      refine ⟨max Cq 0 * max Cc 0, fun j ↦ ?_⟩
      rw [map_smul_eq_mul]
      have hpos : 0 < (1 + |j.val.1|) ^ 2 := by positivity
      have e : ‖c j‖ * (1 + |j.val.1|) ^ N = ((1 + |j.val.1|) ^ (N + 2) * ‖c j‖) * w j := by
        simp only [w, pow_add]
        field_simp
      calc ‖c j‖ * q (h j) ≤ ‖c j‖ * (max Cq 0 * (1 + |j.val.1|) ^ N) :=
            mul_le_mul_of_nonneg_left ((hCN j).trans (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (by positivity))) (norm_nonneg _)
        _ = max Cq 0 * (‖c j‖ * (1 + |j.val.1|) ^ N) := by ring
        _ = max Cq 0 * (((1 + |j.val.1|) ^ (N + 2) * ‖c j‖) * w j) := by rw [e]
        _ ≤ max Cq 0 * (max Cc 0 * w j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((hCc j).trans (le_max_left _ _)) (hw0 j)) (le_max_right _ _)
        _ = max Cq 0 * max Cc 0 * w j := by ring
    obtain ⟨H, hH⟩ := hsum
    -- The sum is polar.
    have hHPol : H ∈ Pol := hPolc.mem_of_tendsto hH
      (Eventually.of_forall fun t ↦ Pol.sum_mem fun j _ ↦ Pol.smul_mem _ (hhPol j))
    have hHP : HasSum (fun j ↦ (⟨c j • h j, Pol.smul_mem _ (hhPol j)⟩ : Pol)) ⟨H, hHPol⟩ :=
      (IsInducing.subtypeVal.hasSum_iff (g := Pol.subtype) _ _).mp hH
    -- The sum vanishes off the box.
    have hzero (x : Multiplicative (SAdeleRing F S))
        (hx : x ∉ Multiplicative.toAdd ⁻¹' sLocalPWBox S X) : H x = 0 := by
      let ev : B(S) →+ ℂ :=
        { toFun := fun f ↦ f x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hev : Continuous ev := continuous_sAdeleSchwartz_eval (Multiplicative.toAdd x)
      refine (hH.map ev hev).unique ?_
      convert hasSum_zero with j
      change c j * h j x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx ((hh j).2.1 hx')), mul_zero]
    have : T2Space (SAdeleRing F S) := inferInstanceAs
      (T2Space (((w : InfinitePlace F) → w.Completion) × ((w : S) → w.val.adicCompletion F)))
    have hclosed : IsClosed (Multiplicative.toAdd ⁻¹' sLocalPWBox S X :
        Set (Multiplicative (SAdeleRing F S))) :=
      (isCompact_sLocalPWBox (S := S) X).isClosed.preimage continuous_toAdd
    have hcompact : IsCompact (Multiplicative.toAdd ⁻¹' sLocalPWBox S X :
        Set (Multiplicative (SAdeleRing F S))) := by
      have := (isCompact_sLocalPWBox (S := S) X).image (continuous_ofAdd (X := SAdeleRing F S))
      rwa [Equiv.image_eq_preimage_symm] at this
    have hHc : HasCompactSupport H := HasCompactSupport.intro' hcompact hclosed hzero
    have hHs : tsupport H ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X :=
      closure_minimal (fun x hx ↦ by_contra fun h' ↦ hx (hzero x h')) hclosed
    have hpolH : boxTestOfFourier S H ∈ P₀ := by
      rw [← hbox]
      exact hHPol
    have hfc := boxTestOfFourier_mem_absolutePWTests S H hHc hHs hpolH
    have hΦH : Φ ⟨H, hHPol⟩ = ⟨boxTestOfFourier S H, hpolH⟩ := Subtype.ext (hΦ _)
    -- The strip images of the partial sums converge on every strip.
    have himage {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
        (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) :
        HasSum (fun j : J ↦ c j • u (v j).val) (u ⟨boxTestOfFourier S H, hpolH⟩) := by
      have hs := hHP.map (u.comp Φ) (hcont hα hs u hu)
      rw [LinearMap.comp_apply, hΦH] at hs
      convert hs using 1
      funext j
      change c j • u (v j).val = u (Φ (c j • ⟨h j, hhPol j⟩))
      rw [map_smul, hΦv, map_smul]
    refine ⟨⟨boxTestOfFourier S H, hpolH⟩, hfc, fun j ↦ ?_, fun {α s} hα hs u hu ↦
      himage hα hs u hu⟩
    -- The jets of the sum.
    obtain ⟨u₀, hu₀, -⟩ := orbitalLift_stripBound S χ (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    obtain ⟨Λ, hΛ⟩ := synthesis_jetFunctional S hPic χ hω hX (le_refl (0 : ℝ))
      (le_refl (0 : ℝ)) u₀ hu₀ j.val.1 j.val.2
    have hδ (i : J) : Λ (u₀ (v i).val) = if j = i then 1 else 0 :=
      (hΛ _ (v i).property).trans (hbi j i)
    have hs := (himage (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) u₀ hu₀).map Λ.toLinearMap Λ.continuous
    have e : (Λ.toLinearMap ∘ fun i : J ↦ c i • u₀ (v i).val) =
        fun i ↦ if i = j then c j else 0 := by
      funext i
      change Λ (c i • u₀ (v i).val) = _
      rw [map_smul, hδ i, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    rw [e] at hs
    exact (hΛ _ hfc).symm.trans (hs.unique (hasSum_ite_eq j (c j)))

open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. The smooth expansion in one packet: every polar test
of a box `X ≥ X₀` is, modulo a test of the same box in the smooth packet denominator, the
norm-convergent sum of its orbital jets times the lifts; its jets decay faster than every
power; and the jets vanish on the smooth denominator.
Reconstruction: `polarTest_orbitalJet_rapidDecay`, `primaryDivisorialAbsolutePW_orbitalSynthesis`
and `mem_divisorialThetaStage_iff_orbitalJet_eq_zero`. -/
theorem primaryDivisorialAbsolutePW_packetExpansion (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    let J := OrbitalJetIndex χ above(p) d
    let jet : J → P₀ → ℂ := fun j f ↦
      ∫ g, homogeneousAdelicTheta ω f.val g * spectralZeroJet χ 0 j.val.1 j.val.2 g ∂μ𝔽
    let Den : Submodule ℂ P₀ := (divisorialThetaStage ω above(p)).comap
      ((homogeneousAdelicThetaLinearMap F ω).domRestrict P₀).ker.mkQ
    ∃ X₀ > (0 : ℝ), ∃ v : J → primaryDivisorialAbsolutePWTests (F := F) S X₀,
      (∀ i j : J, jet i (v j).val = if i = j then 1 else 0) ∧
      (∀ f ∈ Den, ∀ j, jet j f = 0) ∧
      (∀ (f : P₀) (M : ℕ), ∃ C : ℝ, ∀ j : J, (1 + |j.val.1|) ^ M * ‖jet j f‖ ≤ C) ∧
      ∀ {X α s : ℝ}, X₀ ≤ X → 0 ≤ α → 0 ≤ s → ∀ u : P₀ →ₗ[ℂ] Strip(α, s),
        (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
        (∃ (C : ℝ) (N : ℕ), ∀ j : J, ‖u (v j).val‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
        ∀ f ∈ primaryDivisorialAbsolutePWTests (F := F) S X,
          ∃ g ∈ primaryDivisorialAbsolutePWTests (F := F) S X ⊓ Den,
            HasSum (fun j : J ↦ jet j f • u (v j).val) (u f - u g) := by
  intro ω J jet Den
  obtain ⟨X₀, hX₀, v, hbi, hgrow, hsyn⟩ :=
    primaryDivisorialAbsolutePW_orbitalSynthesis S hPic χ hω p hpS hχ hcard
  have hDen (f : P₀) : f ∈ Den ↔ ∀ j : J, jet j f = 0 :=
    mem_divisorialThetaStage_iff_orbitalJet_eq_zero χ p hχ hcard f
  -- The admitted orders are below the number of places over `p`.
  have hk (j : J) : j.val.2 < (above(p)).card := by
    have h := ((lt_spectralBoundaryMultiplicity _ _ _).mp j.property).1
    rw [orbitalEulerMultiplicity_eq_card] at h
    exact h.trans_le (Finset.card_filter_le _ _)
  -- The jets of a polar test decay rapidly, uniformly in the order.
  have hdecay (f : P₀) (M : ℕ) : ∃ C : ℝ, ∀ j : J, (1 + |j.val.1|) ^ M * ‖jet j f‖ ≤ C := by
    choose C hC using fun k : ℕ ↦ polarTest_orbitalJet_rapidDecay χ f k M
    refine ⟨∑ k ∈ Finset.range (above(p)).card, max (C k) 0, fun j ↦ ?_⟩
    exact (hC j.val.2 j.val.1).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (f := fun k ↦ max (C k) 0) (fun k _ ↦ le_max_right _ _) (Finset.mem_range.mpr (hk j))))
  refine ⟨X₀, hX₀, v, hbi, fun f hf ↦ (hDen f).mp hf, hdecay,
    fun {X α s} hX hα hs u hu ↦ ⟨hgrow hα hs u hu, fun f hf ↦ ?_⟩⟩
  -- Synthesize the jets of `f` in the box `X₀`; the difference has no jets.
  obtain ⟨fc, hfc, hjet, hsum⟩ := hsyn (fun j ↦ jet j f) (hdecay f)
  have hfcX : fc ∈ primaryDivisorialAbsolutePWTests (F := F) S X := synthesis_tests_mono S hX hfc
  have hsub : f - fc ∈ primaryDivisorialAbsolutePWTests (F := F) S X :=
    Submodule.sub_mem _ hf hfcX
  obtain ⟨u₀, hu₀, -⟩ := orbitalLift_stripBound S χ (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  refine ⟨f - fc, Submodule.mem_inf.mpr ⟨hsub, (hDen _).mpr fun j ↦ ?_⟩, ?_⟩
  · obtain ⟨Λ, hΛ⟩ := synthesis_jetFunctional S hPic χ hω (lt_of_lt_of_le hX₀ hX)
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) u₀ hu₀ j.val.1 j.val.2
    calc jet j (f - fc) = Λ (u₀ (f - fc)) := (hΛ _ hsub).symm
      _ = Λ (u₀ f) - Λ (u₀ fc) := by rw [map_sub, map_sub]
      _ = jet j f - jet j f := congrArg₂ (· - ·) (hΛ f hf) ((hΛ fc hfcX).trans (hjet j))
      _ = 0 := sub_self _
  · rw [map_sub, sub_sub_cancel]
    exact hsum hα hs u hu

end RiemannMasullo
