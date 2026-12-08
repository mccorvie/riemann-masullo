module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import RiemannMasullo.ForMathlib.Analysis.InnerProductSpace.JordanDilation
import RiemannMasullo.Ch11_ShellStructure.Sec3_FixedBox
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Trace
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Dilation
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Synthesis

/-! # One prime packet: the unconditional expansion by jet blocks

Masullo, (11.3.1.3)–(11.3.1.4), p. 494.

The ordinates of the admitted jets of the packet over `p` are zeros of local Euler factors at
the places `v` over `p`. Those of one factor form one coset of `(2π / log q_v) ℤ`, and
`log q_v = f_v log p` with `f_v ≥ 1`, so each such coset is a union of `f_v` cosets of
`(2π / log p) ℤ`.

For the packet basis, the coordinates are the cutoff jets of `primaryDivisorial_cutoffOrbitalJet`
at the support bound of the box (`primaryDivisorialAbsolutePW_support`): bounded uniformly, equal
to the jets on the box tests, and zero on the closed denominator `𝓓`. Let `P` be the orthogonal
projection onto `𝓓ᗮ` and `Q = 𝓗 ⊓ 𝓓ᗮ`. On `Q` the projected lifts `P (u (v j))`, the restricted
coordinates and the compressed dilations `P ∘ T y` satisfy the hypotheses of
`hasSum_blocks_of_jordan_dilation`: density comes from the smooth expansion
(`primaryDivisorialAbsolutePW_packetExpansion`); the dilations keep the box and the denominator
and act on the jets by the binomial unipotent matrix (`adelePolar_forwardDilation`), so the
dilate of a lift has jets only in its own block and expands into finitely many lifts; the
ordinates lie in finitely many cosets of `(2π / log p) ℤ`. The unconditional block expansion
in `Q` is then carried to `Strip ⧸ 𝓓`, and totality follows from it.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal

set_option quotPrecheck false

namespace RiemannMasullo

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

section StageBasisPacket

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "conv(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs φ
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽
/-- The homogeneous theta class of a polar test. -/
local notation "θq(" χ ")" =>
  ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ
/-- The theta denominator of one prime packet, pulled back to the polar tests. -/
local notation "Den(" χ ", " p ")" =>
  ((divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap θq(χ) : Submodule ℂ P₀)

/-! ## One packet -/

/-- The residue cardinality of a place over `p` is a positive power of that of `p`. -/
private theorem packetBasis_log_absNorm (p : HeightOneSpectrum (𝓞 ℚ)) (v : V)
    (hv : v ∈ above(p)) : ∃ f : ℕ, 0 < f ∧
      Real.log (Ideal.absNorm v.asIdeal : ℝ) = f * Real.log (Ideal.absNorm p.asIdeal : ℝ) := by
  have hvp : v.under (𝓞 ℚ) = p := (Set.Finite.mem_toFinset _).mp hv
  let : v.asIdeal.IsPrime := v.isPrime
  let : v.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hvp).symm⟩
  have hn := Ideal.absNorm_pow_inertiaDeg p.asIdeal v.asIdeal
  refine ⟨v.asIdeal.inertiaDeg (𝓞 ℚ), Nat.pos_of_ne_zero fun h0 ↦ ?_, ?_⟩
  · rw [h0, pow_zero] at hn
    have := HeightOneSpectrum.one_lt_absNorm v
    omega
  · rw [← hn, Nat.cast_pow, Real.log_pow]

/-- Paper: Theorem 11.2.0.2(1), p. 485, and §11.3.1.1(2), p. 494. The ordinates of the
admitted jets of one packet lie in finitely many cosets of `(2π / log p) ℤ`.
Reconstruction: at a place `v` above `p` the zeros of the Euler factor are empty (ramified) or
one coset of `(2π / log q_v) ℤ` (`finiteHeckeEulerFactor_root_ordinate_step`), and `log q_v` is
a positive integer multiple of `log p`. -/
theorem orbitalJetIndex_ordinate_cosets (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ))
    (d : ℝ) :
    ∃ A : Finset ℝ, ∀ j : OrbitalJetIndex χ above(p) d, ∃ a ∈ A, ∃ n : ℤ,
      j.val.1 = a + n * (2 * Real.pi / Real.log (Ideal.absNorm p.asIdeal : ℝ)) := by
  classical
  let root (v : V) (t : ℝ) : Prop := (finiteHeckeEulerFactor χ v ((t : ℂ) * Complex.I))⁻¹ = 0
  let t₀ (v : V) : ℝ := if h : ∃ t, root v t then h.choose else 0
  have hf (v : V) : ∃ f : ℕ, v ∈ above(p) → 0 < f ∧
      Real.log (Ideal.absNorm v.asIdeal : ℝ) = f * Real.log (Ideal.absNorm p.asIdeal : ℝ) := by
    by_cases hv : v ∈ above(p)
    · obtain ⟨f, hf⟩ := packetBasis_log_absNorm p v hv
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose f hf using hf
  set ρ : ℝ := 2 * Real.pi / Real.log (Ideal.absNorm p.asIdeal : ℝ) with hρ
  refine ⟨above(p).biUnion fun v ↦ (Finset.range (f v)).image fun k : ℕ ↦ t₀ v + (k : ℝ) * (ρ / f v),
    fun j ↦ ?_⟩
  obtain ⟨-, v, hvT, hv⟩ := orbitalJetIndex_lt_card_and_exists_root χ above(p) j
  have hex : ∃ t, root v t := ⟨_, hv⟩
  have h0 : root v (t₀ v) := by
    simp only [t₀, dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨n, hn⟩ := finiteHeckeEulerFactor_root_ordinate_step χ v h0 hv
  obtain ⟨hfpos, hlog⟩ := hf v hvT
  have hfR : (f v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfpos.ne'
  have hfZ : (f v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hfpos.ne'
  have hρv : 2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) = ρ / f v := by
    rw [hlog, hρ]
    ring
  have hk0 : 0 ≤ n % (f v : ℤ) := Int.emod_nonneg n hfZ
  have hkf : n % (f v : ℤ) < (f v : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hfpos)
  refine ⟨t₀ v + ((n % (f v : ℤ)).toNat : ℝ) * (ρ / f v), Finset.mem_biUnion.mpr ⟨v, hvT,
    Finset.mem_image.mpr ⟨(n % (f v : ℤ)).toNat, Finset.mem_range.mpr (by omega), rfl⟩⟩,
    n / (f v : ℤ), ?_⟩
  have hdiv : (n : ℝ) = (f v : ℝ) * ((n / (f v : ℤ) : ℤ) : ℝ) + ((n % (f v : ℤ) : ℤ) : ℝ) := by
    have := Int.mul_ediv_add_emod n (f v : ℤ)
    exact_mod_cast this.symm
  have hkn : (((n % (f v : ℤ)).toNat : ℕ) : ℝ) = ((n % (f v : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk0
  have hfρ : (f v : ℝ) * (ρ / f v) = ρ := by field_simp
  rw [hn, hρv, hkn, hdiv]
  linear_combination ((n / (f v : ℤ) : ℤ) : ℝ) * hfρ

/-- On every half-twisted strip, the cutoff jets at the support bound of a box are uniformly
bounded coordinates that agree with the orbital jets on the box tests. -/
private theorem packetBasis_cutoffJets (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (T : Finset V) (d : ℝ)
    {X α s : ℝ} (hX : 0 < X) (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    ∃ (a : OrbitalJetIndex χ T d → StrongDual ℂ Strip(α, s)) (C : ℝ), 0 ≤ C ∧
      (∀ j, ‖a j‖ ≤ C) ∧ ∀ (j : OrbitalJetIndex χ T d) (f : P₀),
        f ∈ primaryDivisorialAbsolutePWTests (F := F) S X →
          a j (u f) = jet(χ, j.val.1, j.val.2, f) := by
  have hsupp := primaryDivisorialAbsolutePW_support S hPic (χ.comp res) hω hX
  obtain ⟨B, hB, hbox⟩ := hsupp
  let b₀ := Real.log B⁻¹
  let E := L ⁻¹' Ici b₀
  have hE : MeasurableSet E := orbitalJet_logNorm_continuous.measurable measurableSet_Ici
  choose Ck hCk using fun k : ℕ ↦ primaryDivisorial_cutoffOrbitalJet (F := F) b₀ k hα hs
  choose A hA hrow using fun i : OrbitalJetIndex χ T d ↦ hCk i.val.2 χ i.val.1
  let CA := ∑ k ∈ Finset.range T.card, max (Ck k) 0
  refine ⟨A, CA, Finset.sum_nonneg fun k _ ↦ le_max_right _ _, fun i ↦ ?_, fun i f hf ↦ ?_⟩
  · exact (hA i).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (f := fun k ↦ max (Ck k) 0) (fun k _ ↦ le_max_right _ _)
      (Finset.mem_range.mpr (orbitalJetIndex_lt_card_and_exists_root χ _ i).1)))
  · rw [hrow, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hu f] with g hg
    by_cases h : g ∈ E
    · rw [indicator_of_mem h, hg]
      exact modulationWeight_half_mul_spectralZeroJet χ _ _ _ g
    · rw [indicator_of_notMem h]
      have hz : homogeneousAdelicTheta (χ.comp res) f.val g = 0 := not_not.mp fun hn ↦ h
        (Real.log_le_log (inv_pos.mpr hB) (hbox f hf (subset_tsupport _ hn)))
      rw [hz, zero_mul]


/-- Clauses 2 and 3 from dilations, in a Hilbert space. Let `S₀ ⊇ D₀` be subspaces with closures
`𝓗 ⊇ 𝓓`, and let the coordinates `a j`, indexed by jets `(t, n)`, `n < m t ≤ r`, whose ordinates
lie in finitely many cosets of `(2π / per) ℤ`, be biorthogonal to vectors `e j ∈ S₀`, vanish on
`D₀`, and expand every element of `S₀` modulo `D₀`. Let operators `T y`, locally bounded for
`y ≥ 0`, keep `S₀` and `D₀` and act on the coordinates of `S₀` by `e^{ity}` times the binomial
unipotent matrix. Then the coordinates vanish on `𝓓`, every element of `𝓗` is modulo `𝓓` the
unconditional sum of its jet blocks, and an element of `𝓗` whose coordinates vanish lies in
`𝓓`. The proof applies `hasSum_blocks_of_jordan_dilation` on `𝓗 ⊓ 𝓓ᗮ`. -/
private theorem packetBasis_of_dilations {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℝ → ℕ) (r : ℕ) (hm : ∀ t, m t ≤ r)
    {per : ℝ} (hper : 0 < per) (Aset : Finset ℝ)
    (hA : ∀ t, 0 < m t → ∃ a ∈ Aset, ∃ n : ℤ, t = a + n * (2 * Real.pi / per))
    (S₀ D₀ : Submodule ℂ H) (hD₀ : D₀ ≤ S₀)
    (a : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (e : {j : ℝ × ℕ // j.2 < m j.1} → H)
    (he : ∀ j, e j ∈ S₀) (hbi1 : ∀ j, a j (e j) = 1) (hbi0 : ∀ i j, i ≠ j → a i (e j) = 0)
    (ha0 : ∀ j, ∀ z ∈ D₀, a j z = 0)
    (hexp : ∀ z ∈ S₀, ∃ w ∈ D₀, HasSum (fun j ↦ a j z • e j) (z - w))
    (T : ℝ → H →L[ℂ] H) (hTb : ∀ Y : ℝ, ∃ C : ℝ, ∀ y, 0 ≤ y → y ≤ Y → ‖T y‖ ≤ C)
    (hTS : ∀ y, 0 ≤ y → ∀ z ∈ S₀, T y z ∈ S₀) (hTD : ∀ y, 0 ≤ y → ∀ z ∈ D₀, T y z ∈ D₀)
    (hjet : ∀ (j : {j : ℝ × ℕ // j.2 < m j.1}) (y : ℝ), 0 ≤ y → ∀ z ∈ S₀,
      a j (T y z) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          (if h : i < m j.val.1 then a ⟨(j.val.1, i), h⟩ z else 0)) :
    (∀ j, ∀ x ∈ D₀.topologicalClosure, a j x = 0) ∧
    (∀ x ∈ S₀.topologicalClosure, HasSum (fun t : ℝ ↦ D₀.topologicalClosure.mkQ
      (∑ n ∈ Finset.range r, if h : n < m t then a ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩ else 0))
      (D₀.topologicalClosure.mkQ x)) ∧
    (∀ x ∈ S₀.topologicalClosure, (∀ j, a j x = 0) → x ∈ D₀.topologicalClosure) := by
  set 𝓗 := S₀.topologicalClosure with h𝓗
  set 𝓓 := D₀.topologicalClosure with h𝓓
  have h𝓗cl : IsClosed (𝓗 : Set H) := Submodule.isClosed_topologicalClosure _
  have h𝓓cl : IsClosed (𝓓 : Set H) := Submodule.isClosed_topologicalClosure _
  have h𝓓𝓗 : 𝓓 ≤ 𝓗 := Submodule.topologicalClosure_mono hD₀
  have hcl𝓗 (x : H) (hx : x ∈ 𝓗) : x ∈ closure (S₀ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx
  have hcl𝓓 (x : H) (hx : x ∈ 𝓓) : x ∈ closure (D₀ : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx
  -- The coordinates vanish on `𝓓`.
  have ha𝓓 (j : {j : ℝ × ℕ // j.2 < m j.1}) (x : H) (hx : x ∈ 𝓓) : a j x = 0 :=
    Set.EqOn.closure (f := fun x ↦ a j x) (g := fun _ ↦ 0) (fun z hz ↦ ha0 j z hz)
      (a j).continuous continuous_const (hcl𝓓 x hx)
  -- The dilations keep `𝓗` and `𝓓`.
  have hT𝓗 (y : ℝ) (hy : 0 ≤ y) (x : H) (hx : x ∈ 𝓗) : T y x ∈ 𝓗 := by
    have h := map_mem_closure (T y).continuous (hcl𝓗 x hx) (fun z hz ↦ hTS y hy z hz)
    rw [← Submodule.topologicalClosure_coe] at h
    exact h
  have hT𝓓 (y : ℝ) (hy : 0 ≤ y) (x : H) (hx : x ∈ 𝓓) : T y x ∈ 𝓓 := by
    have h := map_mem_closure (T y).continuous (hcl𝓓 x hx) (fun z hz ↦ hTD y hy z hz)
    rw [← Submodule.topologicalClosure_coe] at h
    exact h
  -- The coordinates of `T y x` for `x ∈ 𝓗`.
  have hjetH (j : {j : ℝ × ℕ // j.2 < m j.1}) (y : ℝ) (hy : 0 ≤ y) (x : H) (hx : x ∈ 𝓗) :
      a j (T y x) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          (if h : i < m j.val.1 then a ⟨(j.val.1, i), h⟩ x else 0) := by
    refine Set.EqOn.closure (f := fun x ↦ a j (T y x)) (g := fun x ↦
        Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
          ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
            (if h : i < m j.val.1 then a ⟨(j.val.1, i), h⟩ x else 0))
      (fun z hz ↦ hjet j y hy z hz) ?_ ?_ (hcl𝓗 x hx)
    · exact (a j).continuous.comp (T y).continuous
    · refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_)
      by_cases h : i < m j.val.1
      · simp only [h, dite_true]
        exact (a _).continuous
      · simp only [h, dite_false]
        exact continuous_const
  -- The projection onto `𝓓ᗮ`.
  have : CompleteSpace 𝓓 := h𝓓cl.completeSpace_coe
  let P : H →L[ℂ] H := 𝓓ᗮ.starProjection
  have hP (x : H) : P x = x - 𝓓.starProjection x := Submodule.starProjection_orthogonal_val x
  have hPsub (x : H) : x - P x ∈ 𝓓 := by
    rw [hP, sub_sub_cancel]
    exact 𝓓.starProjection_apply_mem x
  have hP𝓓 (x : H) (hx : x ∈ 𝓓) : P x = 0 := by
    rw [hP, Submodule.starProjection_eq_self_iff.mpr hx, sub_self]
  have hP𝓗 (x : H) (hx : x ∈ 𝓗) : P x ∈ 𝓗 := by
    rw [hP]
    exact 𝓗.sub_mem hx (h𝓓𝓗 (𝓓.starProjection_apply_mem x))
  have haP (j : {j : ℝ × ℕ // j.2 < m j.1}) (x : H) : a j (P x) = a j x := by
    have h := ha𝓓 j _ (hPsub x)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  -- The Hilbert space `Q = 𝓗 ⊓ 𝓓ᗮ` and the data of `hasSum_blocks_of_jordan_dilation`.
  let Q : Submodule ℂ H := 𝓗 ⊓ 𝓓ᗮ
  have hQcl : IsClosed (Q : Set H) := h𝓗cl.inter (Submodule.isClosed_orthogonal 𝓓)
  have : CompleteSpace Q := hQcl.completeSpace_coe
  have hPQ (x : H) (hx : x ∈ 𝓗) : P x ∈ Q :=
    Submodule.mem_inf.mpr ⟨hP𝓗 x hx, 𝓓ᗮ.starProjection_apply_mem x⟩
  have hQ𝓗 (q : Q) : (q : H) ∈ 𝓗 := (Submodule.mem_inf.mp q.property).1
  have hPid (q : Q) : P q = q :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_inf.mp q.property).2
  let eQ : {j : ℝ × ℕ // j.2 < m j.1} → Q := fun j ↦
    ⟨P (e j), hPQ _ (Submodule.le_topologicalClosure _ (he j))⟩
  let ℓ : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ Q := fun j ↦ (a j).comp Q.subtypeL
  let TQ : ℝ → Q →L[ℂ] Q := fun y ↦ (P.comp ((T (max y 0)).comp Q.subtypeL)).codRestrict Q
    fun q ↦ hPQ _ (hT𝓗 _ (le_max_right _ _) _ (hQ𝓗 q))
  have hbiQ (i j : {j : ℝ × ℕ // j.2 < m j.1}) : ℓ i (eQ j) = if i = j then 1 else 0 := by
    change a i (P (e j)) = _
    rw [haP]
    split_ifs with h
    · subst h
      exact hbi1 i
    · exact hbi0 i j h
  -- Density of the projected lifts in `Q`.
  have hPS (z : H) (hz : z ∈ S₀) :
      P z ∈ closure (Submodule.span ℂ (Set.range fun j ↦ P (e j)) : Set H) := by
    obtain ⟨w, hw, hs⟩ := hexp z hz
    have h := hs.map P P.continuous
    rw [map_sub, hP𝓓 w (Submodule.le_topologicalClosure _ hw), sub_zero] at h
    refine mem_closure_of_tendsto h (Eventually.of_forall fun I ↦ ?_)
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    change P (a j z • e j) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdense : Dense (Submodule.span ℂ (Set.range eQ) : Set Q) := by
    intro q
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : Subtype.val '' (Submodule.span ℂ (Set.range eQ) : Set Q) =
        (Submodule.span ℂ (Set.range fun j ↦ P (e j)) : Set H) := by
      have h1 := Submodule.map_coe Q.subtype (Submodule.span ℂ (Set.range eQ))
      rw [Submodule.map_span, ← Set.range_comp] at h1
      exact h1.symm
    rw [himg, ← hPid q]
    have h := map_mem_closure P.continuous (hcl𝓗 _ (hQ𝓗 q)) (fun z hz ↦ hPS z hz)
    rwa [closure_closure] at h
  -- Local bounds of the compressed dilations.
  have hTQ (Y : ℝ) : ∃ C : ℝ, ∀ y, 0 ≤ y → y ≤ Y → ‖TQ y‖ ≤ C := by
    obtain ⟨C, hC⟩ := hTb Y
    refine ⟨max C 0, fun y hy0 hyY ↦
      ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun q ↦ ?_⟩
    calc ‖TQ y q‖ = ‖P (T (max y 0) q)‖ := rfl
      _ ≤ ‖T (max y 0) q‖ := Submodule.norm_starProjection_apply_le (K := 𝓓ᗮ) _
      _ ≤ ‖T (max y 0)‖ * ‖q‖ := (T _).le_opNorm _
      _ ≤ max C 0 * ‖q‖ := by
        rw [max_eq_left hy0]
        exact mul_le_mul_of_nonneg_right ((hC y hy0 hyY).trans (le_max_left _ _))
          (norm_nonneg _)
  -- The compressed dilate of a lift lies in the span of the lifts of its block.
  have hblock (t : ℝ) : Set.Finite {i : {j : ℝ × ℕ // j.2 < m j.1} | i.val.1 = t} := by
    refine Set.Finite.of_finite_image (f := fun i : {j : ℝ × ℕ // j.2 < m j.1} ↦ i.val.2)
      ((Finset.range r).finite_toSet.subset ?_) ?_
    · rintro _ ⟨i, -, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (i.property.trans_le (hm _)))
    · intro i hi i' hi' h
      exact Subtype.ext (Prod.ext (hi.trans hi'.symm) h)
  have hspan (y : ℝ) (hy : 0 ≤ y) (j : {j : ℝ × ℕ // j.2 < m j.1}) :
      TQ y (eQ j) ∈ Submodule.span ℂ (eQ '' {i | i.val.1 = j.val.1}) := by
    obtain ⟨w, hw, hs⟩ := hexp _ (hTS y hy _ (he j))
    have hoff (i : {j : ℝ × ℕ // j.2 < m j.1}) (hi : i.val.1 ≠ j.val.1) :
        a i (T y (e j)) = 0 := by
      rw [hjet i y hy _ (he j)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      by_cases h : k < m i.val.1
      · rw [dite_eq_left h, hbi0 ⟨(i.val.1, k), h⟩ j fun hij ↦ hi (by rw [← hij]), mul_zero]
      · rw [dite_eq_right h, mul_zero]
    have hs' : HasSum (fun i ↦ a i (T y (e j)) • e i)
        (∑ i ∈ (hblock j.val.1).toFinset, a i (T y (e j)) • e i) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        rw [hoff i fun h ↦ hi ((Set.Finite.mem_toFinset _).mpr h), zero_smul]
    have heq := hs.unique hs'
    have hval : P (T y (P (e j))) = ∑ i ∈ (hblock j.val.1).toFinset, a i (T y (e j)) • P (e i) := by
      have h1 : P (T y (e j - P (e j))) = 0 := hP𝓓 _ (hT𝓓 y hy _ (hPsub _))
      have h2 : P w = 0 := hP𝓓 w (Submodule.le_topologicalClosure _ hw)
      rw [map_sub, map_sub, sub_eq_zero] at h1
      rw [← h1, ← sub_zero (P (T y (e j))), ← h2, ← map_sub, heq, map_sum]
      simp only [map_smul]
    have hmem : TQ y (eQ j) = ∑ i ∈ (hblock j.val.1).toFinset, a i (T y (e j)) • eQ i := by
      apply Subtype.ext
      change P (T (max y 0) (P (e j))) = _
      rw [max_eq_left hy, hval, Submodule.coe_sum]
      rfl
    rw [hmem]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, (Set.Finite.mem_toFinset _).mp hi, rfl⟩)
  -- The compressed dilations act on the coordinates by the binomial unipotent matrix.
  have hjetQ (y : ℝ) (hy : 0 ≤ y) (j : {j : ℝ × ℕ // j.2 < m j.1}) (q : Q) :
      ℓ j (TQ y q) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i : Fin (j.val.2 + 1), ((j.val.2).choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          ℓ ⟨(j.val.1, i), lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) j.property⟩ q := by
    change a j (P (T (max y 0) q)) = _
    rw [haP, max_eq_left hy, hjetH j y hy _ (hQ𝓗 q), Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left (lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) j.property)]
    rfl
  obtain ⟨-, hsumQ⟩ := hasSum_blocks_of_jordan_dilation m hm hper Aset hA eQ ℓ hbiQ hdense TQ
    hTQ hspan hjetQ
  refine ⟨ha𝓓, fun x hx ↦ ?_, fun x hx h0 ↦ ?_⟩
  · have hq := hsumQ ⟨P x, hPQ x hx⟩
    have hmap := hq.map (𝓓.mkQ.comp Q.subtype)
      ((Submodule.continuous_mkQ 𝓓).comp continuous_subtype_val)
    convert hmap using 1
    · funext t
      rw [Function.comp_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h : n < m t
      · rw [dite_eq_left h, dite_eq_left h]
        change 𝓓.mkQ (a ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩) =
          𝓓.mkQ (a ⟨(t, n), h⟩ (P x) • P (e ⟨(t, n), h⟩))
        rw [haP, map_smul, map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.eq 𝓓).mpr (hPsub _)]
      · rw [dite_eq_right h, dite_eq_right h, map_zero, map_zero]
    · change 𝓓.mkQ x = 𝓓.mkQ (P x)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.eq 𝓓).mpr (hPsub _)]
  · have hq := hsumQ ⟨P x, hPQ x hx⟩
    have h0' : HasSum (fun t : ℝ ↦ ∑ n ∈ Finset.range r,
        if h : n < m t then ℓ ⟨(t, n), h⟩ ⟨P x, hPQ x hx⟩ • eQ ⟨(t, n), h⟩ else 0) 0 := by
      convert (hasSum_zero : HasSum (fun _ : ℝ ↦ (0 : Q)) 0) with t
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      by_cases h : n < m t
      · rw [dite_eq_left h]
        change a ⟨(t, n), h⟩ (P x) • eQ ⟨(t, n), h⟩ = 0
        rw [haP, h0, zero_smul]
      · rw [dite_eq_right h]
    have hPx : P x = 0 := congrArg Subtype.val (hq.unique h0')
    have h := hPsub x
    rwa [hPx, sub_zero] at h

-- The named binders `hα` and `hs` keep the statement parallel to
-- `primaryDivisorialAbsolutePW_stageBasis`, where the convolution uses them.
set_option linter.unusedVariables false in
open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. Clauses 1–3 of
`primaryDivisorialAbsolutePW_stageBasis` for one prime packet, before any principal value: the
undepleted jets are bounded coordinates on the strip that vanish on the closed denominator,
biorthogonal to the lifts, every element of the closed box is modulo the closed denominator
the unconditional sum of its jet blocks, and an element of the closed box whose coordinates
all vanish lies in the closed denominator.
Reconstruction: apply `hasSum_blocks_of_jordan_dilation` on `𝓗 ⊓ 𝓓ᗮ` to the projected lifts,
the cutoff jets of `primaryDivisorial_cutoffOrbitalJet`, and the compressed dilations of
`adelePolar_forwardDilation`; density from `primaryDivisorialAbsolutePW_packetExpansion`. -/
theorem primaryDivisorialAbsolutePW_packetBasis (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    let J := OrbitalJetIndex χ above(p) d
    ∃ X₀ > (0 : ℝ), ∃ v : J → primaryDivisorialAbsolutePWTests (F := F) S X₀,
      (∀ i j : J, jet(χ, i.val.1, i.val.2, (v j).val) = if i = j then 1 else 0) ∧
      ∀ {X α s : ℝ}, X₀ ≤ X → ∀ (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s)),
        (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
        let W := primaryDivisorialAbsolutePWTests (F := F) S X
        let 𝓗 : Submodule ℂ Strip(α, s) := (W.map u).topologicalClosure
        let 𝓓 : Submodule ℂ Strip(α, s) := ((W ⊓ Den(χ, p)).map u).topologicalClosure
        ∃ (a : J → StrongDual ℂ Strip(α, s)) (C : ℝ) (N : ℕ),
          (∀ j, ∀ x ∈ 𝓓, a j x = 0) ∧
          (∀ (j : J) (f : P₀), f ∈ W → a j (u f) = jet(χ, j.val.1, j.val.2, f)) ∧
          (∀ i j : J, a i (u (v j).val) = if i = j then 1 else 0) ∧
          (∀ j, ‖a j‖ ≤ C) ∧ (∀ j : J, ‖u (v j).val‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
          (∀ x ∈ 𝓗, HasSum (fun t : ℝ ↦ 𝓓.mkQ (∑ n ∈ Finset.range (above(p)).card,
            if h : n < spectralBoundaryMultiplicity d
                (orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I)) then
              a ⟨(t, n), h⟩ x • u (v ⟨(t, n), h⟩).val else 0)) (𝓓.mkQ x)) ∧
          (∀ x ∈ 𝓗, (∀ j, a j x = 0) → x ∈ 𝓓) := by
  intro ω J
  -- (`obtain` directly on large applications is slow in `whnf`; going through `have` is not.)
  have hExp := primaryDivisorialAbsolutePW_packetExpansion S hPic χ hω p hpS hχ hcard
  obtain ⟨X₀, hX₀, v, hbiv, hDen0, -, hexp⟩ := hExp
  refine ⟨X₀, hX₀, v, hbiv, fun {X α s} hX hα hs u hu ↦ ?_⟩
  intro W 𝓗 𝓓
  have hXpos : 0 < X := hX₀.trans_le hX
  have hexpu := hexp hX hα hs u hu
  obtain ⟨⟨Cv, Nv, hCv⟩, hexpf⟩ := hexpu
  have hjets := packetBasis_cutoffJets S hPic χ hω above(p) d hXpos hα hs u hu
  obtain ⟨a, CA, hCA, haC, hrep⟩ := hjets
  have hDil := adelePolar_forwardDilation χ
  obtain ⟨Dil, -, hbox, -, hstage, hjetD, hdil⟩ := hDil
  have hTex := hdil hα hs u hu
  obtain ⟨T, hTb, -, hTu, -⟩ := hTex
  have hcos := orbitalJetIndex_ordinate_cosets χ p d
  obtain ⟨Aset, hAset⟩ := hcos
  -- The lifts lie in the box `X`, and the coordinates are biorthogonal to them.
  have hvW (j : J) : (v j).val ∈ W := primaryDivisorialAbsolutePWTests_mono S hX (v j).property
  have hbi (i j : J) : a i (u (v j).val) = if i = j then 1 else 0 :=
    (hrep i _ (hvW j)).trans (hbiv i j)
  -- The coordinates vanish on the denominator in the box.
  have ha0 (j : J) (z : Strip(α, s)) (hz : z ∈ (W ⊓ Den(χ, p)).map u) : a j z = 0 := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    rw [hrep j f (Submodule.mem_inf.mp hf).1]
    exact hDen0 f (Submodule.mem_inf.mp hf).2 j
  -- The smooth expansion in coordinates.
  have hexp' (z : Strip(α, s)) (hz : z ∈ W.map u) : ∃ w ∈ (W ⊓ Den(χ, p)).map u,
      HasSum (fun j : J ↦ a j z • u (v j).val) (z - w) := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    have hf' := hexpf f hf
    obtain ⟨g, hg, hs⟩ := hf'
    refine ⟨u g, Submodule.mem_map_of_mem hg, ?_⟩
    have hfun : (fun j : J ↦ a j (u f) • u (v j).val) =
        fun j ↦ jet(χ, j.val.1, j.val.2, f) • u (v j).val :=
      funext fun j ↦ by rw [hrep j f hf]
    rw [hfun]
    exact hs
  -- The dilations keep the box and the denominator in the box.
  have hTS (y : ℝ) (hy : 0 ≤ y) (z : Strip(α, s)) (hz : z ∈ W.map u) : T y z ∈ W.map u := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    rw [← hTu y f]
    exact Submodule.mem_map_of_mem (hbox y hy S X f hf)
  have hTD (y : ℝ) (hy : 0 ≤ y) (z : Strip(α, s)) (hz : z ∈ (W ⊓ Den(χ, p)).map u) :
      T y z ∈ (W ⊓ Den(χ, p)).map u := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    rw [← hTu y f]
    exact Submodule.mem_map_of_mem (Submodule.mem_inf.mpr
      ⟨hbox y hy S X f (Submodule.mem_inf.mp hf).1, Submodule.mem_comap.mpr
        (hstage y _ f (Submodule.mem_comap.mp (Submodule.mem_inf.mp hf).2))⟩)
  -- The dilations act on the coordinates of the box by the binomial unipotent matrix.
  have hjet (j : J) (y : ℝ) (hy : 0 ≤ y) (z : Strip(α, s)) (hz : z ∈ W.map u) :
      a j (T y z) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range (j.val.2 + 1), (j.val.2.choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          (if h : i < spectralBoundaryMultiplicity d
              (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I)) then
            a ⟨(j.val.1, i), h⟩ z else 0) := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    rw [← hTu y f, hrep j _ (hbox y hy S X f hf), hjetD y f j.val.1 j.val.2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < spectralBoundaryMultiplicity d
        (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I)) :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt j.property
    rw [dite_eq_left hi', hrep ⟨(j.val.1, i), hi'⟩ f hf]
  have hsbm (N : ℕ) : spectralBoundaryMultiplicity d N ≤ N :=
    le_of_not_gt fun h ↦ lt_irrefl N ((lt_spectralBoundaryMultiplicity _ _ _).mp h).1
  have hres := packetBasis_of_dilations
    (fun t ↦ spectralBoundaryMultiplicity d
      (orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I)))
    (above(p)).card (fun t ↦ (hsbm _).trans (by
      rw [orbitalEulerMultiplicity_eq_card]
      exact Finset.card_filter_le _ _))
    (per := Real.log (Ideal.absNorm p.asIdeal : ℝ))
    (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm p)) Aset
    (fun t ht ↦ hAset ⟨(t, 0), ht⟩) (W.map u) ((W ⊓ Den(χ, p)).map u)
    (Submodule.map_mono inf_le_left) a (fun j ↦ u (v j).val)
    (fun j ↦ Submodule.mem_map_of_mem (hvW j)) (fun j ↦ (hbi j j).trans (ite_eq_left rfl))
    (fun i j hij ↦ (hbi i j).trans (ite_eq_right hij)) ha0 hexp' T hTb hTS hTD hjet
  obtain ⟨ha𝓓, hsum, htot⟩ := hres
  refine ⟨a, max CA (max Cv 0), Nv, ha𝓓, hrep, hbi, fun j ↦ (haC j).trans (le_max_left _ _),
    fun j ↦ ?_, hsum, htot⟩
  exact (hCv j).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
    (by positivity))

end StageBasisPacket

end RiemannMasullo
