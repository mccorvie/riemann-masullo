module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalJets_PositiveBox
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Convolution
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Synthesis
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Trace

/-! # The completed orbital basis at every positive Fourier width

The true jet functionals extend to each positive box. Translation mixes derivatives
only at the same ordinate. Therefore it carries each spectral block projection to
the corresponding block projection on the quotient.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

local notation "J(" m ")" => {j : ℝ × ℕ // j.2 < (m : ℝ → ℕ) j.1}

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Classical in
private def coordinateBlock (m : ℝ → ℕ) (r : ℕ) (a : J(m) → StrongDual ℂ E) (v : J(m) → E)
    (t : ℝ) : E →L[ℂ] E :=
  ∑ n ∈ Finset.range r, if h : n < m t then (a ⟨(t, n), h⟩).smulRight (v ⟨(t, n), h⟩) else 0

open Classical in
private theorem coordinateBlock_apply (m : ℝ → ℕ) (r : ℕ) (a : J(m) → StrongDual ℂ E) (v : J(m) → E)
    (t : ℝ) (x : E) :
    coordinateBlock m r a v t x = ∑ n ∈ Finset.range r, if h : n < m t then
      a ⟨(t, n), h⟩ x • v ⟨(t, n), h⟩ else 0 := by
  simp only [coordinateBlock, sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split <;> rfl

open Classical in
private theorem hasSum_coordinateBlock_iff (m : ℝ → ℕ) (r : ℕ) (a : J(m) → StrongDual ℂ E) (v : J(m) → E)
    (D : Submodule ℂ E) (x : E) :
    HasSum (fun t : ℝ ↦ D.mkQ (coordinateBlock m r a v t x)) (D.mkQ x) ↔
      HasSum (fun t : ℝ ↦ D.mkQ (∑ n ∈ Finset.range r, if h : n < m t then
        a ⟨(t, n), h⟩ x • v ⟨(t, n), h⟩ else 0)) (D.mkQ x) := by
  simp only [coordinateBlock_apply]

open Classical in
private theorem coord_on_block (m : ℝ → ℕ) (r : ℕ) (hm : ∀ t, m t ≤ r)
    (a : J(m) → StrongDual ℂ E) (v : J(m) → E) (hbi : ∀ i j, a i (v j) = if i = j then 1 else 0)
    (i : J(m)) (t : ℝ) (x : E) :
    a i (coordinateBlock m r a v t x) = if i.val.1 = t then a i x else 0 := by
  rw [coordinateBlock_apply, map_sum]
  by_cases ht : i.val.1 = t
  · subst t
    rw [Finset.sum_eq_single i.val.2]
    · simp [i.property, hbi]
    · intro n _ hn
      split
      · rename_i h
        have hne : i ≠ (⟨(i.val.1, n), h⟩ : J(m)) := by
          intro he
          exact hn (congrArg (fun z : J(m) ↦ z.val.2) he).symm
        simp [hbi, hne]
      · simp
    · exact fun hn ↦ (hn (Finset.mem_range.mpr (i.property.trans_le (hm _)))).elim
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro n _
    split
    · rename_i h
      have hn : i ≠ (⟨(t, n), h⟩ : J(m)) := by
        intro he
        exact ht (congrArg (fun z : J(m) ↦ z.val.1) he)
      simp [hbi, hn]
    · simp

private theorem coordinateBlock_mem (m : ℝ → ℕ) (r : ℕ) (a : J(m) → StrongDual ℂ E) (v : J(m) → E)
    (W : Submodule ℂ E) (hv : ∀ i, v i ∈ W) (t : ℝ) (x : E) : coordinateBlock m r a v t x ∈ W := by
  rw [coordinateBlock_apply]
  refine W.sum_mem fun n _ ↦ ?_
  split
  · exact W.smul_mem _ (hv _)
  · exact W.zero_mem

open Classical in
private theorem hasSum_simple_of_coordinateBlock (m : ℝ → ℕ) (r : ℕ) (hm : ∀ t, m t ≤ r)
    (h1 : ∀ t, m t ≤ 1) (a : J(m) → StrongDual ℂ E) (v : J(m) → E) (D : Submodule ℂ E) (x : E)
    (h : HasSum (fun t : ℝ ↦ D.mkQ (coordinateBlock m r a v t x)) (D.mkQ x)) :
    HasSum (fun j : J(m) ↦ D.mkQ (a j x • v j)) (D.mkQ x) := by
  refine hasSum_jetIndex_of_hasSum_blocks m r hm h1 _ _ ?_
  refine h.congr_fun fun t ↦ ?_
  rw [coordinateBlock_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split <;> simp

end Blocks

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "PW(" S ", " X ")" => primaryDivisorialAbsolutePWTests (F := F) S X
local notation "pv(" T ")" => adelePolarPrincipalValue (F := F) T
local notation "den(" ω ", " T ", " U ")" =>
  (divisorialThetaStage ω U).comap (divisorialThetaRepresentative ω T)
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ x, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val x *
    spectralZeroJet χ 0 t k x ∂μ𝔽
local notation "ord(" χ ", " P ", " d ")" =>
  (fun t : ℝ ↦ spectralBoundaryMultiplicity d (orbitalEulerMultiplicity χ P ((t : ℂ) * Complex.I)))

private theorem translate_jet_fun_block (χ : PontryaginDual C𝔽) (P : Finset V) (d : ℝ)
    (g : I𝔽) (f h : P₀) (t : ℝ)
    (hh : ∀ j : OrbitalJetIndex χ P d, jet(χ, j.val.1, j.val.2, h) =
      if j.val.1 = t then jet(χ, j.val.1, j.val.2, f) else 0) (i : OrbitalJetIndex χ P d) :
    jet(χ, i.val.1, i.val.2, adelePolarUnitTranslate g h) =
      if i.val.1 = t then jet(χ, i.val.1, i.val.2, adelePolarUnitTranslate g f) else 0 := by
  rw [orbitalJet_adelePolarUnitTranslate, orbitalJet_adelePolarUnitTranslate]
  by_cases ht : i.val.1 = t
  · rw [ite_eq_left ht]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    let j : OrbitalJetIndex χ P d := ⟨(i.val.1, l), lt_of_le_of_lt (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hl)) i.property⟩
    exact congrArg (_ * ·) ((hh j).trans (ite_eq_left ht))
  · rw [ite_eq_right ht]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    let j : OrbitalJetIndex χ P d := ⟨(i.val.1, l), lt_of_le_of_lt (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hl)) i.property⟩
    have hz : jet(χ, i.val.1, l, h) = 0 := (hh j).trans (ite_eq_right ht)
    rw [hz, mul_zero]

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Classical in
private theorem translate_coordinateBlock (χ : PontryaginDual C𝔽) (P : Finset V) (d : ℝ)
    (r : ℕ) (hm : ∀ t, ord(χ, P, d) t ≤ r) (g : I𝔽) (u : P₀ →ₗ[ℂ] E)
    (W W' : Submodule ℂ P₀) (hW : ∀ f ∈ W, adelePolarUnitTranslate g f ∈ W')
    (e : E ≃L[ℂ] E) (he : ∀ f, e (u f) = u (adelePolarUnitTranslate g f))
    (a b : OrbitalJetIndex χ P d → StrongDual ℂ E) (v : OrbitalJetIndex χ P d → W)
    (ha : ∀ i (f : P₀), f ∈ W → a i (u f) = jet(χ, i.val.1, i.val.2, f))
    (hb : ∀ i (f : P₀), f ∈ W' → b i (u f) = jet(χ, i.val.1, i.val.2, f))
    (hbi : ∀ i j, a i (u (v j).val) = if i = j then 1 else 0)
    (t : ℝ) (i : OrbitalJetIndex χ P d) (x : E) (hx : x ∈ (W.map u).topologicalClosure) :
    b i (e (coordinateBlock ord(χ, P, d) r a (fun j ↦ u (v j).val) t x)) =
      if i.val.1 = t then b i (e x) else 0 := by
  let m := ord(χ, P, d)
  let A := coordinateBlock m r a (fun j ↦ u (v j).val) t
  have hc : IsClosed {z : E | b i (e (A z)) = if i.val.1 = t then b i (e z) else 0} := by
    refine isClosed_eq ((b i).continuous.comp (e.continuous.comp A.continuous)) ?_
    split
    · exact (b i).continuous.comp e.continuous
    · exact continuous_const
  apply closure_minimal (s := (W.map u : Set E)) ?_ hc hx
  rintro _ ⟨f, hf, rfl⟩
  have hmem : A (u f) ∈ W.map u := coordinateBlock_mem m r a _ (W.map u)
    (fun j ↦ ⟨(v j).val, (v j).property, rfl⟩) t (u f)
  obtain ⟨h, hh, hhf⟩ := hmem
  have hjet (j : OrbitalJetIndex χ P d) :
      jet(χ, j.val.1, j.val.2, h) = if j.val.1 = t then jet(χ, j.val.1, j.val.2, f) else 0 := by
    rw [← ha j h hh, ← ha j f hf, hhf]
    exact coord_on_block m r hm a _ hbi j t (u f)
  change b i (e (A (u f))) = _
  rw [← hhf, he, hb i _ (hW _ hh), he, hb i _ (hW _ hf)]
  exact translate_jet_fun_block χ P d g f h t hjet i

open Classical in
private theorem transfer_block_expansion (m : ℝ → ℕ) (r : ℕ) (hm : ∀ t, m t ≤ r)
    (a b : J(m) → StrongDual ℂ E) (v w : J(m) → E) (H D H' D' : Submodule ℂ E)
    [IsClosed (D : Set E)] (e : E ≃L[ℂ] E) (q : (E ⧸ D) ≃L[ℂ] (E ⧸ D'))
    (heH : ∀ x, x ∈ H ↔ e x ∈ H') (heD : ∀ x, x ∈ D ↔ e x ∈ D')
    (hq : ∀ x, q (D.mkQ x) = D'.mkQ (e x)) (hv : ∀ j, v j ∈ H) (hw : ∀ j, w j ∈ H')
    (hbi : ∀ i j, b i (w j) = if i = j then 1 else 0)
    (hfwd : ∀ t (i : J(m)) (x : E), x ∈ H → b i (e (coordinateBlock m r a v t x)) =
      if i.val.1 = t then b i (e x) else 0)
    (hrev : ∀ t (i : J(m)) (x : E), x ∈ H' → a i (e.symm (coordinateBlock m r b w t x)) =
      if i.val.1 = t then a i (e.symm x) else 0)
    (hs : ∀ x ∈ H, HasSum (fun t : ℝ ↦ D.mkQ (coordinateBlock m r a v t x)) (D.mkQ x)) :
    (∀ x ∈ H', (∀ i, b i x = 0) → x ∈ D') ∧
      ∀ x ∈ H', HasSum (fun t : ℝ ↦ D'.mkQ (coordinateBlock m r b w t x)) (D'.mkQ x) := by
  have zero_block (c : J(m) → StrongDual ℂ E) (z : J(m) → E) (x : E)
      (hz : ∀ i, c i x = 0) (t : ℝ) : coordinateBlock m r c z t x = 0 := by
    rw [coordinateBlock_apply]
    apply Finset.sum_eq_zero
    intro n _
    split
    · rw [hz, zero_smul]
    · rfl
  have htotal (x : E) (hx : x ∈ H') (hz : ∀ i, b i x = 0) : x ∈ D' := by
    have hy : e.symm x ∈ H := (heH _).mpr (by simpa only [e.apply_symm_apply] using hx)
    have hzero (i : J(m)) : a i (e.symm x) = 0 := by
      have hh := hrev i.val.1 i x hx
      simpa only [zero_block b w x hz, map_zero, eq_self, ite_true] using hh.symm
    have hzsum := hs (e.symm x) hy
    have hsum : HasSum (fun _ : ℝ ↦ (0 : E ⧸ D)) (D.mkQ (e.symm x)) := by
      simpa only [zero_block a v (e.symm x) hzero, map_zero] using hzsum
    have hd : e.symm x ∈ D := (Submodule.Quotient.mk_eq_zero D).mp (hsum.unique hasSum_zero)
    simpa only [e.apply_symm_apply] using (heD _).mp hd
  refine ⟨htotal, fun x hx ↦ ?_⟩
  let y := e.symm x
  have hy : y ∈ H := (heH y).mpr (by simpa only [y, e.apply_symm_apply] using hx)
  have hexy : e y = x := e.apply_symm_apply x
  have hsum := q.toContinuousLinearMap.hasSum (hs y hy)
  change HasSum (fun t : ℝ ↦ q (D.mkQ (coordinateBlock m r a v t y))) (q (D.mkQ y)) at hsum
  rw [hq, hexy] at hsum
  refine hsum.congr_fun fun t ↦ ?_
  rw [hq]
  apply (Submodule.Quotient.eq D').mpr
  apply htotal _ (H'.sub_mem (coordinateBlock_mem m r b w H' hw t x)
    ((heH _).mp (coordinateBlock_mem m r a v H hv t y)))
  intro i
  rw [map_sub, hfwd t i y hy, hexy, coord_on_block m r hm b w hbi i t x, sub_self]

end Transport

private theorem reverse_translate_mem (S : Finset V) {X Y : ℝ} (a : (SAdeleRing F S)ˣ)
    (ha : ∀ z : SAdeleRing F S, a.val * z ∈ sLocalPWBox S Y ↔ z ∈ sLocalPWBox S X)
    (f : P₀) (hf : f ∈ PW(S, X)) : adelePolarUnitTranslate (sIdeleInsertion F S a)⁻¹ f ∈ PW(S, Y) := by
  rw [← map_inv]
  apply adelePolarUnitTranslate_mem_absolutePWTests S a⁻¹ _ hf
  intro z
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using (ha ((a⁻¹).val * z)).symm

local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "conv(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs φ
local notation "nrm(" g ")" => ((ideleClassNorm F g).val : ℝ)
local notation "packetDen(" χ ", " p ")" =>
  (divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap
    ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ

set_option maxHeartbeats 1500000 in
open Classical in
private theorem nuclear_of_stage_coordinates (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ) {d X α s : ℝ}
    (hcard : 2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ) ≤ d) (hX : 0 < X)
    (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽] modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    let p := primaryDivisorialPrime (F := F) S k
    let J := OrbitalJetIndex χ above(p) d
    let T := primaryDivisorialPlaces F S k
    let U := primaryDivisorialPlaces F S (k + 1)
    let W := PW(S, X)
    let uk := u.comp (pv(T))
    let H := (W.map uk).topologicalClosure
    let D := ((W ⊓ den(χ.comp res, T, U)).map uk).topologicalClosure
    ∀ (w : J → W) (a : J → StrongDual ℂ Strip(α, s)) (C : ℝ) (N : ℕ),
      (∀ j, ∀ x ∈ D, a j x = 0) →
      (∀ j (f : P₀), f ∈ W → a j (uk f) = jet(χ, j.val.1, j.val.2, f)) →
      (∀ i j, a i (uk (w j).val) = if i = j then 1 else 0) →
      (∀ j, ‖a j‖ ≤ C) → (∀ j, ‖uk (w j).val‖ ≤ C * (1 + |j.val.1|) ^ N) →
      (∀ x ∈ H, (∀ j, a j x = 0) → x ∈ D) →
      ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ nrm(g)} →
        ∃ (B : J → StrongDual ℂ Strip(α, s)) (R : nuclearEndomorphisms Strip(α, s)),
          (∀ j, ∀ x ∈ H, B j x = a j (conv(hα, hs, φ) x)) ∧
          Tendsto (fun I : Finset J ↦ traceNorm (R - ∑ j ∈ I,
            (⟨(B j).smulRight (uk (w j).val), smulRight_mem_nuclearEndomorphisms _ _⟩ :
              nuclearEndomorphisms Strip(α, s)))) atTop (𝓝 0) ∧
          (∀ x, R.val x ∈ H) ∧ (∀ x ∈ D, R.val x = 0) ∧
          (∀ x ∈ H, R.val x - conv(hα, hs, φ) x ∈ D) ∧
          HasSum (fun j : J ↦ nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2)) (hilbertTrace R) := by
  intro p J T U W uk H D w a C N haD hajet habi haC hwC htot φ hφ
  let H₀ := (W.map u).topologicalClosure
  let D₀ := ((W ⊓ packetDen(χ, p)).map u).topologicalClosure
  have ht := primaryDivisorialAbsolutePW_stageTransport S hPic χ hω k hX hα hs u hu
  obtain ⟨-, Φ, Ψ, hΦw, hΨw, hΨΦ, hΦΨ, hΦH, hΨH, hΦD, hΨD, hconv⟩ := ht
  have forward (f : P₀) (hf : f ∈ W) : Φ (u f) = uk f := by
    dsimp only [uk, T, LinearMap.comp_apply]
    convert hΦw f hf using 1
  have backward (f : P₀) (hf : f ∈ W) : Ψ (uk f) = u f := by
    dsimp only [uk, T, LinearMap.comp_apply]
    convert hΨw f hf using 1
  let c (j : J) := (a j).comp Φ
  let C₀ := max (C * ‖Φ‖) (‖Ψ‖ * C)
  have hDmap : ∀ x ∈ D₀, Φ x ∈ D := by
    dsimp only [D₀, D, W, p, T, U, uk]
    convert hΦD using 1
  have hcD (j : J) (x : Strip(α, s)) (hx : x ∈ D₀) : c j x = 0 := haD j _ (hDmap x hx)
  have hcjet (j : J) (f : P₀) (hf : f ∈ W) : c j (u f) = jet(χ, j.val.1, j.val.2, f) := by
    change a j (Φ (u f)) = _
    rw [forward f hf]
    exact hajet j f hf
  have hcbi (i j : J) : c i (u (w j).val) = if i = j then 1 else 0 := by
    change a i (Φ (u (w j).val)) = _
    rw [forward _ (w j).property]
    exact habi i j
  have hcC (j : J) : ‖c j‖ ≤ C₀ :=
    ((a j).opNorm_comp_le Φ).trans ((mul_le_mul_of_nonneg_right (haC j) (norm_nonneg Φ)).trans (le_max_left _ _))
  have hvC (j : J) : ‖u (w j).val‖ ≤ C₀ * (1 + |j.val.1|) ^ N := by
    rw [← backward _ (w j).property]
    calc
      _ ≤ ‖Ψ‖ * ‖uk (w j).val‖ := Ψ.le_opNorm _
      _ ≤ ‖Ψ‖ * (C * (1 + |j.val.1|) ^ N) := mul_le_mul_of_nonneg_left (hwC j) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hctot (x : Strip(α, s)) (hx : x ∈ H₀) (hz : ∀ j, c j x = 0) : x ∈ D₀ := by
    dsimp only [H₀, W] at hx
    have hΦx : Φ x ∈ H := by
      dsimp only [H, W, uk, T]
      exact hΦH x
    have hDx := htot (Φ x) hΦx hz
    dsimp only [D, W, uk, T, U] at hDx
    have hd := hΨD (Φ x) hDx
    rw [hΨΦ x hx] at hd
    dsimp only [D₀, W, p]
    convert hd using 1
  have hp := primaryDivisorialAbsolutePW_packetConvolution S hPic χ hω p
    (primaryDivisorialPrime_under_ne (F := F) S k) (primaryDivisorialPrime_unramified S χ hω k)
    hcard hX hα hs u hu (fun j ↦ (w j).val) (fun j ↦ (w j).property) c C₀ N hcD hcjet hcbi hcC hvC hctot
  have hpφ := hp φ hφ
  obtain ⟨B, R, hB, hR, -, hRD, -, hRA, htr⟩ := hpφ
  let M (j : J) := nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2)
  have hcφ := hconv φ hφ
  have invStage : ∀ x ∈ H, Φ (Ψ x) = x := by
    dsimp only [H, W, uk, T]
    convert hΦΨ using 1
  have intoStage : ∀ x, Φ x ∈ H := by
    dsimp only [H, W, uk, T]
    convert hΦH using 1
  have intoPacket : ∀ x, Ψ x ∈ H₀ := by
    dsimp only [H₀, W]
    convert hΨH using 1
  have backDen : ∀ x ∈ D, Ψ x ∈ D₀ := by
    dsimp only [D, D₀, W, uk, T, U, p]
    convert hΨD using 1
  have actionStage : ∀ x ∈ H, conv(hα, hs, φ) x ∈ H := by
    dsimp only [H, W, uk, T]
    convert hcφ.1 using 1
  have commute : ∀ x ∈ H, Ψ (conv(hα, hs, φ) x) = conv(hα, hs, φ) (Ψ x) := by
    dsimp only [H, W, uk, T]
    convert hcφ.2 using 1
  have hk := stageNuclearExpansion_of_packetTransport (fun j : J ↦ u (w j).val) (fun j : J ↦ uk (w j).val)
    H₀ D₀ H D Φ Ψ (fun j ↦ forward _ (w j).property) (fun j ↦ backward _ (w j).property) invStage intoStage intoPacket hDmap backDen
    (conv(hα, hs, φ)) actionStage commute c M B R hB hR hRD hRA htr
  obtain ⟨B', R', hB', hrest⟩ := hk
  refine ⟨B', R', fun j x hx ↦ ?_, hrest⟩
  rw [hB' j x hx]
  change a j (Φ (Ψ (conv(hα, hs, φ) x))) = _
  rw [invStage _ (actionStage _ hx)]

set_option maxHeartbeats 1500000 in
open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494, and (11.3.2.4)–(11.3.2.5), p. 496. Every positive
Fourier box admits a common smooth
cardinal family and continuous coordinates on every half-twisted strip. The coordinates
give the original undepleted orbital jets, are uniformly bounded, and separate the completed
stage quotient. The cardinal lifts have polynomial strip cost and give an unconditional
expansion by multiplicity blocks, or by individual jets when all modes are simple. Convolution on
the quotient is represented by the trace-norm limit of rank-one kernels using these same lifts,
with trace equal to the sum of the packet Mellin values.
Reconstruction: a translation changes coordinates only within one ordinate. It therefore
intertwines the block projections on the quotient. Transport the wide-box expansion through
the continuous quotient isomorphism. The stage-to-packet maps transport the nuclear expansion. -/
theorem primaryDivisorialAbsolutePW_stageBasis_of_pos (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ) {d X : ℝ}
    (hcard : 2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ) ≤ d) (hX : 0 < X) :
    let p := primaryDivisorialPrime (F := F) S k
    let J := OrbitalJetIndex χ above(p) d
    let T := primaryDivisorialPlaces F S k
    let U := primaryDivisorialPlaces F S (k + 1)
    ∃ w : J → PW(S, X),
      (∀ i j : J, jet(χ, i.val.1, i.val.2, (w j).val) = if i = j then 1 else 0) ∧
        ∀ {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s)),
          (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
            modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val)) →
          let uk := u.comp (pv(T))
          let H := (PW(S, X).map uk).topologicalClosure
          let D := ((PW(S, X) ⊓ den(χ.comp res, T, U)).map uk).topologicalClosure
          ∃ (a : J → StrongDual ℂ Strip(α, s)) (C : ℝ) (N : ℕ),
            (∀ j, ∀ x ∈ D, a j x = 0) ∧
            (∀ j (f : P₀), f ∈ PW(S, X) → a j (uk f) = jet(χ, j.val.1, j.val.2, f)) ∧
            (∀ i j, a i (uk (w j).val) = if i = j then 1 else 0) ∧
            (∀ j, ‖a j‖ ≤ C) ∧ (∀ j, ‖uk (w j).val‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
            (∀ x ∈ H, (∀ j, a j x = 0) → x ∈ D) ∧
            (∀ x ∈ H, HasSum (fun t : ℝ ↦ D.mkQ (∑ n ∈ Finset.range (above(p)).card,
              if h : n < ord(χ, above(p), d) t then
                a ⟨(t, n), h⟩ x • uk (w ⟨(t, n), h⟩).val else 0)) (D.mkQ x)) ∧
            ((∀ t : ℝ, orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I) ≤ 1) →
              ∀ x ∈ H, HasSum (fun j : J ↦ D.mkQ (a j x • uk (w j).val)) (D.mkQ x)) ∧
            ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ nrm(g)} →
              ∃ (B : J → StrongDual ℂ Strip(α, s)) (R : nuclearEndomorphisms Strip(α, s)),
                (∀ j, ∀ x ∈ H, B j x = a j (conv(hα, hs, φ) x)) ∧
                Tendsto (fun I : Finset J ↦ traceNorm (R - ∑ j ∈ I,
                  (⟨(B j).smulRight (uk (w j).val), smulRight_mem_nuclearEndomorphisms _ _⟩ :
                    nuclearEndomorphisms Strip(α, s)))) atTop (𝓝 0) ∧
                (∀ x, R.val x ∈ H) ∧ (∀ x ∈ D, R.val x = 0) ∧
                (∀ x ∈ H, R.val x - conv(hα, hs, φ) x ∈ D) ∧
                HasSum (fun j : J ↦ nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2)) (hilbertTrace R) := by
  intro p J T U
  have hcardinal := primaryDivisorialAbsolutePW_stageCardinalLifts_of_pos S hPic χ hω k hcard hX
  obtain ⟨w, hwbi, hwcost⟩ := hcardinal
  have hlarge := primaryDivisorialAbsolutePW_stageBasis S hPic χ hω k hcard
  obtain ⟨Z, hZ, v, -, hlarge⟩ := hlarge
  let Y := max Z X
  have hY : 0 < Y := hZ.trans_le (le_max_left _ _)
  have hXY : PW(S, X) ≤ PW(S, Y) := primaryDivisorialAbsolutePWTests_mono S (le_max_right _ _)
  let vY (j : J) : PW(S, Y) := ⟨(v j).val, primaryDivisorialAbsolutePWTests_mono S (le_max_left _ _) (v j).property⟩
  let m := ord(χ, above(p), d)
  let r := (above(p)).card
  have hm (t : ℝ) : m t ≤ r := by
    by_cases h : m t = 0
    · simp [h]
    · let j : J := ⟨(t, m t - 1), Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one⟩
      have hj := (orbitalJetIndex_lt_card_and_exists_root χ above(p) j).1
      change m t - 1 < r at hj
      omega
  obtain ⟨a, ha⟩ := exists_sLocalPWBox_dilation (F := F) (S := S) hX hY
  let g := sIdeleInsertion F S a
  refine ⟨w, hwbi, fun {α s} hα hs u hu ↦ ?_⟩
  intro uk H D
  let HY := (PW(S, Y).map uk).topologicalClosure
  let DY := ((PW(S, Y) ⊓ den(χ.comp res, T, U)).map uk).topologicalClosure
  let : IsClosed (DY : Set Strip(α, s)) := Submodule.isClosed_topologicalClosure _
  let δ := den(χ.comp res, T, U)
  have hDle : D ≤ DY := Submodule.topologicalClosure_mono (Submodule.map_mono (inf_le_inf_right δ hXY))
  have hsY := hlarge (X := Y) (le_max_left _ _) hα hs u hu
  obtain ⟨A, CA, _, hAd, hAj, hAb, hAn, _, hsumY, -, -⟩ := hsY
  have hjY (j : J) (f : P₀) (hf : f ∈ PW(S, Y)) : A j (uk f) = jet(χ, j.val.1, j.val.2, f) := by
    dsimp only [uk, T, LinearMap.comp_apply]
    exact hAj j f hf
  have hjX (j : J) (f : P₀) (hf : f ∈ PW(S, X)) : A j (uk f) = jet(χ, j.val.1, j.val.2, f) :=
    hjY j f (hXY hf)
  have hvb (i j : J) : A i (uk (vY j).val) = if i = j then 1 else 0 := by
    dsimp only [vY, uk, T, LinearMap.comp_apply]
    exact hAb i j
  have hwb (i j : J) : A i (uk (w j).val) = if i = j then 1 else 0 :=
    (hjX i _ (w j).property).trans (hwbi i j)
  have htransport := primaryDivisorialAbsolutePW_stageTranslate_of_idele S T U χ a ha hα hs u hu
  obtain ⟨e, he, heH, heD, q, hq⟩ := htransport
  have he' (f : P₀) : e.symm (uk f) = uk (adelePolarUnitTranslate g⁻¹ f) := by
    apply e.injective
    rw [e.apply_symm_apply, he, adelePolarUnitTranslate_inv_cancel]
  have hforw := translate_coordinateBlock χ above(p) d r hm g uk PW(S, Y) PW(S, X)
    (fun _ hf ↦ adelePolarUnitTranslate_mem_absolutePWTests S a ha hf)
    e he A A vY hjY hjX hvb
  have hback := translate_coordinateBlock χ above(p) d r hm g⁻¹ uk PW(S, X) PW(S, Y)
    (reverse_translate_mem S a ha) e.symm he' A A w hjX hjY hwb
  let v₀ (j : J) := uk (vY j).val
  let w₀ (j : J) := uk (w j).val
  have hvH (j : J) : v₀ j ∈ HY := Submodule.le_topologicalClosure _ ⟨(vY j).val, (vY j).property, rfl⟩
  have hwH (j : J) : w₀ j ∈ H := Submodule.le_topologicalClosure _ ⟨(w j).val, (w j).property, rfl⟩
  have hsrc (x : Strip(α, s)) (hx : x ∈ HY) :
      HasSum (fun t : ℝ ↦ DY.mkQ (coordinateBlock m r A v₀ t x)) (DY.mkQ x) := by
    apply (hasSum_coordinateBlock_iff m r A v₀ DY x).mpr
    dsimp only [HY, uk, T] at hx
    dsimp only [v₀, vY, DY, uk, T, U, m, r, p]
    have hh := hsumY x hx
    convert hh using 1
  have eH' : ∀ x, x ∈ HY ↔ e x ∈ H := by
    dsimp only [HY, H, uk, T]
    convert heH using 1
  have eD' : ∀ x, x ∈ DY ↔ e x ∈ D := by
    dsimp only [DY, D, uk, T, U]
    convert heD using 1
  have hq' (x : Strip(α, s)) : q (DY.mkQ x) = D.mkQ (e x) := by
    dsimp only [DY, D, uk, T, U]
    convert hq x using 1
  have htransfer := transfer_block_expansion m r hm A A v₀ w₀ HY DY H D e q eH' eD' hq'
    hvH hwH hwb hforw hback hsrc
  obtain ⟨htot, hblocks⟩ := htransfer
  obtain ⟨CW, N, hwN⟩ := hwcost hα hs u hu
  have hAzero (j : J) (x : Strip(α, s)) (hx : x ∈ D) : A j x = 0 := by
    have hh := hDle hx
    dsimp only [DY, uk, T, U] at hh
    exact hAd j x hh
  have hwN' (j : J) : ‖uk (w j).val‖ ≤ CW * (1 + |j.val.1|) ^ N := by
    dsimp only [uk, T, LinearMap.comp_apply]
    convert hwN j using 1
  have hAn' (j : J) : ‖A j‖ ≤ max CA CW := (hAn j).trans (le_max_left _ _)
  have hcost' (j : J) : ‖uk (w j).val‖ ≤ max CA CW * (1 + |j.val.1|) ^ N :=
    (hwN' j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨A, max CA CW, N, hAzero, hjX, hwb, hAn', hcost', htot, ?_, ?_, ?_⟩
  · intro x hx
    exact (hasSum_coordinateBlock_iff m r A w₀ D x).mp (hblocks x hx)
  · intro h1 x hx
    exact hasSum_simple_of_coordinateBlock m r hm (fun t ↦ (min_le_left _ _).trans (h1 t))
      A w₀ D x (hblocks x hx)
  · have hn := nuclear_of_stage_coordinates S hPic χ hω k hcard hX hα hs u hu
    dsimp only [H, D, uk, T, U, p] at hAzero hjX hwb hcost' htot
    have hkernel := hn w A (max CA CW) N hAzero hjX hwb hAn' hcost' htot
    convert hkernel using 1

end RiemannMasullo
