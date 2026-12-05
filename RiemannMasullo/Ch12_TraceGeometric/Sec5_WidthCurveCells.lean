module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_ProjectionComparison
public import RiemannMasullo.Ch10_TraceSpectral.Sec3
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite narrow observations of the wider spectral remainder

A curve cell tests a vector by a weighted average. Pull its narrow quotient
representative back by the adjoint of the width map. Removing the span of
finitely many such rows leaves a vector on which all those observations vanish.
-/

public noncomputable section
open Filter MeasureTheory NumberField
open scoped Topology NNReal ENNReal NumberField.AdeleRing
namespace RiemannMasullo.Chapter12

section Rows
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Keep the whole vector after removing the observed narrow rows. -/
def widthCellResidual (J : H →L[ℂ] K) (D : Submodule ℂ K) : H →L[ℂ] H :=
  (D.map J.adjoint.toLinearMap)ᗮ.starProjection

/-- Testing the width projector on any densely spanning source family detects
exactly whether the width observation is injective. -/
theorem widthCell_dense_test_iff_injective (J : H →L[ℂ] K) {I : Type*} (x : I → H)
    (hd : Dense (Submodule.span ℂ (Set.range x) : Set H)) :
    (∀ i, J.ker.starProjection (x i) = 0) ↔ Function.Injective J := by
  constructor
  · intro h
    have hz : J.ker.starProjection = 0 := ContinuousLinearMap.ext_on hd (by
      rintro _ ⟨i, rfl⟩; exact h i)
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    exact (Submodule.starProjection_eq_self_iff.mpr hv).symm.trans (DFunLike.congr_fun hz v)
  · intro hinj i
    exact hinj ((J.ker.starProjection_apply_mem (x i) : J _ = 0).trans J.map_zero.symm)

/-- Cutting by a packet of narrow observation rows removes exactly those
observations from the forwarded vector. The source vector is arbitrary. -/
theorem widthCell_residual_observe (J : H →L[ℂ] K) (D : Submodule ℂ K) (x : H)
    {h : K} (hh : h ∈ D) :
    inner ℂ h (J ((D.map J.adjoint.toLinearMap)ᗮ.starProjection x)) = 0 := by
  rw [← J.adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ _).mp
    ((D.map J.adjoint.toLinearMap)ᗮ.starProjection_apply_mem x) _ ⟨h, hh, rfl⟩

/-- Pull back a requested observation through the narrow action. Including
that one row in the packet kills the requested observation after transport. -/
theorem widthCell_forward_observe (J : H →L[ℂ] K) (A : H →L[ℂ] H) (B : K →L[ℂ] K)
    (hab : J.comp A = B.comp J) (D : Submodule ℂ K) (x : H) {h : K}
    (hh : B.adjoint h ∈ D) :
    inner ℂ h (J (A ((D.map J.adjoint.toLinearMap)ᗮ.starProjection x))) = 0 := by
  have he := DFunLike.congr_fun hab ((D.map J.adjoint.toLinearMap)ᗮ.starProjection x)
  rw [show J (A _) = B (J _) from he, ← B.adjoint_inner_left]
  exact widthCell_residual_observe J D x hh

/-- The residual vectors themselves converge to the width-kernel projection
when the narrow packets exhaust a dense space. -/
theorem widthCell_residual_tendsto (J : H →L[ℂ] K) (D : ℕ → Submodule ℂ K)
    [∀ n, FiniteDimensional ℂ (D n)] (hD : Monotone D)
    (hdense : (⨆ n, D n).topologicalClosure = ⊤) (x : H) :
    Tendsto (fun n ↦ ((D n).map J.adjoint.toLinearMap)ᗮ.starProjection x)
      atTop (𝓝 (J.ker.starProjection x)) := by
  let U (n : ℕ) := (D n).map J.adjoint.toLinearMap
  have hU : Monotone U := fun _ _ h ↦ Submodule.map_mono (hD h)
  have hsup : (⨆ n, U n) = (⨆ n, D n).map J.adjoint.toLinearMap :=
    (Submodule.map_iSup _ _).symm
  have hr : (⨆ n, U n).topologicalClosure = J.adjoint.range.topologicalClosure := by
    rw [hsup]
    apply le_antisymm
    · exact Submodule.topologicalClosure_mono (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    · apply Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
      have h := Submodule.topologicalClosure_map J.adjoint (⨆ n, D n)
      simpa only [hdense, Submodule.map_top] using h
  have hker : (⨆ n, U n).topologicalClosure = J.kerᗮ := by
    rw [hr, ← Submodule.orthogonal_orthogonal_eq_closure, J.adjoint.orthogonal_range,
      ContinuousLinearMap.adjoint_adjoint]
  have hp := Submodule.starProjection_tendsto_closure_iSup U hU x
  have hp' : Tendsto (fun n ↦ (U n).starProjection x) atTop
      (𝓝 (J.kerᗮ.starProjection x)) := by simpa only [hker] using hp
  simpa only [U, Submodule.starProjection_orthogonal_val, sub_sub_cancel] using hp'.const_sub x

/-- For a specified input, adding just its current narrow image to the next
packet suffices. Nested projections converge, and consecutive narrow images
are orthogonal, so their common limit vanishes. -/
theorem widthCell_adaptive_residual_tendsto (J : H →L[ℂ] K) (D : ℕ → Submodule ℂ K)
    [∀ n, FiniteDimensional ℂ (D n)] (hD : Monotone D) (x : H)
    (hnext : ∀ n, J (((D n).map J.adjoint.toLinearMap)ᗮ.starProjection x) ∈ D (n+1)) :
    Tendsto (fun n ↦ ((D n).map J.adjoint.toLinearMap)ᗮ.starProjection x)
      atTop (𝓝 (J.ker.starProjection x)) := by
  let U (n : ℕ) := (D n).map J.adjoint.toLinearMap
  let L := (⨆ n, U n).topologicalClosure
  let r (n : ℕ) := (U n)ᗮ.starProjection x
  let z := Lᗮ.starProjection x
  have hU : Monotone U := fun _ _ h ↦ Submodule.map_mono (hD h)
  have hr : Tendsto r atTop (𝓝 z) := by
    simpa only [r, z, Submodule.starProjection_orthogonal_val, L] using
      (Submodule.starProjection_tendsto_closure_iSup U hU x).const_sub x
  have hj : Tendsto (fun n ↦ J (r n)) atTop (𝓝 (J z)) := J.continuous.continuousAt.tendsto.comp hr
  have hz : J z = 0 := by
    have hlim := hj.inner (𝕜 := ℂ) (hj.comp (tendsto_add_atTop_nat 1))
    have hzero (n : ℕ) : inner ℂ (J (r n)) (J (r (n+1))) = 0 :=
      widthCell_residual_observe J (D (n+1)) x (hnext n)
    exact inner_self_eq_zero.mp (tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr (fun n ↦ (hzero n).symm)))
  have hL : L ≤ J.kerᗮ := by
    apply Submodule.topologicalClosure_minimal _ ?_ J.ker.isClosed_orthogonal
    apply iSup_le
    rintro n _ ⟨u, _, rfl⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    change inner ℂ (J.adjoint u) y = 0
    rw [J.adjoint_inner_left, show J y = 0 from hy, inner_zero_right]
  have hres : J.ker.starProjection x = z := by
    apply Submodule.eq_starProjection_of_mem_orthogonal hz
    apply hL
    simpa only [z, Submodule.starProjection_orthogonal_val, sub_sub_cancel] using
      L.starProjection_apply_mem x
  rw [hres]
  exact hr

/-- Starting from the empty packet, append the narrow image of the current
residual. The packet depends on the chosen source column. -/
def widthCellPacket (J : H →L[ℂ] K) (x : H) : ℕ → Submodule ℂ K
  | 0 => ⊥
  | n+1 =>
    let D := widthCellPacket J x n
    D ⊔ ℂ ∙ J ((D.map J.adjoint.toLinearMap)ᗮ.starProjection x)

private theorem widthCellPacket_finite (J : H →L[ℂ] K) (x : H) (n : ℕ) :
    FiniteDimensional ℂ (widthCellPacket J x n) := by
  induction n with
  | zero => exact inferInstanceAs (FiniteDimensional ℂ (⊥ : Submodule ℂ K))
  | succ n ih =>
    let _ := ih
    rw [widthCellPacket]
    infer_instance

/-- Two independently indexed vector families retain the full rank-one
update under any bounded downstream action. -/
private theorem pairUpdate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : Submodule ℂ H) [P.HasOrthogonalProjection] (A : H →L[ℂ] V) (u x : H) (y : V) :
    let d := P.starProjection u
    inner ℂ y (A ((ℂ ∙ d)ᗮ.starProjection (P.starProjection x))) =
      inner ℂ y (A (P.starProjection x)) -
        (inner ℂ d x / (‖d‖ ^ 2 : ℝ)) * inner ℂ y (A d) := by
  intro d
  have hd : P.starProjection d = d := Submodule.starProjection_eq_self_iff.mpr
    (P.starProjection_apply_mem u)
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    map_sub, map_smul, inner_sub_right, inner_smul_right,
    ← P.inner_starProjection_left_eq_right, hd]
  rfl

end Rows

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1
variable {F : Type*} [Field F] [NumberField F]
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s
local notation "G(" h ", " hs ")" => globalThetaSobolev F (1 / 2) (neg_le_self h) hs

private theorem stripMeasure_le {β γ s : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) :
    intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-β) β s ≤
      intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-γ) γ s := by
  apply withDensity_mono (ae_of_all _ fun x ↦ ?_)
  apply ENNReal.ofReal_le_ofReal
  change intervalSobolevDensity (-β) β s _ ≤ intervalSobolevDensity (-γ) γ s _
  rw [stripSobolevDensity_eq_exp_abs_mul_zeroLine hβ,
    stripSobolevDensity_eq_exp_abs_mul_zeroLine (hβ.trans h)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
    (by unfold intervalSobolevDensity; positivity)

private def narrowLp {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y} (hm : μ ≤ ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  let h : μ ≤ (1 : ℝ≥0∞) • ν := by simpa using hm
  let A : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 μ := Lp.LpToLpOfMeasureLeSMul (by simp) h
  { toFun := A
    map_add' := A.map_add
    map_smul' := by
      intro c x
      apply Lp.ext
      have ha (v : Lp ℂ 2 ν) : ⇑(A v) =ᵐ[μ] v :=
        Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) h v
      filter_upwards [ha (c • x), hm.absolutelyContinuous.ae_eq (Lp.coeFn_smul c x),
        ha x, Lp.coeFn_smul c (A x)] with t h1 h2 h3 h4
      simpa only [Pi.smul_apply, RingHom.id_apply] using
        h1.trans (h2.trans ((congrArg (c • ·) h3.symm).trans h4.symm))
    cont := A.continuous }

/-- The same representative at a narrower weight, as a complex linear map. -/
def stripWidthInclusion {β γ s : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) : W(γ, s) →L[ℂ] W(β, s) :=
  narrowLp (stripMeasure_le (F := F) (s := s) hβ h)

/-- The actual width observation on the wider spectral subspace takes the
same profile and forms its narrower quotient class. -/
@[expose] def stripWidthObservation {β γ s : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) (hs : 0 ≤ s) :
    G(hβ.trans h, hs)ᗮ →L[ℂ] spectralSobolevQuotient F (1 / 2) (neg_le_self hβ) hs :=
  (G(hβ, hs)).mkQL.comp ((stripWidthInclusion hβ h).comp (G(hβ.trans h, hs)ᗮ.subtypeL))

/-- Adding a narrow row updates the whole convolved cell response by one
separated decoration. Both the source coordinate and the test coordinate may
be pairs of curve indices. A linearly dependent row gives zero correction. -/
theorem spectralConvolution_widthCell_pair_update {β γ s : ℝ}
    (hβ : 0 ≤ β) (h : β ≤ γ) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F))
    (D : Submodule ℂ (spectralSobolevQuotient F (1 / 2) (neg_le_self hβ) hs))
    [FiniteDimensional ℂ D]
    (row : spectralSobolevQuotient F (1 / 2) (neg_le_self hβ) hs)
    {I₁ I₂ O₁ O₂ : Type*} (source : I₁ × I₂ → G(hβ.trans h, hs)ᗮ)
    (test : O₁ × O₂ → spectralSobolevQuotient F (1 / 2) (neg_le_self (hβ.trans h)) hs)
    (i : I₁ × I₂) (o : O₁ × O₂) :
    let J := stripWidthObservation (F := F) hβ h hs
    let P := (D.map J.adjoint.toLinearMap)ᗮ.starProjection
    let d := P (J.adjoint row)
    let A := (spectralConvolution (F := F) (1 / 2) (neg_le_self (hβ.trans h)) hs φ).comp
      ((G(hβ.trans h, hs)).mkQL.comp (G(hβ.trans h, hs)ᗮ.subtypeL))
    inner ℂ (test o) (A ((ℂ ∙ d)ᗮ.starProjection (P (source i)))) =
      inner ℂ (test o) (A (P (source i))) -
        (inner ℂ d (source i) / (‖d‖ ^ 2 : ℝ)) * inner ℂ (test o) (A d) := by
  intro J P d A
  exact pairUpdate _ A (J.adjoint row) (source i) (test o)

/-- On wider spectral inputs, the curve-packet residual can be forwarded
through the actual quotient test convolution before taking the packet limit. -/
theorem spectralConvolution_widthCell_residual_tendsto {β γ s : ℝ}
    (hβ : 0 ≤ β) (h : β ≤ γ) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F))
    (x : G(hβ.trans h, hs)ᗮ) :
    let J := stripWidthObservation (F := F) hβ h hs
    let D := widthCellPacket J x
    let A := (spectralConvolution (F := F) (1 / 2) (neg_le_self (hβ.trans h)) hs φ).comp
      ((G(hβ.trans h, hs)).mkQL.comp (G(hβ.trans h, hs)ᗮ.subtypeL))
    Tendsto (fun n ↦ A (widthCellResidual J (D n) x))
      atTop (𝓝 (A (J.ker.starProjection x))) := by
  intro J D A
  let _ (n : ℕ) : FiniteDimensional ℂ (D n) := widthCellPacket_finite J x n
  have hD : Monotone D := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hnext (n : ℕ) : J (((D n).map J.adjoint.toLinearMap)ᗮ.starProjection x) ∈ D (n+1) :=
    (show ℂ ∙ _ ≤ D (n+1) from le_sup_right) (Submodule.mem_span_singleton_self _)
  exact A.continuous.continuousAt.tendsto.comp (widthCell_adaptive_residual_tendsto J D hD x hnext)

section DenseTest
open scoped Classical

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "Jets(" χ ", " α ", " s ")" => SpectralStripJetIndex χ (1 / 2) α s
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jetFn(" χ ", " h ", " hs ", " j ")" =>
  (spectralStripJet_memLp χ h hs j).toLp (raw(χ, j))

/-- Retain the label and derivative order of each narrow jet in a strictly
wider strip. This also preserves the strict narrow boundary cutoff. -/
def widthJetInclusion (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ) (j : Jets(χ, β, s)) : Jets(χ, γ, s) :=
  ⟨j.val, by
    have hb := (j.mem_strip_order_pos hβ).1
    rw [spectralStripMultiplicity_interior (show j.val.2.1 ∈ Set.Ioo (-γ) γ from
      ⟨(neg_lt_neg h).trans_le hb.1, hb.2.trans_lt h⟩)]
    have hj := j.property
    unfold spectralStripMultiplicity spectralBoundaryMultiplicity at hj
    split_ifs at hj <;> omega⟩

/-- Haar integration respects almost-everywhere equalities at either strip density. -/
theorem widthMeasure_ac (α s : ℝ) (hs : 0 ≤ s) (dual : Bool) :
    μ𝔽 ≪ intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-α) α s dual := by
  let w (g : C𝔽) := intervalSobolevDensity (-α) α s (logIdeleClassNorm F g)
  have hw : Measurable w := by
    have hc : Continuous (intervalSobolevDensity (-α) α s) := by
      unfold intervalSobolevDensity
      fun_prop (disch := linarith)
    exact hc.measurable.comp ((NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).measurable.log)
  have hp (g : C𝔽) : 0 < w g :=
    mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  cases dual
  · exact withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
      (.of_forall fun g ↦ ENNReal.ofReal_ne_zero_iff.mpr (hp g))
  · exact withDensity_absolutelyContinuous' hw.inv.ennreal_ofReal.aemeasurable
      (.of_forall fun g ↦ ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (hp g)))

private theorem widthJet_pairing (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ) (hs : 0 ≤ s) (v : W(γ, s)) (j : Jets(χ, β, s)) :
    spectralSobolevPairing (stripWidthInclusion hβ h.le v) (jetFn(χ, hβ, hs, j)) =
      spectralSobolevPairing v (jetFn(χ, hβ.trans h.le, hs, widthJetInclusion χ hβ h j)) := by
  have hv : ⇑(stripWidthInclusion hβ h.le v) =ᵐ[μ𝔽] v :=
    (widthMeasure_ac (F := F) β s hs false).ae_eq
      (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa using stripMeasure_le (F := F) (s := s) hβ h.le) v)
  have hn := (widthMeasure_ac (F := F) β s hs true).ae_eq
    (MemLp.coeFn_toLp (spectralStripJet_memLp χ hβ hs j))
  have hw := (widthMeasure_ac (F := F) γ s hs true).ae_eq
    (MemLp.coeFn_toLp (spectralStripJet_memLp χ (hβ.trans h.le) hs (widthJetInclusion χ hβ h j)))
  exact integral_congr_ae (hv.mul (hn.trans hw.symm))

/-- On Masullo's dense family of wider single-jet interpolants, every
narrow observation is an explicit Kronecker entry. Any bijective reindexing
of that family retains its dense span in the wider quotient. -/
theorem widthJet_dense_reindexed_test (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ) (hs : 0 ≤ s)
    {I : Type*} (e : I ≃ Jets(χ, γ, s)) :
    ∃ v : I → W(γ, s),
      Dense (Submodule.span ℂ (Set.range fun i ↦ (G(hβ.trans h.le, hs)).mkQ (v i)) :
        Set (spectralSobolevQuotient F (1 / 2) (neg_le_self (hβ.trans h.le)) hs)) ∧
      (∀ i, spectralSobolevPairing (v i) (jetFn(χ, hβ.trans h.le, hs, e i)) = 1) ∧
      ∀ i (j : Jets(χ, β, s)),
        spectralSobolevPairing (stripWidthInclusion hβ h.le (v i)) (jetFn(χ, hβ, hs, j)) =
          if (widthJetInclusion χ hβ h j).val = (e i).val then 1 else 0 := by
  classical
  obtain ⟨v, hv, hzero, hd⟩ := spectralStripJet_denseInterpolants (a := 1/2) χ hχ (hβ.trans h.le) hs
  refine ⟨v ∘ e, ?_, fun i ↦ hv (e i), ?_⟩
  · have hr := e.surjective.range_comp (fun j ↦ (G(hβ.trans h.le, hs)).mkQ (v j))
    rw [show (Set.range fun i ↦ (G(hβ.trans h.le, hs)).mkQ ((v ∘ e) i)) = _ from hr]
    exact hd
  · intro i j
    rw [widthJet_pairing χ hβ h hs _ j]
    by_cases heq : widthJetInclusion χ hβ h j = e i
    · rw [ite_eq_left (congrArg Subtype.val heq), heq]
      exact hv (e i)
    · rw [ite_eq_right (fun he ↦ heq (Subtype.ext he))]
      exact hzero _ _ (Ne.symm heq)


/-- The wider-norm test on a dense family, with arbitrary addresses. A
Riesz row has zero width-kernel component exactly when its jet occurred
at the narrower width. The family is dense in the linear-span sense. -/
theorem widthCell_dense_reindexed_residual_test (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ) (hs : 0 ≤ s)
    {I : Type*} (e : I ≃ Jets(χ, γ, s)) :
    let J := stripWidthObservation (F := F) hβ h.le hs
    ∃ row : I → (G(hβ.trans h.le, hs))ᗮ,
      Dense (Submodule.span ℂ (Set.range row) : Set (G(hβ.trans h.le, hs))ᗮ) ∧
      (∀ i (x : (G(hβ.trans h.le, hs))ᗮ), inner ℂ (row i) x =
        spectralSobolevPairing x.val (jetFn(χ, hβ.trans h.le, hs, e i))) ∧
      ∀ i, J.ker.starProjection (row i) = 0 ↔ e i ∈ Set.range (widthJetInclusion χ hβ h) := by
  classical
  intro J
  let G := G(hβ.trans h.le, hs)
  let inc := stripWidthInclusion (F := F) (s := s) hβ h.le
  let T := (modulatedIntervalSobolev_dual (continuousIdeleClassNorm F)
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽
    (-γ) γ s (neg_le_self (hβ.trans h.le)) hs).exists.choose
  let L (j : Jets(χ, γ, s)) := T.symm (jetFn(χ, hβ.trans h.le, hs, j))
  have hL (j : Jets(χ, γ, s)) (v : W(γ, s)) :
      L j v = spectralSobolevPairing v (jetFn(χ, hβ.trans h.le, hs, j)) :=
    (spectralSobolevPairing_dual (neg_le_self (hβ.trans h.le)) hs (L j) v).2.trans
      (congrArg (spectralSobolevPairing v) (T.apply_symm_apply _))
  let row (i : I) := (InnerProductSpace.toDual ℂ (↥Gᗮ)).symm ((L (e i)).comp Gᗮ.subtypeL)
  have hrow (i : I) (x : Gᗮ) : inner ℂ (row i) x = L (e i) x.val :=
    InnerProductSpace.toDual_symm_apply
  have hw := spectralStripJet_commonKernel (a := 1/2) χ hχ (hβ.trans h.le) hs
  have hn := spectralStripJet_commonKernel (a := 1/2) χ hχ hβ hs
  have test (k : Jets(χ, β, s)) (v : W(γ, s)) :
      spectralSobolevPairing (inc v) (jetFn(χ, hβ, hs, k)) = L (widthJetInclusion χ hβ h k) v :=
    (widthJet_pairing χ hβ h hs v k).trans (hL _ _).symm
  have hobs (x : Gᗮ) : J x = 0 ↔ inc x.val ∈ G(hβ, hs) := Submodule.Quotient.mk_eq_zero _
  refine ⟨row, ?_, fun i x ↦ (hrow i x).trans (hL _ _), ?_⟩
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    apply eq_bot_iff.mpr
    intro x hx
    have hg : x.val ∈ G := by
      apply (hw _).mpr
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [← hL, ← hrow i x]
      exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
    apply Subtype.ext
    exact inner_self_eq_zero.mp ((G.mem_orthogonal _).mp x.property _ hg)
  · intro i
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    constructor
    · intro hzero
      by_contra hmissing
      obtain ⟨v, _, hunit, hread⟩ := widthJet_dense_reindexed_test χ hχ hβ h hs e
      let g := G.starProjection (v i)
      have hg (j : Jets(χ, γ, s)) : L j g = 0 :=
        (hL j g).trans ((hw g).mp (G.starProjection_apply_mem _) j)
      let x : Gᗮ := ⟨v i - g, G.sub_starProjection_mem_orthogonal _⟩
      have hx : J x = 0 := by
        apply (hobs x).mpr
        apply (hn _).mpr
        intro k
        rw [test]
        change L _ (v i - g) = 0
        rw [map_sub, hg, sub_zero, ← test]
        exact (hread i k).trans (ite_eq_right (fun he ↦ hmissing ⟨k, Subtype.ext he⟩))
      have hz := hzero x hx
      rw [hrow] at hz
      change L (e i) (v i - g) = 0 at hz
      rw [map_sub, hg, sub_zero, hL, hunit] at hz
      exact one_ne_zero hz
    · rintro ⟨k, hk⟩ x hx
      rw [hrow, ← hk, ← test]
      exact (hn _).mp ((hobs x).mp hx) k

/-- The width observation has zero kernel exactly when all wider jet
labels, including derivative orders, occur at the narrower width. -/
theorem widthObservation_injective_iff_all_jets (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ) (hs : 0 ≤ s) :
    Function.Injective (stripWidthObservation (F := F) hβ h.le hs) ↔
      Function.Surjective (widthJetInclusion (s := s) χ hβ h) := by
  obtain ⟨row, hd, _, hrow⟩ :=
    widthCell_dense_reindexed_residual_test χ hχ hβ h hs (Equiv.refl (Jets(χ, γ, s)))
  rw [← widthCell_dense_test_iff_injective _ row hd]
  exact forall_congr' hrow

end DenseTest

section ForwardConvolution

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C(" h ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) _ _ _ (neg_le_self h) hs φ

/-- Width observation takes the quotient of the same narrower representative. -/
theorem stripWidthObservation_apply {β γ s : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) (hs : 0 ≤ s)
    (x : G(hβ.trans h, hs)ᗮ) :
    stripWidthObservation (F := F) hβ h hs x = (G(hβ, hs)).mkQ (stripWidthInclusion hβ h x.val) :=
  rfl

/-- Width inclusion keeps the Haar representative used by the orbital kernels. -/
theorem widthInclusion_haar_ae {β γ s : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ)
    (hs : 0 ≤ s) (v : W(γ, s)) : ⇑(stripWidthInclusion hβ h v) =ᵐ[μ𝔽] v :=
  (widthMeasure_ac (F := F) β s hs false).ae_eq
    (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa using stripMeasure_le (F := F) (s := s) hβ h) v)

/-- The ambient Bruhat convolution is compatible with width inclusion on the weighted spaces. -/
theorem widthInclusion_testAction {β γ s : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) (v : W(γ, s)) :
    stripWidthInclusion hβ h (C(hβ.trans h, hs, φ) v) =
      C(hβ, hs, φ) (stripWidthInclusion hβ h v) := by
  let inc := stripWidthInclusion (F := F) (s := s) hβ h
  have hv := widthInclusion_haar_ae hβ h hs v
  have hc : lcaConvolution μ𝔽 φ.val v = lcaConvolution μ𝔽 φ.val (inc v) := by
    funext x
    apply integral_congr_ae
    have hm := ((measurePreserving_mul_right μ𝔽 x).comp
      (Measure.measurePreserving_inv (μ := μ𝔽))).quasiMeasurePreserving.ae_eq_comp hv.symm
    exact hm.mono fun y hy ↦ congrArg (φ.val y * ·) hy
  apply Lp.ext
  apply (withDensity_absolutelyContinuous μ𝔽 _).ae_eq
  exact (widthInclusion_haar_ae hβ h hs (C(hβ.trans h, hs, φ) v)).trans
    ((hardySobolevTestAction_apply μ𝔽 (continuousIdeleClassNorm F) (-γ) γ s
      (neg_le_self (hβ.trans h)) hs φ v).trans
      ((Filter.EventuallyEq.of_eq hc).trans
        (hardySobolevTestAction_apply μ𝔽 (continuousIdeleClassNorm F) (-β) β s
          (neg_le_self hβ) hs φ (inc v)).symm))

/-- Masullo's test convolution on the wider spectral representatives. The
orthogonal representative and the ambient convolution have the same quotient class. -/
def widthSpectralTestAction {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) : G(hγ, hs)ᗮ →L[ℂ] G(hγ, hs)ᗮ :=
  (G(hγ, hs)ᗮ.orthogonalProjectionOnto).comp ((C(hγ, hs, φ)).comp G(hγ, hs)ᗮ.subtypeL)

/-- Wider geometric vectors have all the admitted narrow moments zero. -/
theorem stripWidthInclusion_mem_globalTheta {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (hs : 0 ≤ s) {g : W(γ, s)} (hg : g ∈ G(hβ.trans h.le, hs)) :
    stripWidthInclusion hβ h.le g ∈ G(hβ, hs) := by
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  apply (spectralStripJet_commonKernel (a := 1/2) χ hχ hβ hs _).mpr
  intro j
  exact (widthJet_pairing χ hβ h hs g j).trans
    ((spectralStripJet_commonKernel (a := 1/2) χ hχ (hβ.trans h.le) hs g).mp hg _)

/-- The actual change of strip width intertwines convolution, including
the geometric correction incurred by taking the wider spectral representative. -/
theorem stripWidthObservation_intertwines_convolution {β γ s : ℝ}
    (hβ : 0 ≤ β) (h : β < γ) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) :
    let J := stripWidthObservation (F := F) hβ h.le hs
    J.comp (widthSpectralTestAction (hβ.trans h.le) hs φ) =
      (spectralConvolution (F := F) (1/2) (neg_le_self hβ) hs φ).comp J := by
  intro J
  let G := G(hβ.trans h.le, hs)
  let N := G(hβ, hs)
  let inc := stripWidthInclusion (F := F) (s := s) hβ h.le
  ext x
  let v := C(hβ.trans h.le, hs, φ) x.val
  change N.mkQ (inc (Gᗮ.starProjection v)) =
    spectralConvolution (F := F) (1/2) (neg_le_self hβ) hs φ (N.mkQ (inc x.val))
  have hz : N.mkQ (inc (G.starProjection v)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (stripWidthInclusion_mem_globalTheta hβ h hs (G.starProjection_apply_mem v))
  rw [G.starProjection_orthogonal_val, map_sub, map_sub, hz, sub_zero, spectralConvolution_mkQ]
  exact congrArg N.mkQ (widthInclusion_testAction hβ h.le hs φ x.val)

/-- A requested narrow output row is removed for every wider source cell
by adjoining its narrow convolution adjoint to the shared packet. -/
theorem widthCell_forward_convolution_observe {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (D : Submodule ℂ (spectralSobolevQuotient F (1/2) (neg_le_self hβ) hs))
    (row : spectralSobolevQuotient F (1/2) (neg_le_self hβ) hs)
    (x : G(hβ.trans h.le, hs)ᗮ)
    (hrow : (spectralConvolution (F := F) (1/2) (neg_le_self hβ) hs φ).adjoint row ∈ D) :
    let J := stripWidthObservation (F := F) hβ h.le hs
    inner ℂ row (J (widthSpectralTestAction (hβ.trans h.le) hs φ (widthCellResidual J D x))) = 0 :=
  widthCell_forward_observe _ _ _ (stripWidthObservation_intertwines_convolution hβ h hs φ) D x hrow

private theorem ambientRow_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Submodule ℂ H) [N.HasOrthogonalProjection] (w y : H) :
    inner ℂ w y = inner ℂ (N.mkQ w) (N.mkQ y) + inner ℂ (N.starProjection w) y := by
  have hq (v : H) : N.mkQ (Nᗮ.starProjection v) = N.mkQ v := by
    rw [N.starProjection_orthogonal_val, map_sub, Submodule.mkQ_apply N (N.starProjection v),
      (Submodule.Quotient.mk_eq_zero _).mpr (N.starProjection_apply_mem v), sub_zero]
  have hp : inner ℂ (N.mkQ (Nᗮ.starProjection w)) (N.mkQ (Nᗮ.starProjection y)) =
      inner ℂ (Nᗮ.starProjection w) (Nᗮ.starProjection y) := by
    apply Submodule.Quotient.inner_mk_mk <;> exact Nᗮ.starProjection_apply_mem _
  rw [← hq w, ← hq y, hp,
    ← Nᗮ.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
      (Nᗮ.starProjection_apply_mem w), N.starProjection_orthogonal_val, inner_sub_left, sub_add_cancel]

/-- After the adjoint of a physical row's narrow quotient class has been
accounted for, testing the ambient convolved residual gives exactly the
geometric component of that row. This keeps the ambient output in the order
convolution after wider spectral input, as used in the projective kernel. -/
theorem widthCell_ambient_convolution_row {β γ s : ℝ} (hβ : 0 ≤ β) (h : β < γ)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (D : Submodule ℂ (spectralSobolevQuotient F (1/2) (neg_le_self hβ) hs))
    (w : W(β, s)) (x : G(hβ.trans h.le, hs)ᗮ)
    (hrow : (spectralConvolution (F := F) (1/2) (neg_le_self hβ) hs φ).adjoint
      ((G(hβ, hs)).mkQ w) ∈ D) :
    let J := stripWidthObservation (F := F) hβ h.le hs
    let r := widthCellResidual J D x
    let y := stripWidthInclusion hβ h.le (C(hβ.trans h.le, hs, φ) r.val)
    inner ℂ w y = inner ℂ ((G(hβ, hs)).starProjection w) y := by
  intro J r y
  let N := G(hβ, hs)
  let B := spectralConvolution (F := F) (1/2) (neg_le_self hβ) hs φ
  have hqy : N.mkQ y = B (J r) := by
    change N.mkQ (stripWidthInclusion hβ h.le (C(hβ.trans h.le, hs, φ) r.val)) =
      B (N.mkQ (stripWidthInclusion hβ h.le r.val))
    rw [widthInclusion_testAction, spectralConvolution_mkQ]
  have hz : inner ℂ (B.adjoint (N.mkQ w)) (J r) = 0 := widthCell_residual_observe J D x hrow
  rw [ambientRow_split N w y, hqy, ← B.adjoint_inner_left, hz, zero_add]

end ForwardConvolution
end RiemannMasullo.Chapter12
