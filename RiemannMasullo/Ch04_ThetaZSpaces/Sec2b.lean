module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2b_IsotypicAverages

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2
public import RiemannMasullo.Ch03_IdelicZeta.Sec3b

import RiemannMasullo.Ch04_ThetaZSpaces.Sec2b_Imports
import RiemannMasullo.Ch03_IdelicZeta.Sec2
import RiemannMasullo.Ch03_IdelicZeta.Sec4
import all RiemannMasullo.Ch04_ThetaZSpaces.Sec2
import all RiemannMasullo.AppD_SchwartzBruhat.Sec1b
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.AutomaticContinuity
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Separable
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec3b
import all RiemannMasullo.Ch07_PeriodicSchauderBases.Sec3b
import RiemannMasullo.ForMathlib.Topology.Algebra.Module.StrongDualQuotient
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.StrongDual
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.StrongBidual

import all RiemannMasullo.Ch04_ThetaZSpaces.Sec2
import RiemannMasullo.ForMathlib.Topology.ContinuousMap.Sigma
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.Bochner.Regular
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

public import Mathlib.RepresentationTheory.Basic

import Mathlib.MeasureTheory.Integral.Pi

import RiemannMasullo.AppC_LCTVS.Sec1

import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.ContinuousOfBounded

/-! # Homogeneous theta spaces and Fourier descent

Masullo, §4.2.2–4.2.4, pp. 158–167. Every S-local space includes all archimedean places.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open Bornology Filter Function IsDedekindDomain MeasureTheory NumberField Topology
open scoped NumberField.AdeleRing NNReal
set_option quotPrecheck false
variable {F : Type*} [Field F] [NumberField F]
variable {S T U : Finset (HeightOneSpectrum (𝓞 F))}
local notation "ℬ𝔽" => SchwartzBruhat (Multiplicative 𝔸[F])
local notation "ℬₛ(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "Θ𝔽" => GlobalAdelicThetaSpace F
local notation "Θₛ(" S ")" => SLocalAdelicThetaSpace F S
local notation "K𝔽" => LinearMap.ker (adelicThetaLinearMap F)
local notation "Kₛ(" S ")" => LinearMap.ker (sLocalAdelicTheta F S)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ(" S ")" => SIdeleQuotient F S
local notation "m𝔽" => ideleClassNorm F
local notation "mₛ(" S ")" => sIdeleQuotientNorm F S
local notation "C₁" => MonoidHom.ker m𝔽
local notation "J₁(" S ")" => MonoidHom.ker (mₛ(S))
local notation "Θ𝔽ω(" ω ")" => GlobalHomogeneousThetaSpace F ω
local notation "Θₛω(" S ", " ω ")" => SLocalHomogeneousThetaSpace F S ω
local notation "K𝔽ω(" ω ")" => LinearMap.ker (homogeneousAdelicThetaLinearMap F ω)
local notation "Kₛω(" S ", " ω ")" => LinearMap.ker (sLocalHomogeneousAdelicTheta F S ω)
local notation "ρ𝔽" => (existsUnique_globalThetaAction (F := F)).exists.choose
local notation "ρₛ(" S ")" => (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose
local notation "ρ𝔽₁" => (ρ𝔽).comp (MonoidHom.ker m𝔽).subtype
local notation "ρₛ₁(" S ")" => (ρₛ(S)).comp (MonoidHom.ker (mₛ(S))).subtype
local notation "E𝔽ω(" ω ")" => actionIsotype ρ𝔽₁ ω
local notation "Eₛω(" S ", " ω ")" => actionIsotype (ρₛ₁(S)) ω
local notation "μ𝔽₁" => normOneIdeleClassTamagawaMeasure F
local notation "μₛ₁(" S ")" => sLocalNormOneQuotientMeasure F S

section

/-- An unconditional product with finite multiplicative support converges to its finite product. -/
private theorem hasProd_of_finiteMulSupport {ι : Type*} (f : ι → ℂ)
    (hf : f.HasFiniteMulSupport) : HasProd f (∏ᶠ i, f i) := by
  rw [← tprod_eq_finprod (L := SummationFilter.unconditional _) hf]
  exact (multipliable_of_hasFiniteMulSupport hf).hasProd

end

open Classical in
/-- Paper: (4.2.3.4), p. 160.
For a norm chart unramified outside S, insertion from S into T multiplies the
zeta integral by the product of unit masses and Euler factors at the added places. -/
theorem sLocalIdelicMellin_transition (hST : S ⊆ T) (f : ℬₛ(S))
    (χ : PontryaginDual C𝔽) (s : ℂ) (hs : 1 < s.re)
    (hc : ideleClassNormTwist χ s ∈ unramifiedOutside F S) :
    let c := ideleClassNormTwist χ s
    let cS := sIdeleRestriction F S ⟨c, hc⟩
    let cT := sIdeleRestriction F T ⟨c, fun v hv ↦ hc v (fun h ↦ hv (hST h))⟩
    sLocalIdelicZetaIntegral (sAdeleSchwartzTransition F hST f) cT =
      (∏ v ∈ T \ S, (((finiteLocalMultiplicativeTamagawaMeasure F v)
        (v.adicCompletionIntegers F).units).toReal : ℂ) * finiteHeckeEulerFactor χ v s) *
      sLocalIdelicZetaIntegral f cS := by
  intro c cS cT
  let V := HeightOneSpectrum (𝓞 F)
  let M (v : V) : ℂ := ((finiteLocalMultiplicativeTamagawaMeasure F v)
    (v.adicCompletionIntegers F).units).toReal
  let E (v : V) := finiteHeckeEulerFactor χ v s
  let a (R : Finset V) : ℂ := ∏ᶠ v : {v : V // v ∉ R}, M v.val
  let b (R : Finset V) : ℂ := ∏' v : {v : V // v ∉ R}, E v.val
  let A (R : Finset V) : ℂ := a R * b R
  have hM : M.HasFiniteMulSupport := by
    have hm : ∀ᶠ v : V in cofinite, (finiteLocalMultiplicativeTamagawaMeasure F v)
        (v.adicCompletionIntegers F).units = 1 := by
      simpa only [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, eventually_cofinite]
        using finiteLocalTamagawaMass_finite F
    exact eventually_cofinite.mp (hm.mono fun v hv ↦ by
      simp only [M, hv, ENNReal.toReal_one, Complex.ofReal_one])
  have hM_ne (v : V) : M v ≠ 0 := by
    have hv : 0 < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
    dsimp only [M]
    rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (pow_pos hv _)).ne')
  have hE : HasProd E (finiteHeckeL χ ⟨s, hs⟩) := finiteHeckeL_hasProd χ ⟨s, hs⟩
  have hL := finiteHeckeL_ne_zero_of_one_lt_re χ ⟨s, hs⟩
  have hE_ne (v : V) : E v ≠ 0 := fun hv ↦
    hL (hE.tprod_eq.symm.trans (tprod_of_exists_eq_zero ⟨v, hv⟩))
  have hsplit (R : Finset V) :
      (∏ v ∈ R, M v * E v) * A R = (∏ᶠ v, M v) * finiteHeckeL χ ⟨s, hs⟩ := by
    let C : Set V := (R : Set V)ᶜ
    have hEC : Multipliable (fun v : C ↦ E v.val) :=
      (hasProd_subtype_iff_mulIndicator.mpr
        (hE.congr_cofinite₀ (s := R) (g := C.mulIndicator E) (fun v _ ↦ hE_ne v)
          (fun v hv ↦ (Set.mulIndicator_of_mem hv E).symm))).multipliable
    have hMC : (fun v : C ↦ M v.val).HasFiniteMulSupport :=
      hM.preimage Subtype.val_injective.injOn
    exact ((R.hasProd (fun v ↦ M v * E v)).mul_compl
      ((hasProd_of_finiteMulSupport _ hMC).mul hEC.hasProd)).unique
      ((hasProd_of_finiteMulSupport M hM).mul hE)
  have hAT : A T ≠ 0 := fun h ↦
    (mul_ne_zero (finprod_ne_zero hM_ne) hL) (by rw [← hsplit T, h, mul_zero])
  have hremove : A S = (∏ v ∈ T \ S, M v * E v) * A T := by
    have hAS : (∏ v ∈ S, M v * E v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ mul_ne_zero (hM_ne v) (hE_ne v)
    apply mul_left_cancel₀ hAS
    rw [hsplit S, ← hsplit T, ← Finset.prod_sdiff (f := fun v ↦ M v * E v) hST]
    ac_rfl
  let ZS := sLocalIdelicZetaIntegral f cS
  let ZT := sLocalIdelicZetaIntegral (sAdeleSchwartzTransition F hST f) cT
  let Z := globalIdelicZetaIntegral (sAdeleSchwartzToGlobal F S f) c
  have hS : Z = a S * ZS * b S := weilIdentity_unramifiedOutside S f χ s hs hc
  have hcomp : sAdeleSchwartzToGlobal F T (sAdeleSchwartzTransition F hST f) =
      sAdeleSchwartzToGlobal F S f :=
    LinearMap.congr_fun (sAdeleSchwartzToGlobal_comp F hST) f
  have hT : Z = a T * ZT * b T :=
    (congrArg (fun g ↦ globalIdelicZetaIntegral g c) hcomp).symm.trans
      (weilIdentity_unramifiedOutside T (sAdeleSchwartzTransition F hST f) χ s hs
        (fun v hv ↦ hc v (fun h ↦ hv (hST h))))
  have heq : A T * ZT = A S * ZS :=
    (mul_right_comm (a T) (b T) ZT).trans
      (hT.symm.trans (hS.trans (mul_right_comm (a S) ZS (b S))))
  change ZT = (∏ v ∈ T \ S, M v * E v) * ZS
  apply mul_left_cancel₀ hAT
  rw [heq, hremove, mul_assoc]
  exact mul_left_comm (∏ v ∈ T \ S, M v * E v) (A T) ZS

local notation "A𝔽(" ω ")" => (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose
local notation "Aₛ(" S ", " χ ")" =>
  (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) χ).exists.choose
local notation "P𝔽(" ω ")" => (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose
local notation "Pₛ(" S ", " χ ")" =>
  (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) χ).exists.choose

/-- A normalized character average splits the inclusion of its isotype. Transposing
the splitting realizes the strong dual of any equivalent space inside the ambient strong dual. -/
private theorem strongDual_nuclear_of_compact_isotype.{test} {G E Q : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : G →* (E →L[ℂ] E))
    (ω : PontryaginDual G) (P : E →L[ℂ] E) (hP : IsPettisIsotypicAverageOn μ Set.univ ρ ω P)
    (e : Q ≃L[ℂ] actionIsotype ρ ω) (hE : IsNuclearTVS.{test} (StrongDual ℂ E)) :
    IsNuclearTVS.{test} (StrongDual ℂ Q) := by
  let V := actionIsotype ρ ω
  let c : ℂ := μ.real Set.univ
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_univ_pos (μ := μ)).ne'
  let A := P.codRestrict V (compactActionAverage_mem_isotype μ ρ ω P hP)
  let q := e.symm.toContinuousLinearMap.comp A
  let i := c⁻¹ • (V.subtypeL.comp e.toContinuousLinearMap)
  have hretract (y : Q) : q (i y) = y := by
    apply e.injective
    change e (e.symm _) = e y
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change P (c⁻¹ • (e y : E)) = (e y : E)
    rw [map_smul, compactActionAverage_apply_isotype μ ρ ω P hP (e y).property]
    exact inv_smul_smul₀ hc _
  let pull := ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ q
  let back := ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ i
  have hleft : Function.LeftInverse back pull := fun φ ↦
    ContinuousLinearMap.ext fun y ↦ congrArg φ (hretract y)
  exact nuclear_of_linear_embedding pull (hleft.isEmbedding back.continuous pull.continuous) hE

/-- Compose the homogeneous-to-coinvariant identification with the compact average's
identification of its kernel quotient with the isotype. -/
private theorem globalThetaIsotypicAverage_equiv_of_coinvariants {G E T : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
    [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] (H : Submodule ℂ T) (q : T → E)
    (μ : Measure N) [μ.IsHaarMeasure] (ρ : G →* (E →L[ℂ] E))
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) (ω : PontryaginDual N) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn μ Set.univ (ρ.comp N.subtype) ω P)
    (h : let D := (Submodule.span ℂ (Set.range (fun p : N × E ↦
      p.2 - star (ω p.1 : ℂ) • ρ p.1.val p.2))).topologicalClosure
      ∃ e : (T ⧸ H) ≃L[ℂ] (E ⧸ D), ∀ f : T, e (Submodule.Quotient.mk f) = D.mkQ (q f)) :
    IsClosed (actionIsotype (ρ.comp N.subtype) ω : Set E) ∧
      ∃ e : (T ⧸ H) ≃L[ℂ] actionIsotype (ρ.comp N.subtype) ω, ∀ f, (e (H.mkQ f) : E) = P (q f) := by
  have hc : Continuous (fun p : N × E ↦ (ρ.comp N.subtype) p.1 p.2) :=
    hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hker := compactActionAverage_ker μ (ρ.comp N.subtype) hc ω P hP
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply] at hker
  dsimp only at h
  rw [← hker] at h
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha⟩ := compactActionAverage_quotient_equiv μ (ρ.comp N.subtype) hc ω P hP
  exact ⟨isClosed_actionIsotype _ ω, e.trans a, fun f ↦
    (congrArg (fun v ↦ (a v : E)) (he f)).trans (ha (q f))⟩

/-- The global equivalence given by the full Haar integral includes the total
mass factor used in Ch04 Sec5, Ch05 Sec2 and Sec3, Ch08 Sec2 and Sec6, and Ch11 Sec1. -/
theorem globalThetaIsotypicAverage_equiv_prev (ω : PontryaginDual C₁) :
    IsClosed (E𝔽ω(ω) : Set Θ𝔽) ∧
      ∃ e : Θ𝔽ω(ω) ≃L[ℂ] E𝔽ω(ω), ∀ f : ℬ𝔽,
        (e ((K𝔽ω(ω)).mkQ f) : Θ𝔽) = A𝔽(ω) ((K𝔽).mkQ f) := by
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space C₁ := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ𝔽₁).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let : T2Space Θ𝔽 := (globalAdelicThetaSpace_t2_iff_isClosed (F := F)).mpr adelicTheta_ker_isClosed
  let : PolynormableSpace ℂ Θ𝔽 := globalAdelicThetaSpace_polynormable (F := F)
  let : Module ℝ Θ𝔽 := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ Θ𝔽 := IsScalarTower.restrictScalars ℝ ℂ _
  let : LocallyConvexSpace ℝ Θ𝔽 := (PolynormableSpace.withSeminorms ℂ Θ𝔽).toLocallyConvexSpace
  with_reducible_and_instances
    exact globalThetaIsotypicAverage_equiv_of_coinvariants (G := C𝔽) (E := Θ𝔽) (T := ℬ𝔽)
      C₁ (K𝔽ω(ω)) (K𝔽).mkQ μ𝔽₁ ρ𝔽 (existsUnique_globalThetaAction (F := F)).exists.choose_spec.1
      ω (A𝔽(ω)) (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose_spec
      (globalHomogeneousThetaSpace_equiv_coinvariants (F := F) ω)

section

/-- Dividing a compact Haar average by its mass gives the probability projector
and rescales the identification of the homogeneous quotient with the isotype. -/
private theorem thetaIsotypicAverage_probability {G E Q T : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : G →* (E →L[ℂ] E))
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) (ω : PontryaginDual G)
    (A : E →L[ℂ] E) (hA : IsPettisIsotypicAverageOn μ Set.univ ρ ω A)
    (hP : ∃! P : E →L[ℂ] E, IsPettisIsotypicAverageOn ((μ Set.univ)⁻¹ • μ) Set.univ ρ ω P)
    (q : T → Q) (p : T → E)
    (h : IsClosed (actionIsotype ρ ω : Set E) ∧
      ∃ e : Q ≃L[ℂ] actionIsotype ρ ω, ∀ f, (e (q f) : E) = A (p f)) :
    let P := hP.exists.choose
    P.comp P = P ∧ IsClosed (actionIsotype ρ ω : Set E) ∧
      ∃ e : Q ≃L[ℂ] actionIsotype ρ ω, ∀ f, (e (q f) : E) = P (p f) := by
  intro P
  let c : ℝ := (μ.real Set.univ)⁻¹
  have hnormal : P = c • A := by
    apply hP.unique hP.exists.choose_spec
    intro u
    have hu := hA u
    simp only [Measure.restrict_univ] at hu ⊢
    obtain ⟨hi, he⟩ := hu
    refine ⟨fun φ ↦ (hi φ).to_average, PettisWeakCompletion.ext E fun φ ↦ ?_⟩
    have hφ := congrArg (PettisWeakCompletion.eval E φ) he
    change φ (A u) = ∫ g, φ (star (ω g : ℂ) • ρ g u) ∂μ at hφ
    change φ (c • A u) = ∫ g, φ (star (ω g : ℂ) • ρ g u) ∂((μ Set.univ)⁻¹ • μ)
    rw [integral_smul_measure, ENNReal.toReal_inv]
    exact ((φ.restrictScalars ℝ).map_smul c (A u)).trans (congrArg (c • ·) hφ)
  refine ⟨?_, h.1, ?_⟩
  · rw [hnormal]
    exact compactActionAverage_idempotent μ ρ hρ ω A hA
  · obtain ⟨e, he⟩ := h.2
    have hc : c ≠ 0 := inv_ne_zero (measureReal_univ_pos (μ := μ)).ne'
    let a : actionIsotype ρ ω ≃L[ℂ] actionIsotype ρ ω :=
      { LinearEquiv.smulOfNeZero ℂ _ (c : ℂ) (Complex.ofReal_ne_zero.mpr hc) with
        continuous_toFun := continuous_const_smul (c : ℂ)
        continuous_invFun := continuous_const_smul (c : ℂ)⁻¹ }
    refine ⟨e.trans a, fun f ↦ ?_⟩
    change (c : ℂ) • (e (q f) : E) = P (p f)
    rw [he f, hnormal]
    rfl

end

/-- Specialize compact probability averaging to the global theta action. -/
private theorem globalThetaIsotypicAverage_probability (ω : PontryaginDual C₁) :
    (P𝔽(ω)).comp (P𝔽(ω)) = P𝔽(ω) ∧ IsClosed (E𝔽ω(ω) : Set Θ𝔽) ∧
      ∃ e : Θ𝔽ω(ω) ≃L[ℂ] E𝔽ω(ω), ∀ f : ℬ𝔽,
        (e ((K𝔽ω(ω)).mkQ f) : Θ𝔽) = P𝔽(ω) ((K𝔽).mkQ f) := by
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space C₁ := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ𝔽₁).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let : T2Space Θ𝔽 := globalAdelicThetaSpace_t2_iff_isClosed.mpr (adelicTheta_ker_isClosed (F := F))
  let : PolynormableSpace ℂ Θ𝔽 := globalAdelicThetaSpace_polynormable (F := F)
  let : Module ℝ Θ𝔽 := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ Θ𝔽 := IsScalarTower.restrictScalars ℝ ℂ _
  let : LocallyConvexSpace ℝ Θ𝔽 := (PolynormableSpace.withSeminorms ℂ Θ𝔽).toLocallyConvexSpace
  have hρ : Continuous (fun p : C₁ × Θ𝔽 ↦ ρ𝔽₁ p.1 p.2) :=
    (existsUnique_globalThetaAction (F := F)).exists.choose_spec.1.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  with_reducible_and_instances
    exact thetaIsotypicAverage_probability μ𝔽₁ ρ𝔽₁ hρ ω (A𝔽(ω))
      (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose_spec
      (existsUnique_globalThetaIsotypicAverage (F := F) ω) (K𝔽ω(ω)).mkQ (K𝔽).mkQ
      (globalThetaIsotypicAverage_equiv_prev (F := F) ω)

/-- Paper: (4.2.3.9), p. 163.
The global probability average fixes its image. -/
theorem globalThetaIsotypicAverage_idempotent (ω : PontryaginDual C₁) :
    (P𝔽(ω)).comp (P𝔽(ω)) = P𝔽(ω) := by
  exact (globalThetaIsotypicAverage_probability ω).1

/-- Paper: Proposition 4.2.3.2(1), p. 162.
The global homogeneous quotient identifies with the closed isotype by sending
the class of a test to the probability projector of its ordinary theta class. -/
theorem globalThetaIsotypicAverage_equiv (ω : PontryaginDual C₁) :
    IsClosed (E𝔽ω(ω) : Set Θ𝔽) ∧
      ∃ e : Θ𝔽ω(ω) ≃L[ℂ] E𝔽ω(ω), ∀ f : ℬ𝔽,
        (e ((K𝔽ω(ω)).mkQ f) : Θ𝔽) = P𝔽(ω) ((K𝔽).mkQ f) := by
  exact (globalThetaIsotypicAverage_probability ω).2

section
variable {ω : PontryaginDual (ideleClassNorm F).ker}

/-- Paper: Theorem 4.2.3.1(2), p. 159.
The strong dual of the global homogeneous quotient is nuclear. -/
theorem globalHomogeneousThetaSpace_strongDual_nuclear :
    IsNuclearTVS (StrongDual ℂ Θ𝔽ω(ω)) := by
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space C₁ := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ𝔽₁).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let : T2Space Θ𝔽 := (globalAdelicThetaSpace_t2_iff_isClosed (F := F)).mpr adelicTheta_ker_isClosed
  let : PolynormableSpace ℂ Θ𝔽 := globalAdelicThetaSpace_polynormable (F := F)
  let : Module ℝ Θ𝔽 := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ Θ𝔽 := IsScalarTower.restrictScalars ℝ ℂ _
  let : LocallyConvexSpace ℝ Θ𝔽 := (PolynormableSpace.withSeminorms ℂ Θ𝔽).toLocallyConvexSpace
  with_reducible_and_instances
    exact strongDual_nuclear_of_compact_isotype μ𝔽₁ ρ𝔽₁ ω (A𝔽(ω))
      (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose_spec
      (globalThetaIsotypicAverage_equiv_prev (F := F) ω).2.choose
      (globalAdelicThetaSpace_strongDual_nuclear (F := F))

/-- Paper: Theorem 4.2.3.1(2), p. 159.
The strong dual of the global homogeneous quotient is Montel. -/
theorem globalHomogeneousThetaSpace_strongDual_montel :
    BarrelledSpace ℂ (StrongDual ℂ Θ𝔽ω(ω)) ∧ MontelSpace ℂ (StrongDual ℂ Θ𝔽ω(ω)) := by
  have hN : IsNuclearTVS.{0} Θ𝔽ω(ω) :=
    globalHomogeneousThetaSpace_nuclear (F := F) (ω := ω)
  let : T2Space Θ𝔽ω(ω) := hN.1
  let : PolynormableSpace ℂ Θ𝔽ω(ω) := hN.2.1
  let : MontelSpace ℂ Θ𝔽ω(ω) := (globalHomogeneousThetaSpace_montel (F := F) (ω := ω)).2
  let : CompleteSpace (StrongDual ℂ Θ𝔽ω(ω)) :=
    globalHomogeneousThetaSpace_strongDual_complete (F := F) (ω := ω)
  have hdual : IsNuclearTVS.{0} (StrongDual ℂ Θ𝔽ω(ω)) :=
    globalHomogeneousThetaSpace_strongDual_nuclear (F := F) (ω := ω)
  let : PolynormableSpace ℂ (StrongDual ℂ Θ𝔽ω(ω)) := hdual.2.1
  refine ⟨barrelled_strongDual_of_montel, ⟨fun B hc hb ↦ ?_⟩⟩
  simpa only [hc.closure_eq] using
    isCompact_closure_of_isNuclearTVS (StrongDual ℂ Θ𝔽ω(ω)) hdual hb

end

/-- The S-local equivalence given by the full Haar integral includes the total
mass factor used in Ch04 Sec3b and Sec4, Ch05 Sec2, and Ch11 Sec1. -/
theorem sLocalThetaIsotypicAverage_equiv_prev (χ : PontryaginDual (J₁(S))) :
    IsClosed (Eₛω(S, χ) : Set (Θₛ(S))) ∧
      ∃ e : Θₛω(S, χ) ≃L[ℂ] Eₛω(S, χ), ∀ f : ℬₛ(S),
        (e ((Kₛω(S, χ)).mkQ f) : Θₛ(S)) = Aₛ(S, χ) ((Kₛ(S)).mkQ f) := by
  let E := SLocalAdelicThetaSpace F S
  let G := J₁(S)
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let : T2Space (Jₛ(S)) := inferInstanceAs (T2Space (_ ⧸ _))
  let : T2Space G := inferInstanceAs (T2Space ((sIdeleQuotientNorm F S).ker : Set (Jₛ(S))))
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : T2Space E := (sLocalAdelicThetaSpace_t2_iff_isClosed (F := F) (S := S)).mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : PolynormableSpace ℂ E := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : (μₛ₁(S)).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  with_reducible_and_instances
    exact globalThetaIsotypicAverage_equiv_of_coinvariants (G := Jₛ(S)) (E := E) (T := ℬₛ(S))
      G (Kₛω(S, χ)) (Kₛ(S)).mkQ (μₛ₁(S)) (ρₛ(S))
      (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.1 χ (Aₛ(S, χ))
      (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) χ).exists.choose_spec
      (sLocalHomogeneousThetaSpace_equiv_coinvariants (F := F) (S := S) χ)

/-- Specialize compact probability averaging to the S-local theta action. -/
private theorem sLocalThetaIsotypicAverage_probability (χ : PontryaginDual (J₁(S))) :
    (Pₛ(S, χ)).comp (Pₛ(S, χ)) = Pₛ(S, χ) ∧ IsClosed (Eₛω(S, χ) : Set (Θₛ(S))) ∧
      ∃ e : Θₛω(S, χ) ≃L[ℂ] Eₛω(S, χ), ∀ f : ℬₛ(S),
        (e ((Kₛω(S, χ)).mkQ f) : Θₛ(S)) = Pₛ(S, χ) ((Kₛ(S)).mkQ f) := by
  let E := Θₛ(S)
  let G := J₁(S)
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let : T2Space (Jₛ(S)) := inferInstanceAs (T2Space (_ ⧸ _))
  let : T2Space G := inferInstanceAs (T2Space ((sIdeleQuotientNorm F S).ker : Set (Jₛ(S))))
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : (μₛ₁(S)).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : T2Space E := sLocalAdelicThetaSpace_t2_iff_isClosed.mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : PolynormableSpace ℂ E := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have hρ : Continuous (fun p : G × E ↦ (ρₛ₁(S)) p.1 p.2) :=
    (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.1.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  with_reducible_and_instances
    exact thetaIsotypicAverage_probability (μₛ₁(S)) (ρₛ₁(S)) hρ χ (Aₛ(S, χ))
      (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) χ).exists.choose_spec
      (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) χ) (Kₛω(S, χ)).mkQ (Kₛ(S)).mkQ
      (sLocalThetaIsotypicAverage_equiv_prev (F := F) (S := S) χ)

/-- Paper: (4.2.3.9), p. 163.
The S-local probability average fixes its image. -/
theorem sLocalThetaIsotypicAverage_idempotent (χ : PontryaginDual (J₁(S))) :
    (Pₛ(S, χ)).comp (Pₛ(S, χ)) = Pₛ(S, χ) := by
  exact (sLocalThetaIsotypicAverage_probability χ).1

/-- Paper: Proposition 4.2.3.2(1), p. 162.
The S-local homogeneous quotient identifies with the closed isotype by sending
the class of a test to the probability projector of its ordinary theta class. -/
theorem sLocalThetaIsotypicAverage_equiv (χ : PontryaginDual (J₁(S))) :
    IsClosed (Eₛω(S, χ) : Set (Θₛ(S))) ∧
      ∃ e : Θₛω(S, χ) ≃L[ℂ] Eₛω(S, χ), ∀ f : ℬₛ(S),
        (e ((Kₛω(S, χ)).mkQ f) : Θₛ(S)) = Pₛ(S, χ) ((Kₛ(S)).mkQ f) := by
  exact (sLocalThetaIsotypicAverage_probability χ).2

/-- Paper: Theorem 4.2.3.1(2), p. 159.
The strong dual of the S-local homogeneous quotient is nuclear. -/
theorem sLocalHomogeneousThetaSpace_strongDual_nuclear (χ : PontryaginDual (J₁(S))) :
    IsNuclearTVS (StrongDual ℂ (Θₛω(S, χ))) := by
  let E := SLocalAdelicThetaSpace F S
  let G := J₁(S)
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let : T2Space (Jₛ(S)) := inferInstanceAs (T2Space (_ ⧸ _))
  let : T2Space G := inferInstanceAs (T2Space ((sIdeleQuotientNorm F S).ker : Set (Jₛ(S))))
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : T2Space E := (sLocalAdelicThetaSpace_t2_iff_isClosed (F := F) (S := S)).mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : PolynormableSpace ℂ E := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : (μₛ₁(S)).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : Module ℝ E := Module.restrictScalars ℝ ℂ E
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  with_reducible_and_instances
    exact strongDual_nuclear_of_compact_isotype (μₛ₁(S)) (ρₛ₁(S)) χ (Aₛ(S, χ))
      (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) χ).exists.choose_spec
      (sLocalThetaIsotypicAverage_equiv_prev (F := F) (S := S) χ).2.choose
      (sLocalAdelicThetaSpace_strongDual_nuclear (F := F) (S := S))

set_option linter.overlappingInstances false in
/-- A continuous function on a compact abelian group whose integrals against all characters
vanish is zero. -/
private theorem exists_globalThetaToHomogeneousProduct_charUnique {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (φ : C(G, ℂ))
    (hz : ∀ χ : PontryaginDual G, ∫ x, φ x * (χ x : ℂ) ∂μ = 0) : φ = 0 := by
  let ev (x : G) : PontryaginDual G →* Circle :=
    { toFun := fun χ ↦ χ x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hsep : Injective ev := fun _ _ h ↦
    pontryaginDual_pairing_separates.1 (funext (DFunLike.congr_fun h))
  have hi : Integrable φ μ :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := ae_eq_zero_of_integral_mul_circle_eq_zero ev (fun χ ↦ χ.continuous) hsep hi hz
  have heq := Measure.eq_of_ae_eq hae φ.continuous continuous_const
  exact ContinuousMap.ext fun g ↦ congrFun heq g

private theorem exists_globalThetaToHomogeneousProduct_pi {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] {ι : Type*} (K : Submodule ℂ E) (L : ι → Submodule ℂ E)
    (hKL : ∀ i, K ≤ L i) (hinj : ∀ f, (∀ i, f ∈ L i) → f ∈ K) :
    ∃ P : (E ⧸ K) →L[ℂ] (∀ i, E ⧸ L i),
      Injective P ∧ ∀ (f : E) i, P (K.mkQ f) i = (L i).mkQ f := by
  let P : (E ⧸ K) →ₗ[ℂ] (∀ i, E ⧸ L i) :=
    LinearMap.pi fun i ↦ K.mapQ (L i) LinearMap.id (hKL i)
  have hc : Continuous P :=
    K.isQuotientMap_mkQ.continuous_iff.mpr
      (continuous_pi fun i ↦ (L i).isQuotientMap_mkQ.continuous)
  refine ⟨⟨P, hc⟩, ?_, fun f i ↦ rfl⟩
  change Injective P
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun q hq ↦ ?_)
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    refine (Submodule.Quotient.mk_eq_zero K).mpr (hinj f fun i ↦ ?_)
    exact (Submodule.Quotient.mk_eq_zero (L i)).mp (congrFun hq i)

private theorem exists_sLocalThetaToHomogeneousProduct_le (χ : PontryaginDual (J₁(S))) :
    Kₛ(S) ≤ Kₛω(S, χ) := by
  intro f hf
  have hθ (g : Jₛ(S)) : sLocalAdelicThetaOnClasses F S f g = 0 := by
    induction g using QuotientGroup.induction_on with | H x => ?_
    exact (sLocalAdelicThetaOnClasses_mk F S f x).trans
      (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x)
  refine LinearMap.mem_ker.mpr (ContinuousMap.ext fun g ↦ ?_)
  rw [sLocalHomogeneousAdelicTheta_apply]
  simp [hθ]

private theorem exists_globalThetaToHomogeneousProduct_le (ω : PontryaginDual C₁) :
    K𝔽 ≤ K𝔽ω(ω) := by
  intro f hf
  have hθ : adelicTheta f = 0 := hf
  refine LinearMap.mem_ker.mpr (ContinuousMap.ext fun g ↦ ?_)
  change homogeneousAdelicTheta ω f g = 0
  simp [homogeneousAdelicTheta, hθ]

private theorem exists_sLocalThetaToHomogeneousProduct_ker (f : ℬₛ(S))
    (hf : ∀ χ : PontryaginDual (J₁(S)), f ∈ Kₛω(S, χ)) : f ∈ Kₛ(S) := by
  let : MeasurableSpace (J₁(S)) := borel _
  have : BorelSpace (J₁(S)) := ⟨rfl⟩
  have : CompactSpace (J₁(S)) := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  have : T2Space (Jₛ(S)) :=
    letI := isClosed_sProjectedDiagonal (F := F) (S := S)
    inferInstance
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SAdeleRing F S) := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology (SAdeleRing F S)ˣ :=
    (sIdeleGroup_description F S).1.secondCountableTopology
  let : SecondCountableTopology (Jₛ(S)) := inferInstance
  let : SecondCountableTopology (J₁(S)) := TopologicalSpace.Subtype.secondCountableTopology _
  let μ := sLocalNormOneQuotientMeasure F S
  have : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  have : μ.Regular := Measure.regular_of_isMulLeftInvariant isCompact_univ
    (by simp) (measure_ne_top μ _)
  have hθ : sLocalAdelicThetaOnClasses F S f = 0 := by
    ext g
    let φ : C(J₁(S), ℂ) := ⟨fun h ↦ sLocalAdelicThetaOnClasses F S f (g * h.val),
      (sLocalAdelicThetaOnClasses F S f).continuous.comp
        (continuous_const.mul continuous_subtype_val)⟩
    have hφ : φ = 0 := exists_globalThetaToHomogeneousProduct_charUnique μ φ fun χ ↦ by
      have h := DFunLike.congr_fun (LinearMap.mem_ker.mp (hf χ)) g
      rw [sLocalHomogeneousAdelicTheta_apply] at h
      exact h
    simpa [φ] using DFunLike.congr_fun hφ 1
  refine LinearMap.mem_ker.mpr (ContinuousMap.ext fun x ↦ ?_)
  refine (sLocalAdelicThetaOnClasses_mk F S f x).symm.trans ?_
  rw [hθ]
  rfl

private theorem exists_globalThetaToHomogeneousProduct_ker (f : ℬ𝔽)
    (hf : ∀ ω : PontryaginDual C₁, f ∈ K𝔽ω(ω)) : f ∈ K𝔽 := by
  let : MeasurableSpace C𝔽 := borel _
  have : BorelSpace C𝔽 := ⟨rfl⟩
  have : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  have : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let μ := normOneIdeleClassTamagawaMeasure F
  have hspec := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec
  have : μ.IsHaarMeasure := hspec.2.2.2.1
  have : μ.Regular := hspec.2.2.2.2.1
  have hθ : adelicTheta f = 0 := by
    ext g
    let φ : C(C₁, ℂ) := ⟨fun h ↦ adelicTheta f (h.val * g),
      (adelicTheta f).continuous.comp (continuous_subtype_val.mul continuous_const)⟩
    have hφ : φ = 0 := exists_globalThetaToHomogeneousProduct_charUnique μ φ fun ω ↦ by
      have h := DFunLike.congr_fun (LinearMap.mem_ker.mp (hf ω)) g
      exact h
    simpa [φ] using DFunLike.congr_fun hφ 1
  exact hθ

/-- Paper: Proposition 4.2.3.2(2), p. 162.
The canonical global map to the product of homogeneous theta quotients is
continuous and injective. -/
theorem exists_globalThetaToHomogeneousProduct :
    ∃ P : Θ𝔽 →L[ℂ] (∀ ω : PontryaginDual C₁, Θ𝔽ω(ω)),
      Injective P ∧ ∀ (f : ℬ𝔽) ω, P ((K𝔽).mkQ f) ω = (K𝔽ω(ω)).mkQ f :=
  exists_globalThetaToHomogeneousProduct_pi (K𝔽) (fun ω ↦ K𝔽ω(ω))
    exists_globalThetaToHomogeneousProduct_le exists_globalThetaToHomogeneousProduct_ker

/-- Paper: Proposition 4.2.3.2(2), p. 162.
The canonical S-local map to the product of homogeneous theta quotients is
continuous and injective. -/
theorem exists_sLocalThetaToHomogeneousProduct :
    ∃ P : Θₛ(S) →L[ℂ] (∀ χ : PontryaginDual (J₁(S)), Θₛω(S, χ)),
      Injective P ∧ ∀ (f : ℬₛ(S)) χ, P ((Kₛ(S)).mkQ f) χ = (Kₛω(S, χ)).mkQ f :=
  exists_globalThetaToHomogeneousProduct_pi (Kₛ(S)) (fun χ ↦ Kₛω(S, χ))
    exists_sLocalThetaToHomogeneousProduct_le exists_sLocalThetaToHomogeneousProduct_ker

local notation "M𝔽ω(" ω ")" => meromorphicNormOneComponent m𝔽
  (isProperMap_ideleClassNorm F).continuous ω (globalIdelicOrderBound (F := F))
local notation "Mₛω(" S ", " ω ")" => meromorphicNormOneComponent (mₛ(S))
  (isProperMap_sIdeleQuotientNorm F S).continuous ω (sLocalIdelicOrderBound (F := F) (S := S))

/-- Restriction to a norm-one component is continuous for compact convergence, and
restricting a continuation preserves its pole bound. -/
private theorem exists_globalHomogeneousThetaMellin_restriction {G : Type*}
    [CommGroup G] [TopologicalSpace G] (m : G →* ℝ≥0ˣ) (hm : Continuous m)
    (ω : PontryaginDual m.ker) (b : QuasiCharacter G → WithTop ℤ) :
    ∃ R : ↥(meromorphicWithPoleBound (quasiCharacterNormTwist m hm) b) →L[ℂ]
        ↥(meromorphicNormOneComponent m hm ω b),
      ∀ u c, (R u).val c = u.val ⟨c.val.val, c.property⟩ := by
  let Ω := {c : QuasiCharacter G // ∀ h : m.ker, c h.val = (ω h : ℂ)}
  let i : C({c : Ω // 0 ≤ b c.val}, {c : QuasiCharacter G // 0 ≤ b c}) :=
    ⟨fun c ↦ ⟨c.val.val, c.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let M := meromorphicWithPoleBound (quasiCharacterNormTwist m hm) b
  let A := (ContinuousMap.compCLM ℂ ℂ i).comp M.subtypeL
  refine ⟨A.codRestrict _ ?_, fun _ _ ↦ rfl⟩
  intro u
  obtain ⟨Z, hZ, hgerm⟩ := u.property
  exact ⟨fun c ↦ Z c.val, fun c ↦ hZ (i c), fun c ↦ hgerm c.val⟩

/-- Paper: (4.2.3.14), p. 163.
The global Mellin transform on homogeneous classes is continuous and injective.
On a representative it gives the component of the global Mellin transform in (4.2.2.2). -/
theorem exists_globalHomogeneousThetaMellin (ω : PontryaginDual C₁) :
    ∃ Z : Θ𝔽ω(ω) →L[ℂ] ↥(M𝔽ω(ω)), Injective Z ∧
      ∀ (f : ℬ𝔽) c,
        (Z ((K𝔽ω(ω)).mkQ f)).val c = globalIdelicZFunction f c.val.val := by
  refine (exists_globalHomogeneousThetaMellin_restriction m𝔽
    (isProperMap_ideleClassNorm F).continuous ω (globalIdelicOrderBound (F := F))).elim fun R hR ↦ ?_
  let L : ℬ𝔽 →L[ℂ] _ := ⟨globalIdelicMellin_prev (F := F), globalIdelicMellin_continuous⟩
  let T : ℬ𝔽 →L[ℂ] ↥(M𝔽ω(ω)) := R.comp L
  have hT (f : ℬ𝔽) c : (T f).val c =
      (globalIdelicMellin_prev (F := F) f).val ⟨c.val.val, c.property⟩ := hR _ c
  have hker : K𝔽ω(ω) = T.ker := by
    apply SetLike.ext
    intro f
    constructor
    · intro hf
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact ContinuousMap.ext fun c ↦ (hT f c).trans
        ((mem_homogeneousAdelicTheta_ker_iff_prev ω f).mp hf _ c.val.property)
    · intro hf
      apply (mem_homogeneousAdelicTheta_ker_iff_prev ω f).mpr
      intro c hc
      exact (hT f ⟨⟨c.val, hc⟩, c.property⟩).symm.trans
        (congrArg (fun v : ↥(M𝔽ω(ω)) ↦ v.val ⟨⟨c.val, hc⟩, c.property⟩)
          (LinearMap.mem_ker.mp hf))
  exact ⟨(K𝔽ω(ω)).liftQL T hker.le,
    LinearMap.ker_eq_bot.mp ((K𝔽ω(ω)).ker_liftQ_eq_bot T.toLinearMap hker.le hker.ge), hT⟩

/-- Restrict a bounded-pole continuation and its regular values along the component inclusion. -/
private theorem exists_sLocalHomogeneousThetaMellin_restrict {G : Type*} [CommGroup G]
    [TopologicalSpace G] (m : G →* ℝ≥0ˣ) (hm : Continuous m) (χ : PontryaginDual m.ker)
    (b : QuasiCharacter G → WithTop ℤ) :
    ∃ R : ↥(meromorphicWithPoleBound (quasiCharacterNormTwist m hm) b) →L[ℂ]
        ↥(meromorphicNormOneComponent m hm χ b),
      ∀ u c, (R u).val c = u.val ⟨c.val.val, c.property⟩ := by
  let X := {c : QuasiCharacter G // ∀ h : m.ker, c h.val = (χ h : ℂ)}
  let i : C({c : X // 0 ≤ b c.val}, {c // 0 ≤ b c}) :=
    ⟨fun c ↦ ⟨c.val.val, c.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hmem (u : ↥(meromorphicWithPoleBound (quasiCharacterNormTwist m hm) b)) :
      u.val.comp i ∈ meromorphicNormOneComponent m hm χ b := by
    obtain ⟨Z, hZ, hgerm⟩ := u.property
    exact ⟨fun c ↦ Z c.val, fun c ↦ hZ (i c), fun c ↦ hgerm c.val⟩
  exact ⟨{ toFun := fun u ↦ ⟨u.val.comp i, hmem u⟩
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           cont := ((ContinuousMap.continuous_precomp i).comp continuous_subtype_val).subtype_mk hmem },
    fun _ _ ↦ rfl⟩

/-- Descend the component restriction when vanishing on its regular locus characterizes the kernel. -/
private theorem exists_sLocalHomogeneousThetaMellin_of_ker {G : Type*} [CommGroup G]
    [TopologicalSpace G] (m : G →* ℝ≥0ˣ) (hm : Continuous m) (χ : PontryaginDual m.ker)
    (b : QuasiCharacter G → WithTop ℤ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (K : Submodule ℂ E)
    (M : E →L[ℂ] ↥(meromorphicWithPoleBound (quasiCharacterNormTwist m hm) b))
    (hK : ∀ f, f ∈ K ↔ ∀ c : {c // 0 ≤ b c},
      (∀ h : m.ker, c.val h.val = (χ h : ℂ)) → (M f).val c = 0) :
    ∃ Z : (E ⧸ K) →L[ℂ] ↥(meromorphicNormOneComponent m hm χ b), Injective Z ∧
      ∀ f c, (Z (K.mkQ f)).val c = (M f).val ⟨c.val.val, c.property⟩ := by
  obtain ⟨R, hR⟩ := exists_sLocalHomogeneousThetaMellin_restrict m hm χ b
  let L := R.comp M
  have hker : K = L.ker := by
    refine Submodule.ext fun f ↦ (hK f).trans ?_
    change _ ↔ R (M f) = 0
    constructor
    · intro hf
      exact Subtype.ext (ContinuousMap.ext fun c ↦ (hR (M f) c).trans
        (hf ⟨c.val.val, c.property⟩ c.val.property))
    · intro hf c hc
      let d : {x : {x : QuasiCharacter G // ∀ h : m.ker, x h.val = (χ h : ℂ)} //
          0 ≤ b x.val} := ⟨⟨c.val, hc⟩, c.property⟩
      exact (hR (M f) d).symm.trans
        (congrArg (fun u : ↥(meromorphicNormOneComponent m hm χ b) ↦ u.val d) hf)
  refine ⟨K.liftQL L hker.le, ?_, fun f c ↦ hR (M f) c⟩
  exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ L.toLinearMap hker)

/-- The component transform with the equivalent pole bound from the functional-equation
factor is used in Ch04 Sec3b. -/
theorem exists_sLocalHomogeneousThetaMellin_prev (χ : PontryaginDual (J₁(S))) :
    ∃ Z : Θₛω(S, χ) →L[ℂ] ↥(Mₛω(S, χ)), Injective Z ∧
      ∀ (f : ℬₛ(S)) c,
        (Z ((Kₛω(S, χ)).mkQ f)).val c = sLocalIdelicZFunction f c.val.val := by
  exact exists_sLocalHomogeneousThetaMellin_of_ker (mₛ(S))
    (isProperMap_sIdeleQuotientNorm F S).continuous χ (sLocalIdelicOrderBound (F := F) (S := S))
    (Kₛω(S, χ)) ⟨sLocalIdelicMellin_prev (F := F) (S := S), sLocalIdelicMellin_continuous_prev⟩
    (mem_sLocalHomogeneousAdelicTheta_ker_iff_prev (F := F) (S := S) χ)

/-- Paper: (4.2.3.14), p. 163.
The S-local component transform is a continuous linear injection with divisor bounded below
by the restriction of the divisor of the local Hecke L-function. On a test class it restricts
the full S-local Mellin transform to regular characters of the component. -/
theorem exists_sLocalHomogeneousThetaMellin (χ : PontryaginDual (J₁(S))) :
    let hm := (isProperMap_sIdeleQuotientNorm F S).continuous
    ∃ Z : Θₛω(S, χ) →L[ℂ] ↥(meromorphicNormOneComponent (mₛ(S)) hm χ sLocalHeckeLOrder),
      Injective Z ∧ ∀ (f : ℬₛ(S)) c,
        (Z ((Kₛω(S, χ)).mkQ f)).val c =
          (sLocalIdelicMellinWithHeckeDivisor (F := F) (S := S) f).val ⟨c.val.val, c.property⟩ := by
  intro hm
  let L := sLocalIdelicMellin_prev (F := F) (S := S)
  -- Transport the continuation and its regular locus together.
  suffices ∀ (b : QuasiCharacter (Jₛ(S)) → WithTop ℤ) (hb : sLocalIdelicOrderBound = b),
      ∃ Z : Θₛω(S, χ) →L[ℂ] ↥(meromorphicNormOneComponent (mₛ(S)) hm χ b),
        Injective Z ∧ ∀ (f : ℬₛ(S)) c,
          (Z ((Kₛω(S, χ)).mkQ f)).val c =
            ((hb ▸ L : ℬₛ(S) →ₗ[ℂ]
              ↥(meromorphicWithPoleBound (quasiCharacterNormTwist (mₛ(S)) hm) b)) f).val
                ⟨c.val.val, c.property⟩ from
    this _ (funext (sLocalIdelicOrderBound_eq_heckeLOrder (F := F) (S := S)))
  rintro b rfl
  exact exists_sLocalHomogeneousThetaMellin_prev χ

/-- Paper: (4.2.3.15), p. 163.
Global insertion commutes with passage to homogeneous theta quotients. -/
theorem sLocalThetaToHomogeneous_commutes {ω : PontryaginDual C₁}
    (hω : NormOneCharacterUnramifiedOutside (F := F) ω S) (x : Θₛ(S)) :
    let P := (exists_globalThetaToHomogeneousProduct (F := F)).choose
    let Q := (exists_sLocalThetaToHomogeneousProduct (F := F) (S := S)).choose
    P (sLocalThetaToGlobal F S x) ω =
      sLocalHomogeneousThetaToGlobal (F := F) (ω := ω) hω
        (Q x (sLocalNormOneCharacter (F := F) S ω hω)) := by
  intro P Q
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    exact ((exists_globalThetaToHomogeneousProduct (F := F)).choose_spec.2
      (sAdeleSchwartzToGlobal F S f) ω).trans
      ((congrArg (sLocalHomogeneousThetaToGlobal (F := F) (ω := ω) hω)
        ((exists_sLocalThetaToHomogeneousProduct (F := F) (S := S)).choose_spec.2 f
          (sLocalNormOneCharacter (F := F) S ω hω))).trans
        (sLocalHomogeneousThetaToGlobal_mk (F := F) (ω := ω) hω f)).symm

section

/-- When an idempotent realizes a quotient as a subspace, a representative of a projected
class gives the same class in the smaller quotient. This transfers a representative-level
identity to the subspace coordinates. -/
private theorem projectedInsertion_of_representatives {B E Q Y : Type*}
    (q : B → E) (qχ : B → Q) (hq : Surjective q) (hqχ : Surjective qχ)
    (P : E → E) (hP : ∀ y, P (P y) = P y)
    (j : Q → E) (hj : Injective j) (hjχ : ∀ f, j (qχ f) = P (q f))
    (u : E → Y) (v : Q → Y) (huv : ∀ f, v (qχ f) = u (q f)) (x : Q) : v x = u (j x) := by
  obtain ⟨f, hf⟩ := hqχ x
  obtain ⟨g, hg⟩ := hq (j x)
  have hfix : P (j x) = j x := by rw [← hf, hjχ, hP]
  have hgχ : qχ g = x := hj ((hjχ g).trans ((congrArg P hg).trans hfix))
  exact (congrArg v hgχ.symm).trans ((huv g).trans (congrArg u hg))

end

/-- The quotient insertion agrees with ordinary insertion followed by the global
projection on each test representative. -/
private theorem sLocalThetaToHomogeneous_projectedInsertion_mk {ω : PontryaginDual C₁}
    (hω : NormOneCharacterUnramifiedOutside (F := F) ω S) (f : ℬₛ(S)) :
    let e := (globalThetaIsotypicAverage_equiv ω).2.choose
    (e (sLocalHomogeneousThetaToGlobal hω
      ((Kₛω(S, sLocalNormOneCharacter S ω hω)).mkQ f)) : Θ𝔽) =
      P𝔽(ω) (sLocalThetaToGlobal F S ((Kₛ(S)).mkQ f)) := by
  intro e
  calc
    _ = (e ((K𝔽ω(ω)).mkQ (sAdeleSchwartzToGlobal F S f)) : Θ𝔽) :=
      congrArg (fun y ↦ (e y : Θ𝔽)) (sLocalHomogeneousThetaToGlobal_mk hω f)
    _ = P𝔽(ω) ((K𝔽).mkQ (sAdeleSchwartzToGlobal F S f)) :=
      (globalThetaIsotypicAverage_equiv ω).2.choose_spec (sAdeleSchwartzToGlobal F S f)
    _ = _ := congrArg (P𝔽(ω)) (sLocalThetaToGlobal_mk f).symm

/-- Paper: (4.2.3.15), p. 163.
In closed-isotype coordinates the bottom arrow is ordinary insertion followed by
projection to the chosen global character. -/
theorem sLocalThetaToHomogeneous_projectedInsertion {ω : PontryaginDual C₁}
    (hω : NormOneCharacterUnramifiedOutside (F := F) ω S)
    (x : Θₛω(S, sLocalNormOneCharacter S ω hω)) :
    let eS := (sLocalThetaIsotypicAverage_equiv (sLocalNormOneCharacter S ω hω)).2.choose
    let e := (globalThetaIsotypicAverage_equiv ω).2.choose
    (e (sLocalHomogeneousThetaToGlobal hω x) : Θ𝔽) =
      P𝔽(ω) (sLocalThetaToGlobal F S (eS x)) := by
  intro eS e
  let χ := sLocalNormOneCharacter S ω hω
  have hP (y : Θₛ(S)) : Pₛ(S, χ) (Pₛ(S, χ) y) = Pₛ(S, χ) y :=
    DFunLike.congr_fun (sLocalThetaIsotypicAverage_idempotent χ) y
  exact projectedInsertion_of_representatives (Kₛ(S)).mkQ (Kₛω(S, χ)).mkQ
    (Kₛ(S)).mkQ_surjective (Kₛω(S, χ)).mkQ_surjective (Pₛ(S, χ)) hP
    (fun y ↦ (eS y : Θₛ(S))) (fun _ _ h ↦ eS.injective (Subtype.ext h))
    (sLocalThetaIsotypicAverage_equiv χ).2.choose_spec
    (fun y ↦ P𝔽(ω) (sLocalThetaToGlobal F S y))
    (fun y ↦ (e (sLocalHomogeneousThetaToGlobal hω y) : Θ𝔽))
    (sLocalThetaToHomogeneous_projectedInsertion_mk hω) x

section TranslationRelations

local notation "diag𝔽" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "diagₛ(" S ")" => Units.map
  (((adeleProjection F S).comp (integralAdelesOutside F S).subtype).comp
    (integralAdeleDiagonal F S)).toMonoidHom

local notation "V𝔽" => Submodule.span ℂ (Set.range (fun p : Fˣ × ℬ𝔽 ↦
  p.2 - schwartzBruhatUnitTranslate (R := 𝔸[F]) (diag𝔽 p.1) p.2))
local notation "Vₛ(" S ")" => Submodule.span ℂ (Set.range (fun
  p : ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ × ℬₛ(S) ↦
    p.2 - schwartzBruhatUnitTranslate (R := SAdeleRing F S) (diagₛ(S) p.1) p.2))

/-- For a closed submodule `K` and a submodule `V ≤ K`, the closure of `V` in the topology
pulled back along the quotient map by `K` is `K`: the image of `V` is `{0}`, which is closed
in the quotient, and its preimage is `K`. -/
private theorem sLocalThetaKernel_eq_induced_closure_of_le {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (K V : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (hV : V ≤ K) :
    @closure E (TopologicalSpace.induced K.mkQ inferInstance) (V : Set E) = (K : Set E) := by
  have h0 : K.mkQ '' (V : Set E) = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, V.zero_mem, map_zero _⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero K).mpr (hV hv)
  have hc : IsClosed ({0} : Set (E ⧸ K)) := by
    refine K.isQuotientMap_mkQ.isCoinducing.isClosed_preimage.mp ?_
    convert hK using 1
    ext f
    exact Submodule.Quotient.mk_eq_zero K
  ext f
  rw [closure_induced, h0, hc.closure_eq, Set.mem_singleton_iff, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, SetLike.mem_coe]

/-- S-local theta of a translate is S-local theta evaluated at the inverse-translated idele. -/
private theorem sLocalThetaKernel_eq_induced_closure_translate_apply
    (S : Finset (HeightOneSpectrum (𝓞 F))) (g x : (SAdeleRing F S)ˣ) (f : ℬₛ(S)) :
    sLocalAdelicTheta F S (schwartzBruhatUnitTranslate g f) x =
      sLocalAdelicTheta F S f (g⁻¹ * x) := by
  let d := (Units.map ((adeleProjection F S).comp
    (integralAdelesOutside F S).subtype).toMonoidHom).comp
      (Units.map (integralAdeleDiagonal F S).toMonoidHom)
  refine (sLocalAdelicTheta_apply F S (schwartzBruhatUnitTranslate g f) x).trans
    (Eq.trans ?_ (sLocalAdelicTheta_apply F S f (g⁻¹ * x)).symm)
  exact tsum_congr fun t ↦ congrArg (fun y ↦ f (Multiplicative.ofAdd y))
    (mul_left_comm g.inv (d t).val x.val)

/-- S-local theta is unchanged when a test function is translated by a diagonal S-unit,
since S-local theta factors through the S-idele quotient. -/
private theorem sLocalThetaKernel_eq_induced_closure_translate
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (u : ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ) (f : ℬₛ(S)) :
    sLocalAdelicTheta F S (schwartzBruhatUnitTranslate (R := SAdeleRing F S) (diagₛ(S) u) f) =
      sLocalAdelicTheta F S f := by
  refine ContinuousMap.ext fun x ↦
    (sLocalThetaKernel_eq_induced_closure_translate_apply S _ x f).trans
      (sLocalAdelicTheta_factorsThrough F S f ?_)
  refine QuotientGroup.eq.mpr ?_
  rw [mul_inv_rev, inv_inv, mul_comm _ x, mul_inv_cancel_left]
  exact ⟨Units.map (integralAdeleDiagonal F S).toMonoidHom u, ⟨u, rfl⟩, Units.ext rfl⟩

/-- Paper: Remark 4.2.3.4(1), p. 165.
The S-local theta kernel is the closure of the span of S-unit translation differences
for the topology pulled back from the theta quotient. -/
theorem sLocalThetaKernel_eq_induced_closure (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let q : ℬₛ(S) → Θₛ(S) := (Kₛ(S)).mkQ
    let t : TopologicalSpace (ℬₛ(S)) := TopologicalSpace.induced q inferInstance
    let V := Vₛ(S)
    let K : Set (ℬₛ(S)) := (Kₛ(S) : Set (ℬₛ(S)))
    @closure _ t V.carrier = K := by
  refine sLocalThetaKernel_eq_induced_closure_of_le (Kₛ(S)) _
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, rfl⟩
  exact LinearMap.sub_mem_ker_iff.mpr
    (sLocalThetaKernel_eq_induced_closure_translate S p.1 p.2).symm

/-- Global theta of a translate is global theta evaluated at the inverse-translated class. -/
private theorem globalThetaKernel_eq_induced_closure_translate_apply (g : IdeleGroup (𝓞 F) F)
    (f : ℬ𝔽) (a : C𝔽) :
    adelicTheta (schwartzBruhatUnitTranslate g f) a =
      adelicTheta f ((QuotientGroup.mk g)⁻¹ * a) := by
  induction a using QuotientGroup.induction_on with | H x => ?_
  change _ = adelicTheta f (QuotientGroup.mk (g⁻¹ * x))
  rw [adelicTheta_mk (schwartzBruhatUnitTranslate g f) x, adelicTheta_mk f (g⁻¹ * x)]
  exact tsum_congr fun t ↦ congrArg (fun y ↦ f (Multiplicative.ofAdd y))
    (mul_left_comm g.inv (algebraMap F 𝔸[F] (t : F)) x.val)

/-- Global theta is unchanged when a test function is translated by a principal idele,
since principal ideles are trivial in the idele class group. -/
private theorem globalThetaKernel_eq_induced_closure_translate (a : Fˣ) (f : ℬ𝔽) (c : C𝔽) :
    adelicTheta (schwartzBruhatUnitTranslate (R := 𝔸[F]) (diag𝔽 a) f) c = adelicTheta f c := by
  have h1 : (QuotientGroup.mk (diag𝔽 a) : C𝔽) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have h2 : (QuotientGroup.mk (diag𝔽 a) : C𝔽)⁻¹ * c = c := by
    rw [h1, inv_one, one_mul]
  exact (globalThetaKernel_eq_induced_closure_translate_apply (diag𝔽 a) f c).trans
    (congrArg (adelicTheta f) h2)

/-- Paper: Remark 4.2.3.4(2), p. 165.
The global theta kernel is the closure of the span of principal translation differences
for the topology pulled back from the theta quotient. -/
theorem globalThetaKernel_eq_induced_closure :
    let q : ℬ𝔽 → Θ𝔽 := (K𝔽).mkQ
    let t := TopologicalSpace.induced q inferInstance
    let V : Set ℬ𝔽 := (V𝔽).carrier
    @closure _ t V = (K𝔽 : Set ℬ𝔽) := by
  refine sLocalThetaKernel_eq_induced_closure_of_le (K𝔽) _ (adelicTheta_ker_isClosed (F := F))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, rfl⟩
  exact LinearMap.sub_mem_ker_iff.mpr ((adelicThetaLinearMap_apply (F := F) p.2).trans
    ((ContinuousMap.ext fun c ↦
      (globalThetaKernel_eq_induced_closure_translate p.1 p.2 c).symm).trans
        (adelicThetaLinearMap_apply (F := F) _).symm))

/-- Paper: Remark 4.2.3.4, p. 165.
In the pullback topology the closure of zero is the S-local theta kernel. -/
theorem sLocalThetaKernel_eq_induced_closure_zero :
    @closure _ (TopologicalSpace.induced (Kₛ(S)).mkQ inferInstance) ({0} : Set ℬₛ(S)) =
      (Kₛ(S) : Set ℬₛ(S)) := by
  simpa only [Submodule.bot_coe] using
    sLocalThetaKernel_eq_induced_closure_of_le (Kₛ(S)) ⊥
      (sLocalAdelicTheta_ker_isClosed (F := F) (S := S)) bot_le

/-- Paper: Remark 4.2.3.4, p. 165.
In the pullback topology the closure of zero is the global theta kernel. -/
theorem globalThetaKernel_eq_induced_closure_zero :
    @closure _ (TopologicalSpace.induced (K𝔽).mkQ inferInstance) ({0} : Set ℬ𝔽) =
      (K𝔽 : Set ℬ𝔽) := by
  simpa only [Submodule.bot_coe] using
    sLocalThetaKernel_eq_induced_closure_of_le (K𝔽) ⊥ (adelicTheta_ker_isClosed (F := F)) bot_le

/-- Paper: Remark 4.2.3.4, p. 165.
The pullback topology on the S-local tests is Hausdorff precisely when the quotient
map is injective. -/
theorem sLocalTheta_induced_t2_iff :
    @T2Space ℬₛ(S) (TopologicalSpace.induced (Kₛ(S)).mkQ inferInstance) ↔
      Injective (Kₛ(S)).mkQ := by
  let q : ℬₛ(S) → Θₛ(S) := (Kₛ(S)).mkQ
  let t : TopologicalSpace (Θₛ(S)) := inferInstance
  have ht : @T2Space (Θₛ(S)) t := sLocalAdelicThetaSpace_t2_iff_isClosed.mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : TopologicalSpace ℬₛ(S) := TopologicalSpace.induced q t
  let : TopologicalSpace (Θₛ(S)) := t
  let : T2Space (Θₛ(S)) := ht
  change T2Space ℬₛ(S) ↔ Injective q
  have hq : IsInducing q := ⟨rfl⟩
  exact ⟨fun h ↦ hq.injective, fun h ↦ T2Space.of_injective_continuous h hq.continuous⟩

/-- Paper: Remark 4.2.3.4, p. 165.
The pullback topology on the global tests is Hausdorff precisely when the quotient
map is injective. -/
theorem globalTheta_induced_t2_iff :
    @T2Space ℬ𝔽 (TopologicalSpace.induced (K𝔽).mkQ inferInstance) ↔ Injective (K𝔽).mkQ := by
  let q : ℬ𝔽 → Θ𝔽 := (K𝔽).mkQ
  let t : TopologicalSpace Θ𝔽 := inferInstance
  have ht : @T2Space Θ𝔽 t := globalAdelicThetaSpace_t2_iff_isClosed.mpr
    (adelicTheta_ker_isClosed (F := F))
  let : TopologicalSpace ℬ𝔽 := TopologicalSpace.induced q t
  let : TopologicalSpace Θ𝔽 := t
  let : T2Space Θ𝔽 := ht
  change T2Space ℬ𝔽 ↔ Injective q
  have hq : IsInducing q := ⟨rfl⟩
  exact ⟨fun h ↦ hq.injective, fun h ↦ T2Space.of_injective_continuous h hq.continuous⟩

local notation "unitAtₛ(" S ")" => sUnitEmbedding F S

/-- A quotient by a smaller submodule maps onto the quotient by a larger one, compatibly
with the quotient maps. -/
private theorem exists_quotient_to_quotient_of_le {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {V K : Submodule R M} (h : V ≤ K) :
    ∃ q : (M ⧸ V) →ₗ[R] (M ⧸ K), Surjective q ∧ q.comp V.mkQ = K.mkQ :=
  ⟨V.liftQ K.mkQ (by rwa [Submodule.ker_mkQ]),
    fun y ↦ by obtain ⟨x, rfl⟩ := K.mkQ_surjective y; exact ⟨V.mkQ x, rfl⟩,
    V.liftQ_mkQ _ _⟩

/-- S-local theta is invariant under translation by a diagonal S-unit. -/
private theorem sLocalAdelicTheta_translate_diag
    (u : ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ) (f : ℬₛ(S)) :
    sLocalAdelicTheta F S (schwartzBruhatUnitTranslate (R := SAdeleRing F S) (diagₛ(S) u) f) =
      sLocalAdelicTheta F S f := by
  refine ContinuousMap.ext fun g ↦ ?_
  change ∑' ξ : ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ,
      schwartzBruhatUnitTranslate (R := SAdeleRing F S) (diagₛ(S) u) f
        (Multiplicative.ofAdd (Units.val (unitAtₛ(S) ξ * g))) =
    ∑' ξ : ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ,
      f (Multiplicative.ofAdd (Units.val (unitAtₛ(S) ξ * g)))
  refine ((Equiv.mulLeft u).tsum_eq _).symm.trans (tsum_congr fun ξ ↦ ?_)
  rw [Equiv.coe_mulLeft, schwartzBruhatUnitTranslate_apply]
  refine congrArg (fun x : SAdeleRing F S ↦ f (Multiplicative.ofAdd x)) ?_
  exact congrArg Units.val (show (diagₛ(S) u)⁻¹ * (unitAtₛ(S) (u * ξ) * g) =
      unitAtₛ(S) ξ * g by
    rw [map_mul, mul_assoc]; exact inv_mul_cancel_left (diagₛ(S) u) _)

/-- The S-unit translation differences lie in the S-local theta kernel. -/
theorem sLocalThetaDifferenceSpan_le_ker : Vₛ(S) ≤ Kₛ(S) :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr fun p ↦ LinearMap.mem_ker.mpr
    (((sLocalAdelicTheta F S).map_sub _ _).trans
      (sub_eq_zero.mpr (sLocalAdelicTheta_translate_diag p.1 p.2).symm)))

/-- Global theta is invariant under translation by a principal idele. -/
private theorem adelicThetaLinearMap_translate_diag (u : Fˣ) (f : ℬ𝔽) :
    adelicThetaLinearMap F (schwartzBruhatUnitTranslate (R := 𝔸[F]) (diag𝔽 u) f) =
      adelicThetaLinearMap F f := by
  change adelicTheta (schwartzBruhatUnitTranslate (R := 𝔸[F]) (diag𝔽 u) f) = adelicTheta f
  refine ContinuousMap.ext fun c ↦ ?_
  induction c using QuotientGroup.induction_on with | H g => ?_
  refine (adelicTheta_mk _ g).trans (Eq.trans ?_ (adelicTheta_mk f g).symm)
  refine ((Equiv.mulLeft u).tsum_eq _).symm.trans (tsum_congr fun ξ ↦ ?_)
  rw [Equiv.coe_mulLeft, schwartzBruhatUnitTranslate_apply]
  refine congrArg (fun x : 𝔸[F] ↦ f (Multiplicative.ofAdd x)) ?_
  exact congrArg Units.val (show (diag𝔽 u)⁻¹ * (diag𝔽 (u * ξ) * g) = diag𝔽 ξ * g by
    rw [map_mul, mul_assoc, inv_mul_cancel_left])

/-- The principal translation differences lie in the global theta kernel. -/
theorem globalThetaDifferenceSpan_le_ker : V𝔽 ≤ K𝔽 :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr fun p ↦ LinearMap.mem_ker.mpr
    (((adelicThetaLinearMap F).map_sub _ _).trans
      (sub_eq_zero.mpr (adelicThetaLinearMap_translate_diag p.1 p.2).symm)))

/-- Paper: Remark 4.2.3.4, p. 165.
The algebraic S-unit coinvariants surject canonically onto the S-local theta quotient. -/
theorem exists_sLocalAlgebraicCoinvariants_to_theta (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let V := Vₛ(S)
    ∃ q : (ℬₛ(S) ⧸ V) →ₗ[ℂ] Θₛ(S),
      Surjective q ∧ q.comp V.mkQ = (Kₛ(S)).mkQ := by
  intro V
  exact exists_quotient_to_quotient_of_le (sLocalThetaDifferenceSpan_le_ker (S := S))

/-- Paper: Remark 4.2.3.4, p. 165.
The algebraic principal coinvariants surject canonically onto the global theta quotient. -/
theorem exists_globalAlgebraicCoinvariants_to_theta :
    let V : Submodule ℂ ℬ𝔽 := V𝔽
    ∃ q : (ℬ𝔽 ⧸ V) →ₗ[ℂ] Θ𝔽, Surjective q ∧ q.comp V.mkQ = (K𝔽).mkQ := by
  intro V
  have h := globalThetaDifferenceSpan_le_ker (F := F)
  exact exists_quotient_to_quotient_of_le h

section

/-- Tensoring a commutative group-algebra representation with the trivial module
imposes exactly the relations identifying a vector and its translates. -/
private theorem tensorTrivial_equiv_translationQuotient
    {Γ E : Type*} [CommGroup Γ] [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ Γ E) :
    let τ := Representation.trivial ℂ Γ ℂ
    let V := Submodule.span ℂ (Set.range (fun p : Γ × E ↦ p.2 - ρ p.1 p.2))
    ∃ e : TensorProduct (MonoidAlgebra ℂ Γ) ρ.asModule τ.asModule ≃ₗ[ℂ] (E ⧸ V),
      ∀ f, e (TensorProduct.tmul _ (ρ.asModuleEquiv.symm f) (τ.asModuleEquiv.symm 1)) =
        V.mkQ f := by
  intro τ V
  let R := MonoidAlgebra ℂ Γ
  let T := TensorProduct R ρ.asModule τ.asModule
  let t := TensorProduct.tmul R (M := ρ.asModule) (N := τ.asModule)
  let a := ρ.asModuleEquiv
  let b := τ.asModuleEquiv
  have hq (g : Γ) (x : E) : V.mkQ x = V.mkQ (ρ g x) :=
    (Submodule.Quotient.eq V).mpr (Submodule.subset_span ⟨(g, x), rfl⟩)
  let B : ρ.asModule →ₗ[ℂ] τ.asModule →ₗ[ℂ] (E ⧸ V) :=
    LinearMap.mk₂ ℂ (fun x z ↦ b z • V.mkQ (a x))
      (fun x y z ↦ by rw [map_add, map_add, smul_add])
      (fun c x z ↦ by rw [map_smul, map_smul, smul_comm])
      (fun x y z ↦ by rw [map_add, add_smul])
      (fun c x z ↦ by rw [map_smul, smul_eq_mul, mul_smul])
  have hB (x z) : B x z = b z • V.mkQ (a x) := rfl
  have hbal (r : R) (x : ρ.asModule) (z : τ.asModule) : B (r • x) z = B x (r • z) := by
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      have ha : a (MonoidAlgebra.of ℂ Γ g • x) = ρ g (a x) := by
        exact a.toEquiv.eq_symm_apply.mp (ρ.asModuleEquiv_symm_map_rho g (a x)).symm
      have hb : b (MonoidAlgebra.of ℂ Γ g • z) = b z := by
        exact b.toEquiv.eq_symm_apply.mp (τ.asModuleEquiv_symm_map_rho g (b z)).symm
      rw [hB, hB, ha, hb, ← hq]
    | add r s hr hs =>
      simp only [add_smul, map_add, LinearMap.add_apply, hr, hs]
    | smul c r hr =>
      rw [smul_assoc c r x, smul_assoc c r z, B.map_smul c (r • x),
        LinearMap.smul_apply, (B x).map_smul c (r • z), hr]
  let p₀ : T →+ (E ⧸ V) :=
    TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom) hbal
  have hp₀ (x z) : p₀ (t x z) = B x z := rfl
  let p : T →ₗ[ℂ] (E ⧸ V) :=
    { p₀ with
      map_smul' := fun c w ↦ by
        change p₀ (c • w) = c • p₀ w
        induction w using TensorProduct.inductionOn with
        | tmul x z =>
          change p₀ (c • t x z) = c • p₀ (t x z)
          rw [TensorProduct.smul_tmul', hp₀, hp₀, map_smul, LinearMap.smul_apply]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  have hp (x z) : p (t x z) = b z • V.mkQ (a x) := hB x z
  let i : E →ₗ[ℂ] T :=
    (((TensorProduct.mk R ρ.asModule τ.asModule).flip (b.symm 1)).restrictScalars ℂ).comp
      a.symm.toLinearMap
  have hi (x : E) : i x = t (a.symm x) (b.symm 1) := rfl
  have hVi : V ≤ i.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hi, hi]
    let z := b.symm 1
    have hz : MonoidAlgebra.of ℂ Γ g • z = z :=
      (τ.asModuleEquiv_symm_map_rho g (1 : ℂ)).symm
    change t (ρ.asModuleEquiv.symm x) z = t (ρ.asModuleEquiv.symm (ρ g x)) z
    rw [Representation.asModuleEquiv_symm_map_rho]
    exact (congrArg (t (a.symm x)) hz.symm).trans
      (TensorProduct.smul_tmul (MonoidAlgebra.of ℂ Γ g) (a.symm x) z).symm
  let j := V.liftQ i hVi
  have hj (x : E) : j (V.mkQ x) = i x := rfl
  have hl (w : T) : j (p w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul x z =>
      change j (p (t x z)) = t x z
      rw [hp, map_smul, hj, hi, a.symm_apply_apply, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one, b.symm_apply_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr (y : E ⧸ V) : p (j y) = y := by
    obtain ⟨f, rfl⟩ := V.mkQ_surjective y
    rw [hj, hi, hp, a.apply_symm_apply, b.apply_symm_apply, one_smul]
  exact ⟨LinearEquiv.ofLinearMap p j (LinearMap.ext hr) (LinearMap.ext hl),
    fun f ↦ by change p (t (a.symm f) (b.symm 1)) = _; rw [hp, a.apply_symm_apply,
      b.apply_symm_apply, one_smul]⟩

end

/-- Paper: Remark 4.2.3.4, p. 165.
Tensoring the S-unit translation module with the trivial module over the group
algebra sends a test tensored with one to its class modulo translation differences. -/
theorem sLocalTheta_tensorCoinvariants :
    let Γ := ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ
    let trivial := Representation.trivial ℂ Γ ℂ
    ∃ ρ : Representation ℂ Γ ℬₛ(S),
      (∀ a f, ρ a f = schwartzBruhatUnitTranslate (diagₛ(S) a) f) ∧
      ∃ e : TensorProduct (MonoidAlgebra ℂ Γ) ρ.asModule trivial.asModule ≃ₗ[ℂ] (ℬₛ(S) ⧸ Vₛ(S)),
        ∀ f, e (TensorProduct.tmul _ (ρ.asModuleEquiv.symm f) (trivial.asModuleEquiv.symm 1)) =
          (Vₛ(S)).mkQ f := by
  intro Γ trivial
  let ρ : Representation ℂ Γ ℬₛ(S) := (unitTranslateEnd (R := SAdeleRing F S)).comp (diagₛ(S))
  exact ⟨ρ, fun _ _ ↦ rfl, tensorTrivial_equiv_translationQuotient ρ⟩

/-- Paper: Remark 4.2.3.4, p. 165.
Tensoring the principal translation module with the trivial module over the group
algebra sends a test tensored with one to its class modulo translation differences. -/
theorem globalTheta_tensorCoinvariants :
    let trivial := Representation.trivial ℂ Fˣ ℂ
    ∃ ρ : Representation ℂ Fˣ ℬ𝔽,
      (∀ a f, ρ a f = schwartzBruhatUnitTranslate (diag𝔽 a) f) ∧
      ∃ e : TensorProduct (MonoidAlgebra ℂ Fˣ) ρ.asModule trivial.asModule ≃ₗ[ℂ] (ℬ𝔽 ⧸ V𝔽),
        ∀ f, e (TensorProduct.tmul _ (ρ.asModuleEquiv.symm f) (trivial.asModuleEquiv.symm 1)) =
          (V𝔽).mkQ f := by
  intro trivial
  let ρ : Representation ℂ Fˣ ℬ𝔽 := (unitTranslateEnd (R := 𝔸[F])).comp (diag𝔽)
  exact ⟨ρ, fun _ _ ↦ rfl, tensorTrivial_equiv_translationQuotient ρ⟩

private theorem sLocalBornologicalOfQuotient {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (K : Submodule ℂ E)
    (hE : ∀ p : Seminorm ℂ E,
      (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) → Continuous p)
    (p : Seminorm ℂ (E ⧸ K))
    (hp : ∀ B : Set (E ⧸ K), IsVonNBounded ℂ B → BddAbove (p '' B)) :
    Continuous p := by
  apply K.isQuotientMap_mkQL.continuous_iff.mpr
  refine hE (p.comp K.mkQ) ?_
  intro B hB
  change BddAbove ((fun x : E ↦ p (K.mkQL x)) '' B)
  simpa only [Set.image_image] using hp (K.mkQL '' B) (hB.image K.mkQL)

/-- Paper: Theorem 4.2.1.1(1), p. 155.
The S-local theta quotient is bornological. Every seminorm bounded on all of its
von Neumann bounded sets is continuous. -/
theorem sLocalTheta_bornological :
    ∀ p : Seminorm ℂ (Θₛ(S)),
      (∀ B : Set (Θₛ(S)), IsVonNBounded ℂ B → BddAbove (p '' B)) →
      Continuous p :=
  sLocalBornologicalOfQuotient (LinearMap.ker (sLocalAdelicTheta F S))
    (sAdeleSchwartz_bornological F S)

private theorem bornological_quotient {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (K : Submodule ℂ E)
    (hE : ∀ p : Seminorm ℂ E,
      (∀ B : Set E, IsVonNBounded ℂ B → BddAbove (p '' B)) → Continuous p)
    (p : Seminorm ℂ (E ⧸ K))
    (hp : ∀ B : Set (E ⧸ K), IsVonNBounded ℂ B → BddAbove (p '' B)) :
    Continuous p := by
  apply K.isQuotientMap_mkQL.continuous_iff.mpr
  refine hE (p.comp K.mkQ) ?_
  intro B hB
  change BddAbove ((fun x : E ↦ p (K.mkQL x)) '' B)
  simpa only [Set.image_image] using hp (K.mkQL '' B) (hB.image K.mkQL)

/-- Paper: Theorem 4.2.1.1(1), p. 155.
The global theta quotient is bornological. Every seminorm bounded on all of its
von Neumann bounded sets is continuous. -/
theorem globalTheta_bornological :
    ∀ p : Seminorm ℂ Θ𝔽, (∀ B : Set Θ𝔽, IsVonNBounded ℂ B → BddAbove (p '' B)) →
      Continuous p :=
  bornological_quotient (K𝔽) (adeleSchwartz_bornological (F := F))

section

/-- Appendix C's bounded lifting theorem applied to the Fréchet stages of the test space. -/
private theorem theta_bounded_iff_image_of_strictLF
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (K : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (hE : IsStrictLFSpace E) (hN : IsNuclearTVS.{0} E)
    (hQ : IsStrictLFSpace (E ⧸ K)) (hNQ : IsNuclearTVS.{0} (E ⧸ K))
    (B : Set (E ⧸ K)) :
    IsVonNBounded ℂ B ↔ ∃ A : Set E, IsVonNBounded ℂ A ∧ K.mkQ '' A = B := by
  let := hN.1
  let := hQ.1
  obtain ⟨_, V, hV, hF, hex, ht⟩ := hE
  let j (n : ℕ) := (V n).subtypeL.codRestrict (V (n + 1)) fun x ↦ hV n.le_succ x.property
  have hj (n : ℕ) : IsEmbedding (j n) :=
    IsEmbedding.of_comp (j n).continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hlim : IsInjectiveLCLimit j (fun n ↦ (V n).subtypeL) :=
    ⟨fun _ ↦ Subtype.val_injective, fun _ ↦ rfl,
      fun x ↦ (hex x).imp fun n hx ↦ ⟨⟨x, hx⟩, rfl⟩, ht⟩
  have hlift := (liftsBoundedSets_quotient_of_nuclear_strictLF hlim hj hF
    (fun n ↦ isNuclearTVS_submodule hN (V n)) K hK hQ hNQ).1
  refine ⟨fun hb ↦ (hasBoundedLift_iff_image K.mkQL B).mp (hlift B hb), ?_⟩
  rintro ⟨A, hA, rfl⟩
  exact hA.image K.mkQL

end

/-- Paper: Remark 4.2.3.4, p. 165.
The von Neumann bounded sets in the S-local quotient are exactly the images of
bounded sets of S-adelic tests. -/
theorem sLocalTheta_bounded_iff_image (B : Set Θₛ(S)) :
    IsVonNBounded ℂ B ↔ ∃ A : Set ℬₛ(S), IsVonNBounded ℂ A ∧ (Kₛ(S)).mkQ '' A = B := by
  exact theta_bounded_iff_image_of_strictLF (Kₛ(S)) sLocalAdelicTheta_ker_isClosed
    (sAdeleSchwartz_strictLF F S) (sAdeleSchwartz_nuclear F S)
    sLocalAdelicThetaSpace_strictLF sLocalAdelicThetaSpace_nuclear B

/-- Paper: Remark 4.2.3.4, p. 165.
The von Neumann bounded sets in the global quotient are exactly the images of
bounded sets of adelic tests. -/
theorem globalTheta_bounded_iff_image (B : Set Θ𝔽) :
    IsVonNBounded ℂ B ↔ ∃ A : Set ℬ𝔽, IsVonNBounded ℂ A ∧ (K𝔽).mkQ '' A = B := by
  exact theta_bounded_iff_image_of_strictLF (K𝔽) adelicTheta_ker_isClosed
    (adeleSchwartz_strictLF (F := F)).2 (adeleSchwartz_nuclear (F := F)).2
    globalAdelicThetaSpace_strictLF globalAdelicThetaSpace_nuclear B

end TranslationRelations

section IsotypicMellin

attribute [local instance] ideleClassGroupMeasurableSpaceSec2b normOneSIdeleQuotientMeasurableSpaceSec2b

section

/-- Undo Haar probability normalization and invert the integration variable in a
matrix coefficient of the average. -/
private theorem thetaProbabilityAverage_mass_eval
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    (μ : Measure G) [μ.IsInvInvariant] (hm : μ.real Set.univ ≠ 0)
    (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn ((μ Set.univ)⁻¹ • μ) Set.univ ρ ω P)
    (u : E) (φ : StrongDual ℂ E) (v : G → ℂ) (hv : ∀ g, φ (ρ g u) = v g⁻¹) :
    (μ.real Set.univ : ℂ) * φ (P u) = ∫ g, v g * (ω g : ℂ) ∂μ := by
  rw [compactActionAverage_dual_apply _ ρ ω P hP]
  simp_rw [hv]
  have hc : ((μ Set.univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv,
    measureReal_def, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  exact inv_character_integral μ ω v

end

/-- Paper: Proposition 4.2.3.2(1), p. 164.
As a global theta function the probability projection gives the homogeneous theta
function divided by the norm-one mass. -/
theorem globalHomogeneousTheta_eq_mass_smul_projector (ω : PontryaginDual C₁) (f : ℬ𝔽) :
    let θ := (K𝔽).liftQ (adelicThetaLinearMap F) le_rfl
    homogeneousAdelicThetaLinearMap F ω f =
      ((μ𝔽₁).real Set.univ : ℂ) • θ (P𝔽(ω) ((K𝔽).mkQ f)) := by
  intro θ
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ𝔽₁).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  apply ContinuousMap.ext
  intro a
  let φ := thetaQuotientEval (adelicThetaLinearMap F) a
    ((adelicTheta_eval_continuous (F := F) a).congr fun f ↦
      DFunLike.congr_fun (adelicThetaLinearMap_apply (F := F) f).symm a)
  have hφ (x : Θ𝔽) : φ x = θ x a := by
    obtain ⟨f, rfl⟩ := (K𝔽).mkQ_surjective x
    rfl
  rw [homogeneousAdelicThetaLinearMap_apply, ContinuousMap.smul_apply, smul_eq_mul, ← hφ]
  change (∫ g : C₁, adelicTheta f (g.val * a) * (ω g : ℂ) ∂μ𝔽₁) =
    ((μ𝔽₁).real Set.univ : ℂ) * φ (P𝔽(ω) ((K𝔽).mkQ f))
  symm
  exact thetaProbabilityAverage_mass_eval μ𝔽₁ (measureReal_univ_pos (μ := μ𝔽₁)).ne'
    ρ𝔽₁ ω (P𝔽(ω)) (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose_spec
    ((K𝔽).mkQ f) φ (fun g ↦ adelicTheta f (g.val * a)) (fun g ↦
      globalThetaAction_eval ρ𝔽 (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
        f a g.val _)

/-- Paper: Proposition 4.2.3.2(1), p. 164.
On S-idelic representatives the homogeneous theta function is the probability
projection multiplied by the S-local norm-one mass. -/
theorem sLocalHomogeneousTheta_eq_mass_smul_projector (χ : PontryaginDual (J₁(S)))
    (f : ℬₛ(S)) (a : (SAdeleRing F S)ˣ) :
    let θ := (Kₛ(S)).liftQ (sLocalAdelicTheta F S) le_rfl
    sLocalHomogeneousAdelicTheta F S χ f (QuotientGroup.mk a) =
      ((μₛ₁(S)).real Set.univ : ℂ) * θ (Pₛ(S, χ) ((Kₛ(S)).mkQ f)) a := by
  intro θ
  let : BorelSpace (J₁(S)) := ⟨rfl⟩
  let : CompactSpace (J₁(S)) := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : (μₛ₁(S)).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let φ := thetaQuotientEval (sLocalAdelicTheta F S) a (sLocalAdelicTheta_continuous_eval a)
  have hφ (x : Θₛ(S)) : φ x = θ x a := by
    obtain ⟨f, rfl⟩ := (Kₛ(S)).mkQ_surjective x
    rfl
  rw [sLocalHomogeneousAdelicTheta_apply, ← hφ]
  change (∫ g : J₁(S), sLocalAdelicThetaOnClasses F S f (QuotientGroup.mk a * g.val) *
    (χ g : ℂ) ∂μₛ₁(S)) = ((μₛ₁(S)).real Set.univ : ℂ) * φ (Pₛ(S, χ) ((Kₛ(S)).mkQ f))
  symm
  exact thetaProbabilityAverage_mass_eval (μₛ₁(S)) (measureReal_univ_pos (μ := μₛ₁(S))).ne'
    (ρₛ₁(S)) χ (Pₛ(S, χ))
    (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) χ).exists.choose_spec
    ((Kₛ(S)).mkQ f) φ (fun g ↦ sLocalAdelicThetaOnClasses F S f (QuotientGroup.mk a * g.val))
    (fun g ↦ sLocalThetaAction_eval (ρₛ(S))
      (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2 f a g.val _)

/-- A Pettis isotypic average multiplies by the Haar mass at any evaluation of a continuous
linear map into continuous functions on which the action is the character. -/
private theorem globalThetaMellin_isotypicAverage_eval {G E X : Type*} [Monoid G]
    [TopologicalSpace G] [MeasurableSpace G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [TopologicalSpace X] (M : Submodule ℂ C(X, ℂ)) (L : E →ₗ[ℂ] M) (hL : Continuous L) (x0 : X)
    (μ : Measure G) (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn μ Set.univ ρ ω P) (u : E)
    (hu : ∀ g, (L (ρ g u)).val x0 = (ω g : ℂ) * (L u).val x0) :
    (L (P u)).val x0 = (μ.real Set.univ : ℂ) * (L u).val x0 := by
  let φ : StrongDual ℂ E :=
    { toFun := fun y ↦ (L y).val x0
      map_add' := fun a b ↦ by simp
      map_smul' := fun a b ↦ by simp
      cont := (continuous_eval_const x0).comp (continuous_subtype_val.comp hL) }
  obtain ⟨_, he⟩ := hP u
  have h := LinearMap.congr_fun he φ
  change φ (P u) = ∫ g, φ (star (ω g : ℂ) • ρ g u) ∂(μ.restrict Set.univ) at h
  refine h.trans ?_
  have hg : ∀ g, φ (star (ω g : ℂ) • ρ g u) = φ u := fun g ↦ by
    rw [map_smul, smul_eq_mul]
    change star (ω g : ℂ) * (L (ρ g u)).val x0 = (L u).val x0
    rw [hu g, ← mul_assoc]
    have h1 : star (ω g : ℂ) * (ω g : ℂ) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
        Complex.ofReal_one]
    rw [h1, one_mul]
  simp only [hg, Measure.restrict_univ, integral_const]
  rfl

/-- A functional that scales translates of representatives by a character scales the
induced action on the quotient by the same character. -/
private theorem globalThetaMellin_isotypicAverage_translate {IG CG Q B : Type*} (q : B → Q)
    (hq : Surjective q) (π : IG → CG) (hπ : Surjective π) (ρ : CG → Q → Q) (T : IG → B → B)
    (hρ : ∀ g f, ρ (π g) (q f) = q (T g f)) (φ : Q → ℂ) (χ : CG → ℂ)
    (hT : ∀ g f, φ (q (T g f)) = χ (π g) * φ (q f)) (g : CG) (x : Q) :
    φ (ρ g x) = χ g * φ x := by
  obtain ⟨f, rfl⟩ := hq x
  obtain ⟨g, rfl⟩ := hπ g
  rw [hρ, hT]

/-- A map induced on a quotient by a continuous linear map is continuous. -/
private theorem globalThetaMellin_isotypicAverage_continuous {E Y : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (K : Submodule ℂ E) (L : E →ₗ[ℂ] Y) (h : K ≤ LinearMap.ker L) (hL : Continuous L) :
    Continuous (K.liftQ L h) :=
  K.isQuotientMap_mkQ.continuous_iff.mpr hL

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
variable (m : G →* ℝ≥0ˣ) (η : PontryaginDual m.ker)

local notation "component" => {c : QuasiCharacter G | ∀ g : m.ker, c g.val = (η g : ℂ)}

private theorem meromorphicComponentGerm_eq_smul_of_regular
    {chart : QuasiCharacter G → ℂ → QuasiCharacter G} {b : QuasiCharacter G → WithTop ℤ}
    {regular : {c | 0 ≤ b c} ∈ codiscrete (QuasiCharacter G)}
    (u v : meromorphicWithPoleBound chart b) (a : ℂ)
    (h : ∀ c : {c // 0 ≤ b c}, c.val ∈ component → u.val c = a * v.val c) :
    meromorphicComponentGerm m η (meromorphicWithPoleBoundInclusion chart b regular u).val =
      a • meromorphicComponentGerm m η (meromorphicWithPoleBoundInclusion chart b regular v).val := by
  apply Germ.coe_eq.mpr
  change {c | u.property.choose c = a * v.property.choose c} ∈
    Filter.map (Subtype.val : component → _) (codiscrete component)
  rw [map_subtypeVal_codiscrete]
  have hr : {c | 0 ≤ b c} ∈ codiscreteWithin component :=
    codiscreteWithin_mono (Set.subset_univ _) regular
  filter_upwards [hr, self_mem_codiscreteWithin component] with c hc hη
  exact (u.property.choose_spec.1 ⟨c, hc⟩).trans ((h ⟨c, hc⟩ hη).trans
    (congrArg (a * ·) (v.property.choose_spec.1 ⟨c, hc⟩).symm))

end

/-- Paper: Remark 4.2.3.5, p. 165.
On the matching component the global Mellin transform of the Tamagawa average equals
the Mellin transform of the original class times the norm-one Haar mass. -/
theorem globalThetaMellin_isotypicAverage_fullMass (ω : PontryaginDual C₁) (x : Θ𝔽) :
    meromorphicComponentGerm m𝔽 ω (globalThetaMellin (F := F) (A𝔽(ω) x)).val =
      ((μ𝔽₁).real Set.univ : ℂ) • meromorphicComponentGerm m𝔽 ω (globalThetaMellin (F := F) x).val := by
  refine meromorphicComponentGerm_eq_smul_of_regular m𝔽 ω (regular := globalIdelicOrderBound_regular_codiscrete)
    (globalThetaMellin_prev (A𝔽(ω) x)) (globalThetaMellin_prev x) _ ?_
  intro c hc
  exact globalThetaMellin_isotypicAverage_eval _ (globalThetaMellin_prev (F := F))
    (globalThetaMellin_isotypicAverage_continuous _ _
      (globalIdelicMellin_vanishes_on_theta_kernel_prev (F := F))
      (globalIdelicMellin_continuous (F := F))) c _ _ ω _
    (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose_spec x
    (fun g ↦ (globalThetaMellin_isotypicAverage_translate Submodule.Quotient.mk
      (Submodule.mkQ_surjective _) QuotientGroup.mk QuotientGroup.mk_surjective
      (fun g y ↦ (existsUnique_globalThetaAction (F := F)).exists.choose g y)
      schwartzBruhatUnitTranslate
      (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
      (fun y ↦ (globalThetaMellin_prev (F := F) y).val c) (fun g ↦ c.val g)
      (fun g f ↦ globalIdelicMellin_prev_unitTranslate g f c) g.val x).trans
      (congrArg (· * _) (hc g)))

section

open Classical in
/-- On a scalar functional transforming by `η`, probability averaging against `ω`
acts by the orthogonality coefficient of those characters. -/
private theorem thetaProbabilityAverage_character_eval
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    (μ : Measure G) [μ.IsMulLeftInvariant] (hm : μ.real Set.univ ≠ 0)
    (ρ : G →* (E →L[ℂ] E)) (ω η : PontryaginDual G) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn ((μ Set.univ)⁻¹ • μ) Set.univ ρ ω P)
    (u : E) (φ : StrongDual ℂ E) (hu : ∀ g, φ (ρ g u) = (η g : ℂ) * φ u) :
    φ (P u) = (if ω = η then 1 else 0 : ℂ) * φ u := by
  rw [compactActionAverage_dual_apply _ ρ ω P hP]
  simp_rw [hu, ← mul_assoc]
  rw [integral_smul_measure, integral_mul_const, integral_character_pair,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
  split_ifs
  · have hc : ((μ Set.univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    rw [measureReal_def, inv_mul_cancel₀ hc, one_mul]
  · rw [mul_zero, zero_mul]

end

open Classical in
/-- The meromorphic Mellin components of the probability average satisfy character orthogonality. -/
private theorem globalThetaMellin_isotypicAverage_component (ω η : PontryaginDual C₁) (x : Θ𝔽) :
    meromorphicComponentGerm m𝔽 η (globalThetaMellin (F := F) (P𝔽(ω) x)).val =
      (if ω = η then 1 else 0 : ℂ) • meromorphicComponentGerm m𝔽 η (globalThetaMellin (F := F) x).val := by
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ𝔽₁).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  refine meromorphicComponentGerm_eq_smul_of_regular m𝔽 η
    (regular := globalIdelicOrderBound_regular_codiscrete) (globalThetaMellin_prev (P𝔽(ω) x)) (globalThetaMellin_prev x) (if ω = η then 1 else 0) ?_
  intro c hc
  let L := globalThetaMellin_prev (F := F)
  have hL : Continuous L := globalThetaMellin_isotypicAverage_continuous _ _
      (globalIdelicMellin_vanishes_on_theta_kernel_prev (F := F))
      (globalIdelicMellin_continuous (F := F))
  let φ : StrongDual ℂ Θ𝔽 :=
    { toFun := fun y ↦ (L y).val c
      map_add' := fun a b ↦ by simp
      map_smul' := fun a b ↦ by simp
      cont := (continuous_eval_const c).comp (continuous_subtype_val.comp hL) }
  exact thetaProbabilityAverage_character_eval μ𝔽₁ (measureReal_univ_pos (μ := μ𝔽₁)).ne'
    ρ𝔽₁ ω η (P𝔽(ω)) (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose_spec x φ
    (fun g ↦ (globalThetaMellin_isotypicAverage_translate Submodule.Quotient.mk
      (Submodule.mkQ_surjective _) QuotientGroup.mk QuotientGroup.mk_surjective
      (fun g y ↦ (existsUnique_globalThetaAction (F := F)).exists.choose g y)
      schwartzBruhatUnitTranslate
      (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
      (fun y ↦ (globalThetaMellin_prev (F := F) y).val c) (fun g ↦ c.val g)
      (fun g f ↦ globalIdelicMellin_prev_unitTranslate g f c) g.val x).trans
      (congrArg (· * _) (hc g)))

/-- Paper: Remark 4.2.3.5, p. 165.
On the matching component the global probability projector preserves the meromorphic Mellin class. -/
theorem globalThetaMellin_isotypicAverage (ω : PontryaginDual C₁) (x : Θ𝔽) :
    meromorphicComponentGerm m𝔽 ω (globalThetaMellin (F := F) (P𝔽(ω) x)).val =
      meromorphicComponentGerm m𝔽 ω (globalThetaMellin (F := F) x).val := by
  simpa only [eq_self, ite_true, one_smul] using
    globalThetaMellin_isotypicAverage_component ω ω x

/-- Paper: Remark 4.2.3.5, p. 165.
On every other component the Mellin transform of the global probability projection vanishes. -/
theorem globalThetaMellin_isotypicAverage_of_not_mem (ω : PontryaginDual C₁) (x : Θ𝔽)
    (η : PontryaginDual C₁) (hη : η ≠ ω) :
    meromorphicComponentGerm m𝔽 η (globalThetaMellin (F := F) (P𝔽(ω) x)).val = 0 := by
  simpa only [ite_eq_right hη.symm, zero_smul] using
    globalThetaMellin_isotypicAverage_component ω η x

/-- Paper: Remark 4.2.3.5, p. 165.
On the matching S-local component the Mellin transform of the Tamagawa average equals
the Mellin transform of the original class times the S-local norm-one Haar mass. -/
theorem sLocalThetaMellin_isotypicAverage_fullMass (χ : PontryaginDual (J₁(S))) (x : Θₛ(S)) :
    meromorphicComponentGerm (mₛ(S)) χ (sLocalThetaMellin (F := F) (S := S) (Aₛ(S, χ) x)).val =
      ((μₛ₁(S)).real Set.univ : ℂ) •
        meromorphicComponentGerm (mₛ(S)) χ (sLocalThetaMellin (F := F) (S := S) x).val := by
  refine meromorphicComponentGerm_eq_smul_of_regular (mₛ(S)) χ (regular := sLocalIdelicOrderBound_regular_codiscrete)
    (sLocalThetaMellin_prev (Aₛ(S, χ) x)) (sLocalThetaMellin_prev x) _ ?_
  intro c hc
  exact globalThetaMellin_isotypicAverage_eval _ (sLocalThetaMellin_prev (F := F) (S := S))
    (globalThetaMellin_isotypicAverage_continuous _ _
      (sLocalIdelicMellin_vanishes_on_theta_kernel_prev (F := F) (S := S))
      (sLocalIdelicMellin_continuous_prev (F := F) (S := S))) c _ _ χ _
    (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) χ).exists.choose_spec x
    (fun g ↦ (globalThetaMellin_isotypicAverage_translate Submodule.Quotient.mk
      (Submodule.mkQ_surjective _) QuotientGroup.mk QuotientGroup.mk_surjective
      (fun g y ↦ (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose g y)
      schwartzBruhatUnitTranslate
      (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2
      (fun y ↦ (sLocalThetaMellin_prev (F := F) (S := S) y).val c) (fun g ↦ c.val g)
      (fun g f ↦ sLocalIdelicMellin_prev_unitTranslate g f c) g.val x).trans
      (congrArg (· * _) (hc g)))

open Classical in
/-- The meromorphic Mellin components of the probability average satisfy character orthogonality. -/
private theorem sLocalThetaMellin_isotypicAverage_component (χ η : PontryaginDual (J₁(S))) (x : Θₛ(S)) :
    meromorphicComponentGerm (mₛ(S)) η (sLocalThetaMellin (F := F) (S := S) (Pₛ(S, χ) x)).val =
      (if χ = η then 1 else 0 : ℂ) •
        meromorphicComponentGerm (mₛ(S)) η (sLocalThetaMellin (F := F) (S := S) x).val := by
  let : BorelSpace (J₁(S)) := ⟨rfl⟩
  let : CompactSpace (J₁(S)) := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : (μₛ₁(S)).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  refine meromorphicComponentGerm_eq_smul_of_regular (mₛ(S)) η
    (regular := sLocalIdelicOrderBound_regular_codiscrete) (sLocalThetaMellin_prev (Pₛ(S, χ) x)) (sLocalThetaMellin_prev x) (if χ = η then 1 else 0) ?_
  intro c hc
  let L := sLocalThetaMellin_prev (F := F) (S := S)
  have hL : Continuous L := globalThetaMellin_isotypicAverage_continuous _ _
      (sLocalIdelicMellin_vanishes_on_theta_kernel_prev (F := F) (S := S))
      (sLocalIdelicMellin_continuous_prev (F := F) (S := S))
  let φ : StrongDual ℂ Θₛ(S) :=
    { toFun := fun y ↦ (L y).val c
      map_add' := fun a b ↦ by simp
      map_smul' := fun a b ↦ by simp
      cont := (continuous_eval_const c).comp (continuous_subtype_val.comp hL) }
  exact thetaProbabilityAverage_character_eval (μₛ₁(S)) (measureReal_univ_pos (μ := (μₛ₁(S)))).ne'
    (ρₛ₁(S)) χ η (Pₛ(S, χ))
    (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) χ).exists.choose_spec x φ
    (fun g ↦ (globalThetaMellin_isotypicAverage_translate Submodule.Quotient.mk
      (Submodule.mkQ_surjective _) QuotientGroup.mk QuotientGroup.mk_surjective
      (fun g y ↦ (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose g y)
      schwartzBruhatUnitTranslate
      (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2
      (fun y ↦ (sLocalThetaMellin_prev (F := F) (S := S) y).val c) (fun g ↦ c.val g)
      (fun g f ↦ sLocalIdelicMellin_prev_unitTranslate g f c) g.val x).trans
      (congrArg (· * _) (hc g)))

/-- Paper: Remark 4.2.3.5, p. 165.
On the matching component the S-local probability projector preserves the meromorphic Mellin class. -/
theorem sLocalThetaMellin_isotypicAverage (χ : PontryaginDual (J₁(S))) (x : Θₛ(S)) :
    meromorphicComponentGerm (mₛ(S)) χ (sLocalThetaMellin (F := F) (S := S) (Pₛ(S, χ) x)).val =
      meromorphicComponentGerm (mₛ(S)) χ (sLocalThetaMellin (F := F) (S := S) x).val := by
  simpa only [eq_self, ite_true, one_smul] using
    sLocalThetaMellin_isotypicAverage_component χ χ x

/-- Paper: Remark 4.2.3.5, p. 165.
On every other component the Mellin transform of the S-local probability projection vanishes. -/
theorem sLocalThetaMellin_isotypicAverage_of_not_mem (χ : PontryaginDual (J₁(S))) (x : Θₛ(S))
    (η : PontryaginDual (J₁(S))) (hη : η ≠ χ) :
    meromorphicComponentGerm (mₛ(S)) η (sLocalThetaMellin (F := F) (S := S) (Pₛ(S, χ) x)).val = 0 := by
  simpa only [ite_eq_right hη.symm, zero_smul] using
    sLocalThetaMellin_isotypicAverage_component χ η x

end IsotypicMellin

section Fourier

/-- Testing a weighted continuous function against all characters recovers the function. -/
private theorem existsUnique_sLocalThetaFourier_weighted {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (θ : C(G, ℂ)) (w : QuasiCharacter G) (hi : Integrable (fun x ↦ θ x * w x) μ)
    (hz : ∀ χ : PontryaginDual G, ∫ x, θ x * w x * (χ x : ℂ) ∂μ = 0) : θ = 0 := by
  let ev (x : G) : PontryaginDual G →* Circle :=
    { toFun := fun χ ↦ χ x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hsep : Injective ev := fun _ _ h ↦
    pontryaginDual_pairing_separates.1 (funext (DFunLike.congr_fun h))
  have hae := ae_eq_zero_of_integral_mul_circle_eq_zero ev (fun χ ↦ χ.continuous) hsep hi hz
  have heq := Measure.eq_of_ae_eq hae (θ.continuous.mul w.continuous) continuous_const
  exact ContinuousMap.ext fun g ↦ (mul_eq_zero.mp (congrFun heq g)).resolve_right
    ((Group.isUnit g).map w).ne_zero

/-- Duality in a norm chart reflects the exponent in one. -/
private theorem existsUnique_sLocalThetaFourier_dual {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] (m : G →* ℝ≥0ˣ) (hm : Continuous m)
    (χ : PontryaginDual G) (s : ℂ) :
    let u : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    dualQuasiCharacter m hm (quasiCharacterNormTwist m hm (u.comp χ) s) =
      quasiCharacterNormTwist m hm (u.comp χ⁻¹) (1 - s) := by
  intro u
  ext1 g
  have hp : 0 < ((m g : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change (((m g : ℝ≥0) : ℝ) : ℂ) * (quasiCharacterNormTwist m hm (u.comp χ) s) g⁻¹ =
    ((χ⁻¹ g : Circle) : ℂ) * (((m g : ℝ≥0) : ℝ) : ℂ) ^ (1 - s)
  rw [map_inv]
  change _ * ((χ g : ℂ) * (((m g : ℝ≥0) : ℝ) : ℂ) ^ s)⁻¹ = (χ g : ℂ)⁻¹ * _
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hp.ne'), Complex.cpow_one, mul_inv_rev,
    div_eq_mul_inv]
  ring

/-- The double S-adelic Fourier transform is reflection, and minus one is an `S`-unit,
so it has the same theta function. -/
private theorem existsUnique_sLocalThetaFourier_inv (f : ℬₛ(S)) :
    sLocalAdelicTheta F S (sAdeleSchwartzFourier (sAdeleSchwartzFourier f)) =
      sLocalAdelicTheta F S f := by
  ext g
  have hneg : sLocalAdelicTheta F S f (-g) = sLocalAdelicTheta F S f g := by
    refine sLocalAdelicTheta_factorsThrough F S f ?_
    have hm1 : (QuotientGroup.mk (-1 : (SAdeleRing F S)ˣ) : Jₛ(S)) = 1 := by
      refine (sIdeleQuotient_mk_eq_one F S _).2 ⟨-1, ?_⟩
      apply Units.ext
      simp
    rw [show -g = (-1) * g by simp, QuotientGroup.mk_mul, hm1, one_mul]
  rw [← hneg]
  simp only [sLocalAdelicTheta_apply]
  refine tsum_congr fun ξ ↦ ?_
  rw [sLocal_fourier_inversion]
  simp [mul_neg]

/-- The S-adelic Fourier transform preserves the S-local theta kernel. At the center of
the critical strip the functional equation sends each weighted theta integral of the
transform to one of the double transform, which has the original theta function. -/
private theorem existsUnique_sLocalThetaFourier_ker (f : ℬₛ(S))
    (hf : sLocalAdelicTheta F S f = 0) :
    sLocalAdelicTheta F S (sAdeleSchwartzFourier f) = 0 := by
  let : MeasurableSpace (Jₛ(S)) := borel _
  let : BorelSpace (Jₛ(S)) := ⟨rfl⟩
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let μ := sLocalQuotientTamagawaMeasure F S
  have : μ.IsHaarMeasure := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  have : μ.Regular := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).2.1
  let u : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let chart (χ : PontryaginDual (Jₛ(S))) : QuasiCharacter (Jₛ(S)) :=
    quasiCharacterNormTwist (sIdeleQuotientNorm F S) (isProperMap_sIdeleQuotientNorm F S).continuous
      (u.comp χ) (1 / 2)
  have hpos (χ : PontryaginDual (Jₛ(S))) :
      ∃ (ψ : PontryaginDual (Jₛ(S))) (s : ℂ), 0 < s.re ∧ chart χ = quasiCharacterNormTwist
        (sIdeleQuotientNorm F S) (isProperMap_sIdeleQuotientNorm F S).continuous (u.comp ψ) s :=
    ⟨χ, 1 / 2, by norm_num, rfl⟩
  have hclasses (h : ℬₛ(S)) (hh : sLocalAdelicTheta F S h = 0) :
      sLocalAdelicThetaOnClasses F S h = 0 := by
    ext g
    induction g using QuotientGroup.induction_on with
    | H x => rw [sLocalAdelicThetaOnClasses_mk, hh]; rfl
  have hθff := hclasses _ ((existsUnique_sLocalThetaFourier_inv f).trans hf)
  have hθ : sLocalAdelicThetaOnClasses F S (sAdeleSchwartzFourier f) = 0 := by
    refine existsUnique_sLocalThetaFourier_weighted μ _ (chart 1)
      (sLocalThetaMellinIntegral_integrable _ _ (hpos 1)) fun χ ↦ ?_
    have hfe := sLocalIdelicZetaIntegral_functionalEquation (sAdeleSchwartzFourier f) χ (1 / 2)
      (by norm_num)
    dsimp only at hfe
    rw [existsUnique_sLocalThetaFourier_dual, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at hfe
    have hc : sLocalThetaMellinIntegral (sAdeleSchwartzFourier f) (chart χ) = 0 := by
      rw [sLocalThetaMellinIntegral_eq_zeta _ (hpos χ)]
      change sLocalIdelicZetaIntegral _ (quasiCharacterNormTwist _ _ (u.comp χ) (1 / 2)) = 0
      have h2 := sLocalThetaMellinIntegral_eq_zeta
        (sAdeleSchwartzFourier (sAdeleSchwartzFourier f)) (hpos χ⁻¹)
      rw [hfe]
      change _ * sLocalIdelicZetaIntegral _ (chart χ⁻¹) = 0
      rw [← h2]
      simp [sLocalThetaMellinIntegral, hθff]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans hc
    change sLocalAdelicThetaOnClasses F S _ g * (1 * _ ^ (1 / 2 : ℂ)) * (χ g : ℂ) =
      sLocalAdelicThetaOnClasses F S _ g * ((χ g : ℂ) * _ ^ (1 / 2 : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  ext g
  rw [← sLocalAdelicThetaOnClasses_mk, hθ]
  rfl

/-- Paper: Theorem 4.2.4.1(1), pp. 166–167.
S-adelic Fourier transform descends to a unique continuous linear involution
on the S-local theta quotient. -/
theorem existsUnique_sLocalThetaFourier :
    ∃! e : Θₛ(S) ≃L[ℂ] Θₛ(S),
      Involutive e ∧ ∀ f : ℬₛ(S),
        e ((Kₛ(S)).mkQ f) = (Kₛ(S)).mkQ (sAdeleSchwartzFourier (F := F) (S := S) f) := by
  obtain ⟨P, hP⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  have hK : Kₛ(S) ≤ (Kₛ(S)).comap P.toLinearMap := fun f hf ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hP]
    exact existsUnique_sLocalThetaFourier_ker f (LinearMap.mem_ker.mp hf)
  let E₀ : Θₛ(S) →ₗ[ℂ] Θₛ(S) := (Kₛ(S)).mapQ (Kₛ(S)) P.toLinearMap hK
  have hE₀ (f : ℬₛ(S)) : E₀ ((Kₛ(S)).mkQ f) = (Kₛ(S)).mkQ (sAdeleSchwartzFourier f) := by
    rw [← hP]
    rfl
  have hcont : Continuous E₀ := by
    refine (Kₛ(S)).isQuotientMap_mkQ.continuous_iff.mpr ?_
    have : (E₀ ∘ (Kₛ(S)).mkQ) = (Kₛ(S)).mkQ ∘ P :=
      funext fun f ↦ (hE₀ f).trans (by simp only [Function.comp_apply, hP])
    rw [this]
    exact (Kₛ(S)).isQuotientMap_mkQ.continuous.comp P.continuous
  let E : Θₛ(S) →L[ℂ] Θₛ(S) := ⟨E₀, hcont⟩
  have hEE (x : Θₛ(S)) : E (E x) = x := by
    obtain ⟨f, rfl⟩ := (Kₛ(S)).mkQ_surjective x
    change E₀ (E₀ _) = _
    rw [hE₀, hE₀]
    refine (sLocalAdelicThetaSpace_mk_eq_iff _ _).mpr (ContinuousMap.ext fun g ↦ ?_)
    induction g using QuotientGroup.induction_on with
    | H x =>
      rw [sLocalAdelicThetaOnClasses_mk, sLocalAdelicThetaOnClasses_mk,
        existsUnique_sLocalThetaFourier_inv]
  refine ⟨ContinuousLinearEquiv.equivOfInverse E E hEE hEE, ⟨hEE, hE₀⟩, ?_⟩
  rintro e' ⟨-, he'⟩
  ext x
  obtain ⟨f, rfl⟩ := (Kₛ(S)).mkQ_surjective x
  exact (he' f).trans (hE₀ f).symm


open scoped IsDedekindDomain.FiniteAdeleRing RestrictedProduct in
/-- The adelic Fourier transform is a continuous linear operator on the global tests. It is
linear because it is the Pontryagin-dual transform read through self-duality, and continuous
because it maps bounded sets to bounded sets. -/
private theorem existsUnique_globalThetaFourier_clm :
    ∃ P : ℬ𝔽 →L[ℂ] ℬ𝔽, ∀ f, P f = adeleSchwartzFourier f := by
  let : MeasurableSpace 𝔸[F] := borel _
  let G := Multiplicative 𝔸[F]
  let : MeasurableSpace G := borel G
  let μ : Measure G := additiveTamagawaMeasure F
  let (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (v.adicCompletion F) :=
    locallyCompactSpace_adicCompletion v
  let (v : HeightOneSpectrum (𝓞 F)) : CompactSpace (v.adicCompletionIntegers F) :=
    compactSpace_adicCompletionIntegers v
  let : Fact (∀ v : HeightOneSpectrum (𝓞 F),
      IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  let : LocallyCompactSpace G := by
    change LocallyCompactSpace (InfiniteAdeleRing F ×
      (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]))
    infer_instance
  let : T2Space G := by
    change T2Space (((v : InfinitePlace F) → v.Completion) ×
      (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]))
    infer_instance
  let : BorelSpace G := ⟨rfl⟩
  have hμ := (additiveTamagawaMeasure_existsUnique F).exists.choose_spec
  let : μ.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hμ.1.toIsFiniteMeasureOnCompacts
      toIsOpenPosMeasure := hμ.1.toIsOpenPosMeasure
      map_mul_left_eq_self := fun x ↦ hμ.1.map_add_left_eq_self x.toAdd }
  let : μ.Regular := hμ.2.1
  obtain ⟨e, he⟩ := additiveTamagawaMeasure_selfDual F
  obtain ⟨Fo, hFo⟩ := schwartzBruhat_fourier_equiv μ
  have hpt (f : ℬ𝔽) (y : G) : adeleSchwartzFourier f y = Fo f (e y) := by
    refine (tamagawaFourier_eq_lcaFourier _ _ _ _ (e y) (fun x ↦ ?_)).trans ((hFo f).2 _).symm
    rw [mul_comm x y.toAdd]
    exact he.1 y.toAdd x
  let L : ℬ𝔽 →ₗ[ℂ] ℬ𝔽 :=
    { toFun := adeleSchwartzFourier
      map_add' := fun f g ↦ Subtype.ext (funext fun y ↦ by
        change adeleSchwartzFourier (f + g) y =
          adeleSchwartzFourier f y + adeleSchwartzFourier g y
        rw [hpt, hpt, hpt, map_add]
        rfl)
      map_smul' := fun c f ↦ Subtype.ext (funext fun y ↦ by
        change adeleSchwartzFourier (c • f) y = c * adeleSchwartzFourier f y
        rw [hpt, hpt, map_smul]
        rfl) }
  exact ⟨⟨L, continuous_of_bornological_image schwartzBruhat_bornological L
    adeleSchwartzFourier_image_isVonNBounded⟩, fun _ ↦ rfl⟩

/-- There are idele classes of every norm `n + 1`. -/
private theorem existsUnique_globalThetaFourier_seq :
    ∃ g : ℕ → IdeleClassGroup (𝓞 F) F,
      ∀ n, ((ideleClassNorm F (g n) : ℝ≥0) : ℝ) = n + 1 := by
  refine ⟨fun n ↦ QuotientGroup.mk (canonicalIdeleNormSection F
    (Units.mk0 ((n : ℝ≥0) + 1) (Nat.cast_add_one_ne_zero n))), fun n ↦ ?_⟩
  change ((ideleNorm F (canonicalIdeleNormSection F _) : ℝ≥0) : ℝ) = _
  rw [canonicalIdeleNormSection_rightInverse F]
  simp

/-- Global theta decays faster than the inverse norm along classes of norm `n + 1`. -/
private theorem existsUnique_globalThetaFourier_tendsto (h : ℬ𝔽)
    (g : ℕ → IdeleClassGroup (𝓞 F) F) (hg : ∀ n, ((ideleClassNorm F (g n) : ℝ≥0) : ℝ) = n + 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) * adelicTheta h (g n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hdec⟩ := adelicTheta_decay_large h 2
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hb := hdec (g n) (by beta_reduce; rw [hg]; linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [hg] at hb
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [norm_mul, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc ((n : ℝ) + 1) * ‖adelicTheta h (g n)‖ ≤ ((n : ℝ) + 1) * (C * (((n : ℝ) + 1) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C / ((n : ℝ) + 1) := by field_simp
    _ ≤ C / n := div_le_div_of_nonneg_left hC.le hpos (by linarith)

/-- A constant whose multiples by `n + 1` converge is zero. -/
private theorem existsUnique_globalThetaFourier_const {z w : ℂ}
    (h : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) * z) atTop (𝓝 w)) : z = 0 := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using this
  have hz := h.mul hinv
  rw [mul_zero] at hz
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) hz
  field_simp [Nat.cast_add_one_ne_zero n]

/-- A test with vanishing theta function vanishes at zero, and so does its Fourier transform.
By Riemann–Roch the Fourier theta is `a / ‖g‖ - b` with `a`, `b` the two values at zero,
and theta decays at infinity. -/
private theorem existsUnique_globalThetaFourier_zero (f : ℬ𝔽) (hf : adelicTheta f = 0) :
    f (Multiplicative.ofAdd 0) = 0 ∧ adeleSchwartzFourier f (Multiplicative.ofAdd 0) = 0 := by
  obtain ⟨g, hg⟩ := existsUnique_globalThetaFourier_seq (F := F)
  set a := f (Multiplicative.ofAdd (0 : 𝔸[F]))
  set b := adeleSchwartzFourier f (Multiplicative.ofAdd (0 : 𝔸[F]))
  have hval (n : ℕ) :
      ((n : ℂ) + 1) * adelicTheta (adeleSchwartzFourier f) (g n) = a - ((n : ℂ) + 1) * b := by
    have h := adelicTheta_riemannRoch f (g n)⁻¹
    simp only [hf, ContinuousMap.zero_apply, inv_inv, map_inv, Units.val_inv_eq_inv_val,
      NNReal.coe_inv, hg, Complex.real_smul] at h
    push_cast at h
    linear_combination (-1 : ℂ) * h
  have ht := existsUnique_globalThetaFourier_tendsto (adeleSchwartzFourier f) g hg
  simp_rw [hval] at ht
  have hb : b = 0 := by
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) * (-b)) atTop (𝓝 (0 - a)) :=
      (ht.sub (tendsto_const_nhds (x := a))).congr fun n ↦ by ring
    exact neg_eq_zero.mp (existsUnique_globalThetaFourier_const h2)
  simp only [hb, mul_zero, sub_zero] at ht
  exact ⟨tendsto_nhds_unique tendsto_const_nhds ht, hb⟩

/-- The adelic Fourier transform preserves the global theta kernel. -/
private theorem existsUnique_globalThetaFourier_ker (f : ℬ𝔽) (hf : adelicTheta f = 0) :
    adelicTheta (adeleSchwartzFourier f) = 0 := by
  obtain ⟨h0, h1⟩ := existsUnique_globalThetaFourier_zero f hf
  ext g
  have h := adelicTheta_riemannRoch f g⁻¹
  have hn : ((ideleClassNorm F g⁻¹ : ℝ≥0) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (NNReal.coe_ne_zero.mpr (ideleClassNorm F g⁻¹).ne_zero)
  simp only [hf, ContinuousMap.zero_apply, inv_inv, h0, h1, smul_zero, add_zero,
    sub_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hn

/-- The double adelic Fourier transform has the same theta function. Riemann–Roch twice
shows the two theta functions differ by a constant, and both decay at infinity. -/
private theorem existsUnique_globalThetaFourier_inv (f : ℬ𝔽) :
    adelicTheta (adeleSchwartzFourier (adeleSchwartzFourier f)) = adelicTheta f := by
  set a := f (Multiplicative.ofAdd (0 : 𝔸[F]))
  set b := adeleSchwartzFourier f (Multiplicative.ofAdd (0 : 𝔸[F]))
  set c := adeleSchwartzFourier (adeleSchwartzFourier f) (Multiplicative.ofAdd (0 : 𝔸[F]))
  have hrr (g : IdeleClassGroup (𝓞 F) F) :
      adelicTheta f g = adelicTheta (adeleSchwartzFourier (adeleSchwartzFourier f)) g + c - a := by
    have h1 := adelicTheta_riemannRoch f g
    have h2 := adelicTheta_riemannRoch (adeleSchwartzFourier f) g⁻¹
    have hn : ((ideleClassNorm F g : ℝ≥0) : ℝ) ≠ 0 :=
      NNReal.coe_ne_zero.mpr (ideleClassNorm F g).ne_zero
    simp only [inv_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv,
      Complex.real_smul] at h1 h2
    rw [h1, h2]
    have hn' : (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    push_cast
    field_simp
    ring
  obtain ⟨g, hg⟩ := existsUnique_globalThetaFourier_seq (F := F)
  have hca : c - a = 0 := by
    refine existsUnique_globalThetaFourier_const (w := 0 - 0) ?_
    refine ((existsUnique_globalThetaFourier_tendsto f g hg).sub
      (existsUnique_globalThetaFourier_tendsto
        (adeleSchwartzFourier (adeleSchwartzFourier f)) g hg)).congr fun n ↦ ?_
    rw [hrr]
    ring
  ext g
  rw [hrr]
  linear_combination -hca

/-- Paper: Theorem 4.2.4.1(2), p. 166.
Adelic Fourier transform descends to a unique continuous linear involution
on the global theta quotient. -/
theorem existsUnique_globalThetaFourier :
    ∃! e : Θ𝔽 ≃L[ℂ] Θ𝔽,
      Involutive e ∧ ∀ f : ℬ𝔽,
        e ((K𝔽).mkQ f) = (K𝔽).mkQ (adeleSchwartzFourier (F := F) f) := by
  obtain ⟨P, hP⟩ := existsUnique_globalThetaFourier_clm (F := F)
  have hK : K𝔽 ≤ (K𝔽).comap P.toLinearMap := fun f hf ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hP]
    exact existsUnique_globalThetaFourier_ker f (LinearMap.mem_ker.mp hf)
  let E₀ : Θ𝔽 →ₗ[ℂ] Θ𝔽 := (K𝔽).mapQ K𝔽 P.toLinearMap hK
  have hE₀ (f : ℬ𝔽) : E₀ ((K𝔽).mkQ f) = (K𝔽).mkQ (adeleSchwartzFourier f) := by
    rw [← hP]
    rfl
  have hcont : Continuous E₀ := by
    refine (K𝔽).isQuotientMap_mkQ.continuous_iff.mpr ?_
    have : (E₀ ∘ (K𝔽).mkQ) = (K𝔽).mkQ ∘ P :=
      funext fun f ↦ (hE₀ f).trans (by simp only [Function.comp_apply, hP])
    rw [this]
    exact (K𝔽).isQuotientMap_mkQ.continuous.comp P.continuous
  let E : Θ𝔽 →L[ℂ] Θ𝔽 := ⟨E₀, hcont⟩
  have hEE (x : Θ𝔽) : E (E x) = x := by
    obtain ⟨f, rfl⟩ := (K𝔽).mkQ_surjective x
    change E₀ (E₀ _) = _
    rw [hE₀, hE₀]
    exact (globalAdelicThetaSpace_mk_eq_iff _ _).mpr (existsUnique_globalThetaFourier_inv f)
  refine ⟨ContinuousLinearEquiv.equivOfInverse E E hEE hEE, ⟨hEE, hE₀⟩, ?_⟩
  rintro e' ⟨-, he'⟩
  ext x
  obtain ⟨f, rfl⟩ := (K𝔽).mkQ_surjective x
  exact (he' f).trans (hE₀ f).symm


open Classical in
/-- Integrating a stage function times one factor at each new place separates over the
additive Tamagawa measure, without a pure-tensor hypothesis on the old stage function. -/
private theorem sLocalThetaFourier_transition_integral
    {D : Finset (HeightOneSpectrum (𝓞 F))} (hD : Disjoint S D)
    (g : SAdeleRing F S → ℂ) (k : (v : D) → v.val.adicCompletion F → ℂ) :
    (∫ z : SAdeleRing F (S ∪ D),
      g (z.1, fun v ↦ z.2 ⟨v.val, Finset.mem_union_left D v.property⟩) *
        ∏ v : D, k v (z.2 ⟨v.val, Finset.mem_union_right S v.property⟩)
        ∂sAdditiveTamagawaMeasure F (S ∪ D)) =
      (∫ z, g z ∂sAdditiveTamagawaMeasure F S) *
        ∏ v : D, ∫ x, k v x ∂finiteLocalAdditiveTamagawaMeasure F v.val := by
  classical
  let V := HeightOneSpectrum (𝓞 F)
  let K (v : V) := v.adicCompletion F
  let (v : V) : MeasurableSpace (K v) := borel (v.adicCompletion F)
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let μ (v : V) : Measure (K v) := finiteLocalAdditiveTamagawaMeasure F v
  let (v : V) : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
  let (v : V) : (finiteLocalAdditiveTamagawaMeasure F v).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v
  let (v : V) : SigmaFinite (μ v) :=
    inferInstanceAs (SigmaFinite (finiteLocalAdditiveTamagawaMeasure F v))
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar F w
  let μa := Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)
  let η (A : Finset V) := Measure.pi (fun v : A ↦ μ v.val)
  let e := MeasurableEquiv.piFinsetUnion K hD
  let E := MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl (InfiniteAdeleRing F)).prodCongr e)
  have hE : MeasurePreserving E ((μa.prod (η S)).prod (η D)) (μa.prod (η (S ∪ D))) :=
    ((MeasurePreserving.id μa).prod (measurePreserving_piFinsetUnion hD μ)).comp
      (measurePreserving_prodAssoc μa (η S) (η D))
  let H (z : SAdeleRing F (S ∪ D)) :=
    g (z.1, fun v ↦ z.2 ⟨v.val, Finset.mem_union_left D v.property⟩) *
      ∏ v : D, k v (z.2 ⟨v.val, Finset.mem_union_right S v.property⟩)
  change (∫ z, H z ∂μa.prod (η (S ∪ D))) = _
  refine (hE.integral_comp' H).symm.trans ?_
  have h (p : SAdeleRing F S × ((v : D) → K v.val)) :
      H (E p) = g p.1 * ∏ v : D, k v (p.2 v) := by
    change g (p.1.1, fun v ↦ Equiv.piFinsetUnion K hD (p.1.2, p.2) ⟨v.val, Finset.mem_union_left D v.property⟩) *
      ∏ v : D, k v (Equiv.piFinsetUnion K hD (p.1.2, p.2) ⟨v.val, Finset.mem_union_right S v.property⟩) = _
    simp only [Equiv.piFinsetUnion_left K hD (Subtype.property _),
      Equiv.piFinsetUnion_right K hD (Subtype.property _)]
    rfl
  simp_rw [h]
  exact (integral_prod_mul (μ := μa.prod (η S)) (ν := η D) g (fun x ↦ ∏ v : D, k v (x v))).trans
    (congrArg (_ * ·) (integral_fintype_prod_eq_prod k (μ := fun v : D ↦ μ v.val)))

open Classical in
/-- Extending to a disjoint union multiplies by the integer indicators on its second summand. -/
private theorem sLocalThetaFourier_transition_apply
    {D : Finset (HeightOneSpectrum (𝓞 F))} (hD : Disjoint S D)
    (f : ℬₛ(S)) (z : SAdeleRing F (S ∪ D)) :
    sAdeleSchwartzTransition F (Finset.subset_union_left (s₁ := S) (s₂ := D)) f
        (Multiplicative.ofAdd z) =
      f (Multiplicative.ofAdd (z.1, fun v : S ↦ z.2 ⟨v.val, Finset.mem_union_left D v.property⟩)) *
        ∏ v : D, (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)).indicator
          (fun _ ↦ (1 : ℂ)) (z.2 ⟨v.val, Finset.mem_union_right S v.property⟩) := by
  classical
  rw [sAdeleSchwartzTransition_apply]
  split_ifs with h
  · rw [Finset.prod_eq_one (fun v _ ↦ Set.indicator_of_mem
      (h ⟨v.val, Finset.mem_union_right S v.property⟩
        (fun hv ↦ Finset.disjoint_left.mp hD hv v.property)) _), mul_one]
  · push Not at h
    obtain ⟨v, hv, hz⟩ := h
    have hvD := (Finset.mem_union.mp v.property).resolve_left hv
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨v.val, hvD⟩ : D))
      (Set.indicator_of_notMem hz _), mul_zero]

open Classical in
/-- The Fourier integral for an enlarged test function factors into its stage transform
and the local transforms of the newly inserted integer indicators. -/
private theorem sLocalThetaFourier_transition_union
    {D : Finset (HeightOneSpectrum (𝓞 F))} (hD : Disjoint S D)
    (hgood : ∀ v ∈ D, ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) (f : ℬₛ(S)) :
    let i := sAdeleSchwartzTransition F (Finset.subset_union_left (s₁ := S) (s₂ := D))
    sAdeleSchwartzFourier (i f) = i (sAdeleSchwartzFourier f) := by
  classical
  intro i
  apply Subtype.ext
  funext y
  let p (z : SAdeleRing F (S ∪ D)) : SAdeleRing F S :=
    (z.1, fun v ↦ z.2 ⟨v.val, Finset.mem_union_left D v.property⟩)
  let j (v : D) : ↥(S ∪ D) := ⟨v.val, Finset.mem_union_right S v.property⟩
  let I (v : D) := (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)).indicator
    (fun _ ↦ (1 : ℂ))
  let C := (starRingEnd ℂ).toMonoidHom.comp Circle.coeHom
  let g (x : SAdeleRing F S) := f (Multiplicative.ofAdd x) * C (sAdeleStandardCharacter F S (x * p y.toAdd))
  let k (v : D) (x : v.val.adicCompletion F) :=
    I v x * C (finiteLocalStandardCharacter F v.val (x * y.toAdd.2 (j v)))
  have hψ (z : SAdeleRing F (S ∪ D)) : sAdeleStandardCharacter F (S ∪ D) (z * y.toAdd) =
      sAdeleStandardCharacter F S (p z * p y.toAdd) *
        ∏ v : D, finiteLocalStandardCharacter F v.val (z.2 (j v) * y.toAdd.2 (j v)) := by
    let b (v : ↥(S ∪ D)) := finiteLocalStandardCharacter F v.val (z.2 v * y.toAdd.2 v)
    change _ * (∏ v, b v) = (_ * _) * _
    rw [← (Equiv.Finset.union S D hD).prod_comp b, Fintype.prod_sum_type, ← mul_assoc]
    rfl
  have hInt (z : SAdeleRing F (S ∪ D)) :
      i f (Multiplicative.ofAdd z) * C (sAdeleStandardCharacter F (S ∪ D) (z * y.toAdd)) =
        g (p z) * ∏ v : D, k v (z.2 (j v)) := by
    rw [show i f (Multiplicative.ofAdd z) = _ from sLocalThetaFourier_transition_apply hD f z,
      hψ, map_mul, map_prod]
    simp only [g, k, Finset.prod_mul_distrib]
    ring
  have hfix (v : D) : (∫ x, k v x ∂finiteLocalAdditiveTamagawaMeasure F v.val) =
      I v (y.toAdd.2 (j v)) :=
    congrFun ((finiteLocalTamagawaFourier_fixes_integers_iff F v.val).mpr (hgood v.val v.property)) _
  change (∫ z, i f (Multiplicative.ofAdd z) * C (sAdeleStandardCharacter F (S ∪ D) (z * y.toAdd))
      ∂sAdditiveTamagawaMeasure F (S ∪ D)) = _
  simp_rw [hInt]
  exact (sLocalThetaFourier_transition_integral hD g k).trans
    ((congrArg (_ * ·) (Finset.prod_congr rfl fun v _ ↦ hfix v)).trans
      (sLocalThetaFourier_transition_apply hD (sAdeleSchwartzFourier f) y.toAdd).symm)

/-- Paper: Theorem 4.2.4.1(1), p. 166.
The S-local Fourier involutions commute with stage enlargement away from the different. -/
theorem sLocalThetaFourier_transition (hST : S ⊆ T)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 F),
      v ∈ T → v ∉ S → ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F))
    (x : Θₛ(S)) :
    let fourierS := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
    let fourierT := (existsUnique_sLocalThetaFourier (F := F) (S := T)).exists.choose
    let transition := sLocalThetaTransition (F := F) (S := S) (T := T) hST
    fourierT (transition x) = transition (fourierS x) := by
  classical
  intro fourierS fourierT transition
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    let P (A : Finset (HeightOneSpectrum (𝓞 F))) := ∀ h : S ⊆ A,
      let i := sAdeleSchwartzTransition F h
      sAdeleSchwartzFourier (i f) = i (sAdeleSchwartzFourier f)
    have hu : P (S ∪ (T \ S)) := fun _ ↦
      sLocalThetaFourier_transition_union Finset.disjoint_sdiff
        (fun v hv ↦ hgood v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2) f
    have hT : P T := (Finset.union_sdiff_of_subset hST) ▸ hu
    exact ((existsUnique_sLocalThetaFourier (F := F) (S := T)).exists.choose_spec.2
      (sAdeleSchwartzTransition F hST f)).trans
      ((congrArg (Kₛ(T)).mkQ (hT hST)).trans (congrArg transition
        ((existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose_spec.2 f).symm))

/-- Insertion into the adeles preserves evaluation at zero. -/
private theorem sAdeleSchwartzToGlobal_eval_zero (f : ℬₛ(S)) :
    sAdeleSchwartzToGlobal F S f (Multiplicative.ofAdd 0) = f (Multiplicative.ofAdd 0) := by
  classical
  rw [sAdeleSchwartzToGlobal_apply]
  have h : ∀ v ∉ S, ((0 : 𝔸[F]).2 v) ∈ v.adicCompletionIntegers F :=
    fun v _ ↦ (v.adicCompletionIntegers F).zero_mem
  rw [ite_eq_left h, map_zero]

/-- Value at zero on a finite stage is detected by the global theta quotient. -/
private theorem sLocalTheta_eval_zero_of_mkQ_eq {f g : ℬₛ(S)}
    (h : (Kₛ(S)).mkQ f = (Kₛ(S)).mkQ g) :
    f (Multiplicative.ofAdd 0) = g (Multiplicative.ofAdd 0) := by
  let i := sAdeleSchwartzToGlobal F S
  have hG : (K𝔽).mkQ (i f) = (K𝔽).mkQ (i g) := congrArg (sLocalThetaToGlobal F S) h
  have hd : i f - i g ∈ K𝔽 := (Submodule.Quotient.eq (K𝔽)).mp hG
  have hz := (existsUnique_globalThetaFourier_zero (i f - i g) (LinearMap.mem_ker.mp hd)).1
  change i f (Multiplicative.ofAdd 0) - i g (Multiplicative.ofAdd 0) = 0 at hz
  exact (sAdeleSchwartzToGlobal_eval_zero f).symm.trans
    ((sub_eq_zero.mp hz).trans (sAdeleSchwartzToGlobal_eval_zero g))

open Classical in
/-- The extra factor at zero under stage insertion is the product of the additive
integer-ring masses at the new places. -/
private theorem sLocalThetaFourier_transition_eval_zero
    {D : Finset (HeightOneSpectrum (𝓞 F))} (hD : Disjoint S D) (f : ℬₛ(S)) :
    sAdeleSchwartzFourier (sAdeleSchwartzTransition F
      (Finset.subset_union_left (s₁ := S) (s₂ := D)) f) (Multiplicative.ofAdd 0) =
    sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) *
      ∏ v : D, ((finiteLocalAdditiveTamagawaMeasure F v.val
        (v.val.adicCompletionIntegers F)).toReal : ℂ) := by
  classical
  rw [sAdeleSchwartzFourier_apply_zero, sAdeleSchwartzFourier_apply_zero]
  let I (v : D) : v.val.adicCompletion F → ℂ :=
    (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)).indicator (fun _ ↦ 1)
  refine (integral_congr_ae (ae_of_all _ (sLocalThetaFourier_transition_apply hD f))).trans ?_
  refine (sLocalThetaFourier_transition_integral hD (fun x ↦ f (Multiplicative.ofAdd x)) I).trans ?_
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  let : MeasurableSpace (v.val.adicCompletion F) := borel _
  let : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  change (∫ x, (v.val.adicCompletionIntegers F : Set _).indicator (fun _ ↦ (1 : ℂ)) x
    ∂finiteLocalAdditiveTamagawaMeasure F v.val) = _
  have hO : MeasurableSet (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)) :=
    (Valued.isOpen_valuationSubring _).measurableSet
  simpa only [Complex.real_smul, mul_one, measureReal_def] using
    integral_indicator_const (μ := finiteLocalAdditiveTamagawaMeasure F v.val) (1 : ℂ) hO

/-- A finite stage has a test whose Fourier transform is nonzero at the origin. -/
private theorem sLocalThetaFourier_exists_eval_zero_ne_zero :
    ∃ f : ℬₛ(S), sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) ≠ 0 := by
  let G := Multiplicative (SAdeleRing F S)
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace
    (InfiniteAdeleRing F × FinitePlaceProduct F S))
  let : T2Space G := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  obtain ⟨h, hh, _⟩ := schwartzBruhat_exists_separating_function
    (Multiplicative.ofAdd (0 : SAdeleRing F S)) (Multiplicative.ofAdd 0)
  refine ⟨sAdeleSchwartzFourier h, ?_⟩
  rw [sLocal_fourier_inversion, neg_zero]
  exact hh

/-- Insertion between finite stages preserves the value at zero. -/
private theorem sAdeleSchwartzTransition_eval_zero (hST : S ⊆ T) (f : ℬₛ(S)) :
    sAdeleSchwartzTransition F hST f (Multiplicative.ofAdd 0) = f (Multiplicative.ofAdd 0) := by
  classical
  rw [sAdeleSchwartzTransition_apply]
  have h : ∀ v : T, v.val ∉ S → ((0 : SAdeleRing F T).2 v) ∈ v.val.adicCompletionIntegers F :=
    fun v _ ↦ (v.val.adicCompletionIntegers F).zero_mem
  rw [ite_eq_left h]
  rfl

open Classical in
/-- Agreement of the inserted Fourier tests as theta classes forces the product
of the new additive masses to be one. -/
private theorem sLocalThetaFourier_transition_mass_eq_one (hST : S ⊆ T) (f : ℬₛ(S))
    (hf : sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) ≠ 0)
    (h : (Kₛ(T)).mkQ (sAdeleSchwartzFourier (sAdeleSchwartzTransition F hST f)) =
      (Kₛ(T)).mkQ (sAdeleSchwartzTransition F hST (sAdeleSchwartzFourier f))) :
    ∏ v : ↥(T \ S), (finiteLocalAdditiveTamagawaMeasure F v.val
      (v.val.adicCompletionIntegers F)).toReal = 1 := by
  let D := T \ S
  let c (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
    (finiteLocalAdditiveTamagawaMeasure F v (v.adicCompletionIntegers F)).toReal
  let P (A : Finset (HeightOneSpectrum (𝓞 F))) := ∀ e : S ⊆ A,
    sAdeleSchwartzFourier (sAdeleSchwartzTransition F e f) (Multiplicative.ofAdd 0) =
      sAdeleSchwartzFourier f (Multiplicative.ofAdd 0) * ∏ v : D, (c v.val : ℂ)
  have hP : P (S ∪ D) := fun _ ↦ sLocalThetaFourier_transition_eval_zero Finset.disjoint_sdiff f
  have hPT : P T := (Finset.union_sdiff_of_subset hST) ▸ hP
  have hz := sLocalTheta_eval_zero_of_mkQ_eq h
  rw [hPT hST, sAdeleSchwartzTransition_eval_zero] at hz
  have hone := mul_left_cancel₀ hf (hz.trans (mul_one _).symm)
  apply Complex.ofReal_injective
  push_cast
  exact hone

/-- The additive mass of the integer ring is positive, and is strictly below one
when the place divides the different. -/
private theorem finiteLocalAdditiveTamagawaMeasure_integer_mass_bounds
    (v : HeightOneSpectrum (𝓞 F)) :
    let c : ℝ := (finiteLocalAdditiveTamagawaMeasure F v (v.adicCompletionIntegers F)).toReal
    0 < c ∧ c ≤ 1 ∧ (v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → c < 1) := by
  let q : ℝ := v.asIdeal.absNorm
  let d := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hpos : 0 < Real.sqrt (q ^ d) := Real.sqrt_pos.mpr (pow_pos (zero_lt_one.trans hq) _)
  have hmass : (finiteLocalAdditiveTamagawaMeasure F v (v.adicCompletionIntegers F)).toReal =
      (Real.sqrt (q ^ d))⁻¹ := by
    simp only [finiteLocalAdditiveTamagawaMeasure_integers, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), q, d]
  dsimp only
  rw [hmass]
  refine ⟨inv_pos.mpr hpos, (inv_le_one₀ hpos).mpr (Real.one_le_sqrt.mpr (one_le_pow₀ hq.le)), ?_⟩
  intro hv
  rw [inv_lt_one₀ hpos, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one
    (one_lt_pow₀ hq (multiplicity_pos_of_dvd hv
      (Ideal.finiteMultiplicity v.isPrime.ne_top differentIdeal_ne_bot)).ne')

/-- Paper: Theorem 4.2.4.1(1), p. 166.
If ordinary insertion intertwines the Fourier involutions on every theta class,
then each newly added finite place is unramified over the rationals. -/
theorem sLocalThetaFourier_unramified_of_transition (hST : S ⊆ T)
    (hcomm : ∀ x : Θₛ(S),
      let i := sLocalThetaTransition (F := F) hST
      (existsUnique_sLocalThetaFourier (F := F) (S := T)).exists.choose (i x) =
        i ((existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose x)) :
    ∀ v : HeightOneSpectrum (𝓞 F), v ∈ T → v ∉ S → ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
  classical
  obtain ⟨f, hf⟩ := sLocalThetaFourier_exists_eval_zero_ne_zero (F := F) (S := S)
  have hcommf : (Kₛ(T)).mkQ (sAdeleSchwartzFourier (sAdeleSchwartzTransition F hST f)) =
      (Kₛ(T)).mkQ (sAdeleSchwartzTransition F hST (sAdeleSchwartzFourier f)) := by
    have heS := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose_spec.2 f
    have heT := (existsUnique_sLocalThetaFourier (F := F) (S := T)).exists.choose_spec.2
      (sAdeleSchwartzTransition F hST f)
    exact heT.symm.trans ((hcomm ((Kₛ(S)).mkQ f)).trans
      (congrArg (sLocalThetaTransition (F := F) hST) heS))
  have hmass := sLocalThetaFourier_transition_mass_eq_one hST f hf hcommf
  let D := T \ S
  let c (w : D) := (finiteLocalAdditiveTamagawaMeasure F w.val
    (w.val.adicCompletionIntegers F)).toReal
  intro v hvT hvS hv
  have hc : (∏ w : D, c w) < 1 := by
    simpa only [Finset.prod_const_one] using Finset.prod_lt_prod₀
      (s := (Finset.univ : Finset D)) (f := c) (g := fun _ ↦ (1 : ℝ))
      (fun w _ ↦ (finiteLocalAdditiveTamagawaMeasure_integer_mass_bounds w.val).1)
      (fun w _ ↦ (finiteLocalAdditiveTamagawaMeasure_integer_mass_bounds w.val).2.1)
      ⟨⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvS⟩⟩, Finset.mem_univ _,
        (finiteLocalAdditiveTamagawaMeasure_integer_mass_bounds v).2.2 hv⟩
  exact hc.ne hmass

/-- Paper: (4.2.4.4), p. 166.
The local and global Fourier involutions commute with insertion once S contains
every place dividing the different. -/
theorem sLocalThetaFourier_toGlobal
    (hgood : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S)
    (x : Θₛ(S)) :
    let fourierS := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
    let fourier := (existsUnique_globalThetaFourier (F := F)).exists.choose
    fourier (sLocalThetaToGlobal F S x) = sLocalThetaToGlobal F S (fourierS x) := by
  intro fourierS fourier
  induction x using Submodule.Quotient.induction_on with | _ f => ?_
  have hS := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose_spec.2 f
  have hF := (existsUnique_globalThetaFourier (F := F)).exists.choose_spec.2
    (sAdeleSchwartzToGlobal F S f)
  calc
    _ = (K𝔽).mkQ (adeleSchwartzFourier (sAdeleSchwartzToGlobal F S f)) := hF
    _ = (K𝔽).mkQ (sAdeleSchwartzToGlobal F S (sAdeleSchwartzFourier f)) :=
      congrArg (K𝔽).mkQ
        (adeleSchwartzFourier_sAdeleSchwartzToGlobal_of_different F S hgood f (sAdeleSchwartzFourier f) rfl)
    _ = _ := (congrArg (sLocalThetaToGlobal F S) hS).symm

section

local instance sLocalThetaFourier_mem_isotype_measurableSpace :
    MeasurableSpace (SAdeleRing F S) := by
  letI (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  letI (v : S) : MeasurableSpace (v.val.adicCompletion F) := borel _
  exact inferInstanceAs (MeasurableSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))

/-- Paper: Theorem 4.2.4.1(1), p. 166.
Multiplication by a norm-one S-idele preserves additive Tamagawa measure.
This isolates the change of variables needed to exchange character isotypes:
the product of the local additive Haar scaling factors is the S-idele norm. -/
private theorem sLocalThetaFourier_mem_isotype_measurePreserving (u : (SAdeleRing F S)ˣ)
    (hu : sIdeleNorm F S u = 1) :
    MeasurePreserving (fun z : SAdeleRing F S ↦ u.val * z)
      (sAdditiveTamagawaMeasure F S) (sAdditiveTamagawaMeasure F S) := by
  classical
  let := sAdeleRing_borelSpace (F := F) (S := S)
  letI : MeasurableSpace 𝔸[F] := borel _
  letI : BorelSpace 𝔸[F] := ⟨rfl⟩
  let μ := additiveTamagawaMeasure F
  letI : μ.IsAddHaarMeasure := (additiveTamagawaMeasure_existsUnique F).exists.choose_spec.1
  let g := sIdeleInsertion F S u
  have hgn : ideleNorm F g = 1 := (ideleNorm_sIdeleInsertion F S u).trans hu
  have hg : MeasurePreserving (fun a : 𝔸[F] ↦ g.val * a) μ μ := by
    refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply (show Measurable (fun a : 𝔸[F] ↦ g.val * a) from
      (continuous_const.mul continuous_id).measurable) hB]
    have hpre : (fun a : 𝔸[F] ↦ g.val * a) ⁻¹' B =
        (fun a : 𝔸[F] ↦ g⁻¹.val * a) '' B := by
      ext a
      constructor
      · intro ha
        refine ⟨g.val * a, ha, ?_⟩
        exact Units.inv_mul_cancel_left g a
      · rintro ⟨b, hb, rfl⟩
        change g.val * (g⁻¹.val * b) ∈ B
        simpa only [Units.mul_inv_cancel_left] using hb
    rw [hpre, adeleHaar_mul_image F μ g⁻¹ B hB]
    simp [map_inv, hgn]
  let U : Set 𝔸[F] := integralAdelesOutside F S
  have hi := sIdeleInsertion_apply F S u
  have hpre : (fun a : 𝔸[F] ↦ g.val * a) ⁻¹' U = U := by
    ext a
    change g.val * a ∈ integralAdelesOutside F S ↔ a ∈ integralAdelesOutside F S
    simp only [integralAdelesOutside, Subring.mem_iInf, Subring.mem_comap]
    change (∀ v, v ∉ S → g.val.2 v * a.2 v ∈ v.adicCompletionIntegers F) ↔
      ∀ v, v ∉ S → a.2 v ∈ v.adicCompletionIntegers F
    constructor <;> intro h v hv
    · simpa only [g, hi.2.2 v hv, one_mul] using h v hv
    · simpa only [g, hi.2.2 v hv, one_mul] using h v hv
  have hgU := hg.restrict_preimage_emb (measurableEmbedding_const_smul g) U
  rw [hpre] at hgU
  obtain ⟨c, hc, _, hp, _⟩ := sAdeleProjection_dual_masses F S
  have hproj : adeleProjection F S g.val = u.val := by
    apply Prod.ext
    · exact hi.1
    · funext v
      exact hi.2.1 v
  have hcomm : Semiconj (adeleProjection F S) (fun a : 𝔸[F] ↦ g.val * a)
      (fun z : SAdeleRing F S ↦ u.val * z) := by
    intro a
    rw [map_mul, hproj]
  have hs := hp.of_semiconj hgU hcomm (continuous_const.mul continuous_id).measurable
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hs.smul_measure c⁻¹

private theorem sLocalThetaFourier_mem_isotype_unitTranslate (u : (SAdeleRing F S)ˣ)
    (hu : sIdeleNorm F S u = 1) (f : ℬₛ(S)) :
    sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f) =
      schwartzBruhatUnitTranslate u⁻¹ (sAdeleSchwartzFourier f) := by
  let := sAdeleRing_borelSpace (F := F) (S := S)
  apply Subtype.ext
  funext y
  change (∫ z : SAdeleRing F S, f (Multiplicative.ofAdd (u⁻¹.val * z)) *
    star (sAdeleStandardCharacter F S (z * y.toAdd) : ℂ)
    ∂sAdditiveTamagawaMeasure F S) =
    ∫ z : SAdeleRing F S, f (Multiplicative.ofAdd z) *
      star (sAdeleStandardCharacter F S (z * (u.val * y.toAdd)) : ℂ)
      ∂sAdditiveTamagawaMeasure F S
  have h := (sLocalThetaFourier_mem_isotype_measurePreserving u hu).integral_comp
    (measurableEmbedding_const_smul u)
    (fun z : SAdeleRing F S ↦ f (Multiplicative.ofAdd (u⁻¹.val * z)) *
      star (sAdeleStandardCharacter F S (z * y.toAdd) : ℂ))
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  rw [Units.inv_mul_cancel_left]
  have hm : (u.val * z) * y.toAdd = z * (u.val * y.toAdd) := by ring
  rw [hm]

end

section

private theorem sLocalThetaFourier_mem_isotype_descend
    {A E : Type*} (q : A → E) (hq : Surjective q)
    (e r r' : E → E) (f t t' : A → A)
    (he : ∀ a, e (q a) = q (f a))
    (hr : ∀ a, r (q a) = q (t a))
    (hr' : ∀ a, r' (q a) = q (t' a))
    (hft : ∀ a, f (t a) = t' (f a)) (x : E) : e (r x) = r' (e x) := by
  obtain ⟨a, rfl⟩ := hq x
  rw [hr, he, he, hr', hft]

private theorem sLocalThetaFourier_mem_isotype_of_intertwining
    {G E : Type*} [CommGroup G] [TopologicalSpace G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (ρ : G →* (E →L[ℂ] E)) (e : E ≃L[ℂ] E) (he : Involutive e)
    (hρ : ∀ (g : G) (x : E), e (ρ g x) = ρ g⁻¹ (e x))
    (χ : PontryaginDual G) (x : E) :
    e x ∈ actionIsotype ρ χ⁻¹ ↔ x ∈ actionIsotype ρ χ := by
  have forward (ω : PontryaginDual G) (y : E) (hy : y ∈ actionIsotype ρ ω) :
      e y ∈ actionIsotype ρ ω⁻¹ := by
    rw [mem_actionIsotype] at hy ⊢
    intro g
    rw [← inv_inv g, ← hρ, hy, map_smul]
    simp only [map_inv, inv_inv]
    change (↑(ω g) : ℂ)⁻¹ • e y = (↑((ω g)⁻¹) : ℂ) • e y
    rw [Circle.coe_inv]
  constructor
  · intro hx
    simpa only [he x, inv_inv] using forward χ⁻¹ (e x) hx
  · exact forward χ x

end

private theorem sLocalThetaFourier_mem_isotype_unit_intertwines
    (u : (SAdeleRing F S)ˣ) (hu : sIdeleNorm F S u = 1) (y : Θₛ(S)) :
    let fourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
    fourier (ρₛ(S) (QuotientGroup.mk u) y) =
      ρₛ(S) (QuotientGroup.mk u⁻¹) (fourier y) := by
  let fourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
  have hf := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose_spec
  have ha := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2
  exact sLocalThetaFourier_mem_isotype_descend
    (A := ℬₛ(S)) (E := Θₛ(S)) (Kₛ(S)).mkQ (Kₛ(S)).mkQ_surjective
    fourier (ρₛ(S) (QuotientGroup.mk u)) (ρₛ(S) (QuotientGroup.mk u⁻¹))
    sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u) (schwartzBruhatUnitTranslate u⁻¹)
    hf.2 (ha u) (ha u⁻¹) (sLocalThetaFourier_mem_isotype_unitTranslate u hu) y

private theorem sLocalThetaFourier_mem_isotype_intertwines
    (g : J₁(S)) (y : Θₛ(S)) :
    let fourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
    fourier (ρₛ(S) g.val y) = ρₛ(S) g.val⁻¹ (fourier y) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective g.val
  have hn : sIdeleNorm F S u = 1 :=
    (sIdeleQuotientNorm_mk F S u).symm.trans ((congrArg (mₛ(S)) hu).trans g.property)
  have h := sLocalThetaFourier_mem_isotype_unit_intertwines u hn y
  simpa only [QuotientGroup.mk_inv, hu] using h

/-- Paper: Theorem 4.2.4.1(1), p. 166.
S-local Fourier transform exchanges each norm-one isotype with its conjugate. -/
theorem sLocalThetaFourier_mem_isotype (χ : PontryaginDual (J₁(S))) (x : Θₛ(S)) :
    let fourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
    fourier x ∈ Eₛω(S, χ⁻¹) ↔ x ∈ Eₛω(S, χ) := by
  let fourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
  exact sLocalThetaFourier_mem_isotype_of_intertwining
    (G := J₁(S)) (E := Θₛ(S)) (ρₛ₁(S)) fourier
    (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose_spec.1
    (sLocalThetaFourier_mem_isotype_intertwines (F := F) (S := S)) χ x

/-- Norm-one dilations preserve additive Tamagawa measure, so Fourier transform
intertwines translation by such an idele with translation by its inverse. -/
private theorem globalThetaFourier_mem_isotype_translate (g : IdeleGroup (𝓞 F) F)
    (hg : ideleNorm F g = 1) (f : ℬ𝔽) :
    adeleSchwartzFourier (schwartzBruhatUnitTranslate g f) =
      schwartzBruhatUnitTranslate g⁻¹ (adeleSchwartzFourier f) := by
  let : MeasurableSpace 𝔸[F] := borel _
  let : BorelSpace 𝔸[F] := ⟨rfl⟩
  let μ := additiveTamagawaMeasure F
  let : μ.IsAddHaarMeasure := (additiveTamagawaMeasure_existsUnique F).exists.choose_spec.1
  let d := Homeomorph.smul (α := 𝔸[F]) g⁻¹
  have hd : MeasurePreserving d μ μ := by
    refine ⟨d.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply d.continuous.measurable hs]
    change μ ((fun x : 𝔸[F] ↦ g⁻¹ • x) ⁻¹' s) = μ s
    rw [Set.preimage_smul_inv]
    change μ ((fun a : 𝔸[F] ↦ g.val * a) '' s) = μ s
    simpa only [hg, Units.val_one, ENNReal.coe_one, one_mul] using adeleHaar_mul_image F μ g s hs
  apply Subtype.ext
  funext y
  let k (z : 𝔸[F]) := f (Multiplicative.ofAdd z) *
    star (adeleStandardCharacter F (z * (g.val * y.toAdd)) : ℂ)
  refine Eq.trans ?_ (hd.integral_comp d.toMeasurableEquiv.measurableEmbedding k)
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  change _ * star (adeleStandardCharacter F (z * y.toAdd) : ℂ) =
    _ * star (adeleStandardCharacter F ((g⁻¹.val * z) * (g.val * y.toAdd)) : ℂ)
  rw [mul_mul_mul_comm, show g⁻¹.val * g.val = (1 : 𝔸[F]) from g.inv_val, one_mul]
  rfl

/-- On theta classes, norm-one translation therefore passes through the Fourier
involution as inverse translation. -/
private theorem globalThetaFourier_mem_isotype_intertwine (g : C₁) (x : Θ𝔽) :
    let e := (existsUnique_globalThetaFourier (F := F)).exists.choose
    e (ρ𝔽₁ g x) = ρ𝔽₁ g⁻¹ (e x) := by
  intro e
  obtain ⟨a, ha⟩ := g
  induction a using QuotientGroup.induction_on with | H u => ?_
  induction x using Submodule.Quotient.induction_on with | _ f => ?_
  have hρ := (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
  have he := (existsUnique_globalThetaFourier (F := F)).exists.choose_spec.2
  calc
    _ = e ((K𝔽).mkQ (schwartzBruhatUnitTranslate u f)) := congrArg e (hρ u f)
    _ = (K𝔽).mkQ (adeleSchwartzFourier (schwartzBruhatUnitTranslate u f)) := he _
    _ = (K𝔽).mkQ (schwartzBruhatUnitTranslate u⁻¹ (adeleSchwartzFourier f)) :=
      congrArg (K𝔽).mkQ (globalThetaFourier_mem_isotype_translate u ha f)
    _ = ρ𝔽 (QuotientGroup.mk u⁻¹) ((K𝔽).mkQ (adeleSchwartzFourier f)) := (hρ u⁻¹ _).symm
    _ = _ := congrArg (ρ𝔽 (QuotientGroup.mk u⁻¹)) (he f).symm

/-- An invertible linear intertwiner for an action and the inverse action
exchanges the eigenspaces for a character and its inverse. -/
private theorem globalThetaFourier_mem_isotype_of_intertwine {G E : Type*}
    [CommGroup G] [TopologicalSpace G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (ρ : G →* (E →L[ℂ] E)) (e : E ≃L[ℂ] E)
    (he : ∀ g x, e (ρ g x) = ρ g⁻¹ (e x)) (ω : PontryaginDual G) (x : E) :
    e x ∈ actionIsotype ρ ω⁻¹ ↔ x ∈ actionIsotype ρ ω := by
  rw [mem_actionIsotype, mem_actionIsotype]
  have hχ (g : G) : ω⁻¹ g = ω g⁻¹ := (map_inv ω g).symm
  constructor
  · intro h g
    apply e.injective
    rw [he, h, hχ, inv_inv, map_smul]
  · intro h g
    calc
      ρ g (e x) = e (ρ g⁻¹ x) := by simpa only [inv_inv] using (he g⁻¹ x).symm
      _ = _ := by rw [h, hχ, map_smul]

/-- Paper: Theorem 4.2.4.1(2), p. 166.
Global Fourier transform exchanges each norm-one isotype with its conjugate. -/
theorem globalThetaFourier_mem_isotype (ω : PontryaginDual C₁) (x : Θ𝔽) :
    let fourier := (existsUnique_globalThetaFourier (F := F)).exists.choose
    fourier x ∈ E𝔽ω(ω⁻¹) ↔ x ∈ E𝔽ω(ω) := by
  exact globalThetaFourier_mem_isotype_of_intertwine ρ𝔽₁ _
    globalThetaFourier_mem_isotype_intertwine ω x

section

/-- An involution intertwining the inverse action carries the closed relation
span for a character to that for its inverse and descends to the character quotients. -/
private theorem thetaFourier_homogeneous_equiv
    {B E G : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [CommGroup G] [TopologicalSpace G]
    (ρ : G →* (E →L[ℂ] E)) (Fourier : E ≃L[ℂ] E) (hF : Involutive Fourier)
    (hρ : ∀ g x, Fourier (ρ g x) = ρ g⁻¹ (Fourier x))
    (H : PontryaginDual G → Submodule ℂ B) (q : B → E) (fft : B → B)
    (hq : ∀ f, Fourier (q f) = q (fft f))
    (he : ∀ ω : PontryaginDual G,
      let D := (Submodule.span ℂ (Set.range (fun p : G × E ↦
        p.2 - star (ω p.1 : ℂ) • ρ p.1 p.2))).topologicalClosure
      ∃ e : (B ⧸ H ω) ≃L[ℂ] (E ⧸ D), ∀ f, e ((H ω).mkQ f) = D.mkQ (q f))
    (ω : PontryaginDual G) :
    ∃ e : (B ⧸ H ω) ≃L[ℂ] (B ⧸ H ω⁻¹),
      ∀ f, e ((H ω).mkQ f) = (H ω⁻¹).mkQ (fft f) := by
  let r (η : PontryaginDual G) (p : G × E) :=
    p.2 - star (η p.1 : ℂ) • ρ p.1 p.2
  let D (η : PontryaginDual G) := (Submodule.span ℂ (Set.range (r η))).topologicalClosure
  have hinv (η : PontryaginDual G) : D η ≤ (D η⁻¹).comap Fourier.toLinearMap := by
    refine (Submodule.span ℂ (Set.range (r η))).topologicalClosure_minimal ?_
      ((Submodule.span ℂ (Set.range (r η⁻¹))).isClosed_topologicalClosure.preimage
        Fourier.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩
    change Fourier (r η (g, x)) ∈ (Submodule.span ℂ (Set.range (r η⁻¹))).topologicalClosure
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(g⁻¹, Fourier x), ?_⟩
    have hg : η⁻¹ g⁻¹ = η g := by
      change (η g⁻¹)⁻¹ = η g
      rw [map_inv, inv_inv]
    change Fourier x - star (η⁻¹ g⁻¹ : ℂ) • ρ g⁻¹ (Fourier x) =
      Fourier (x - star (η g : ℂ) • ρ g x)
    rw [map_sub, map_smul, hρ, hg]
  let desc (A C : Submodule ℂ E) (h : A ≤ C.comap Fourier.toLinearMap) : (E ⧸ A) →L[ℂ] (E ⧸ C) :=
    ⟨A.mapQ C Fourier.toLinearMap h, A.isQuotientMap_mkQ.continuous_iff.mpr
      (C.mkQL.continuous.comp Fourier.continuous)⟩
  let forward := desc (D ω) (D ω⁻¹) (hinv ω)
  let backward := desc (D ω⁻¹) (D ω) (by simpa only [inv_inv] using hinv ω⁻¹)
  have hleft : LeftInverse backward forward := by
    intro y
    obtain ⟨x, rfl⟩ := (D ω).mkQ_surjective y
    exact congrArg (D ω).mkQ (hF x)
  have hright : RightInverse backward forward := by
    intro y
    obtain ⟨x, rfl⟩ := (D ω⁻¹).mkQ_surjective y
    exact congrArg (D ω⁻¹).mkQ (hF x)
  let FQ := ContinuousLinearEquiv.equivOfInverse forward backward hleft hright
  obtain ⟨e, e_spec⟩ := he ω
  obtain ⟨e', e'_spec⟩ := he ω⁻¹
  refine ⟨e.trans (FQ.trans e'.symm), fun f ↦ e'.injective ?_⟩
  change e' (e'.symm (FQ (e ((H ω).mkQ f)))) = e' ((H ω⁻¹).mkQ (fft f))
  rw [e'.apply_symm_apply, e_spec, e'_spec]
  exact congrArg (D ω⁻¹).mkQ (hq f)

end

/-- Paper: Theorem 4.2.4.1(2), p. 166.
For a chosen global extension unramified outside S, insertion on character
quotients intertwines Fourier descent whenever the full insertion square commutes.
Both Fourier maps are specified on test representatives. -/
theorem sLocalHomogeneousThetaFourier_toGlobal {ω : PontryaginDual C₁}
    (hω : NormOneCharacterUnramifiedOutside (F := F) ω S)
    (hcomm : ∀ x : Θₛ(S),
      (existsUnique_globalThetaFourier (F := F)).exists.choose (sLocalThetaToGlobal F S x) =
        sLocalThetaToGlobal F S ((existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose x)) :
    ∃ hbar : NormOneCharacterUnramifiedOutside (F := F) ω⁻¹ S,
      let χ := sLocalNormOneCharacter S ω hω
      let χbar := sLocalNormOneCharacter S ω⁻¹ hbar
      ∃ (eS : Θₛω(S, χ) ≃L[ℂ] Θₛω(S, χbar)) (e : Θ𝔽ω(ω) ≃L[ℂ] Θ𝔽ω(ω⁻¹)),
        χbar = χ⁻¹ ∧
        (∀ f : ℬₛ(S), eS ((Kₛω(S, χ)).mkQ f) = (Kₛω(S, χbar)).mkQ (sAdeleSchwartzFourier f)) ∧
        (∀ f : ℬ𝔽, e ((K𝔽ω(ω)).mkQ f) = (K𝔽ω(ω⁻¹)).mkQ (adeleSchwartzFourier f)) ∧
        ∀ x, e (sLocalHomogeneousThetaToGlobal hω x) =
          sLocalHomogeneousThetaToGlobal hbar (eS x) := by
  let χ := sLocalNormOneCharacter S ω hω
  have hχ := ((normOneCharacterUnramifiedOutside_iff (F := F) (S := S) ω).mp hω).exists.choose_spec
  have hinv (u : (integralAdelesOutside F S)ˣ) (x : C₁) (y : J₁(S))
      (hx : x.val = QuotientGroup.mk (integralIdeleInsertion F S u))
      (hy : y.val = QuotientGroup.mk (Units.map (adeleProjection F S).toMonoidHom
        (integralIdeleInsertion F S u))) : χ⁻¹ y = ω⁻¹ x :=
    congrArg Inv.inv (hχ u x y hx hy)
  have hdesc := (normOneCharacterUnramifiedOutside_iff (F := F) (S := S) ω).mp hω
  have hbar : NormOneCharacterUnramifiedOutside (F := F) ω⁻¹ S := by
    apply (normOneCharacterUnramifiedOutside_iff (F := F) (S := S) ω⁻¹).mpr
    refine ⟨χ⁻¹, hinv, fun ψ hψ ↦ inv_injective ?_⟩
    rw [inv_inv]
    refine hdesc.unique (fun u x y hx hy ↦ ?_) hχ
    have h := congrArg Inv.inv (hψ u x y hx hy)
    change ψ⁻¹ y = (ω x)⁻¹⁻¹ at h
    rwa [inv_inv] at h
  let χbar := sLocalNormOneCharacter S ω⁻¹ hbar
  have hχbar : χbar = χ⁻¹ := by
    have hd := (normOneCharacterUnramifiedOutside_iff (F := F) (S := S) ω⁻¹).mp hbar
    exact hd.unique hd.exists.choose_spec hinv
  let FS := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
  let FF := (existsUnique_globalThetaFourier (F := F)).exists.choose
  have hFS := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose_spec
  have hFF := (existsUnique_globalThetaFourier (F := F)).exists.choose_spec
  have hlocal : ∃ eS : Θₛω(S, χ) ≃L[ℂ] Θₛω(S, χbar),
      ∀ f, eS ((Kₛω(S, χ)).mkQ f) = (Kₛω(S, χbar)).mkQ (sAdeleSchwartzFourier f) := by
    rw [hχbar]
    exact thetaFourier_homogeneous_equiv (ρₛ₁(S)) FS hFS.1
      (sLocalThetaFourier_mem_isotype_intertwines (F := F) (S := S))
      (fun η ↦ Kₛω(S, η)) (Kₛ(S)).mkQ sAdeleSchwartzFourier hFS.2
      (sLocalHomogeneousThetaSpace_equiv_coinvariants (F := F) (S := S)) χ
  obtain ⟨eS, heS⟩ := hlocal
  obtain ⟨e, he⟩ := thetaFourier_homogeneous_equiv ρ𝔽₁ FF hFF.1
    globalThetaFourier_mem_isotype_intertwine (fun η ↦ K𝔽ω(η)) (K𝔽).mkQ adeleSchwartzFourier
    hFF.2 (globalHomogeneousThetaSpace_equiv_coinvariants (F := F)) ω
  refine ⟨hbar, eS, e, hχbar, heS, he, ?_⟩
  intro x
  obtain ⟨f, rfl⟩ := (Kₛω(S, χ)).mkQ_surjective x
  change e (sLocalHomogeneousThetaToGlobal hω ((Kₛω(S, χ)).mkQ f)) =
    sLocalHomogeneousThetaToGlobal hbar (eS ((Kₛω(S, χ)).mkQ f))
  rw [sLocalHomogeneousThetaToGlobal_mk, he, heS, sLocalHomogeneousThetaToGlobal_mk]
  have h : (K𝔽).mkQ (adeleSchwartzFourier (sAdeleSchwartzToGlobal F S f)) =
      (K𝔽).mkQ (sAdeleSchwartzToGlobal F S (sAdeleSchwartzFourier f)) :=
    (hFF.2 _).symm.trans ((hcomm _).trans (congrArg (sLocalThetaToGlobal F S) (hFS.2 f)))
  exact (Submodule.Quotient.eq (K𝔽ω(ω⁻¹))).mpr
    (exists_globalThetaToHomogeneousProduct_le ω⁻¹ ((Submodule.Quotient.eq (K𝔽)).mp h))

/-- Paper: Theorem 4.2.4.1(2), p. 167.
On global theta functions Fourier descent acts by weighted inversion with two
continuous zero-orbit terms, evaluation of a representative and of its Fourier transform. -/
theorem globalThetaFourier_weightedInversion :
    let θ := (K𝔽).liftQ (adelicThetaLinearMap F) le_rfl
    let fourier := (existsUnique_globalThetaFourier (F := F)).exists.choose
    ∃ ev evFourier : Θ𝔽 →L[ℂ] ℂ,
      (∀ f : ℬ𝔽, ev ((K𝔽).mkQ f) = f (Multiplicative.ofAdd 0) ∧
        evFourier ((K𝔽).mkQ f) = adeleSchwartzFourier f (Multiplicative.ofAdd 0)) ∧
      ∀ (x : Θ𝔽) (g : C𝔽), θ (fourier x) g =
        (((m𝔽 g).val : ℝ)⁻¹ : ℝ) • (θ x g⁻¹ + ev x) - evFourier x := by
  intro θ fourier
  let z := Multiplicative.ofAdd (0 : 𝔸[F])
  let ε : ℬ𝔽 →ₗ[ℂ] ℂ := (LinearMap.proj z).comp (schwartzBruhatSubmodule _).subtype
  have hε : Continuous ε := by
    apply continuous_of_continuousAt_zero ε
    change Tendsto ε (𝓝 0) (𝓝 (ε 0))
    rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hc : Continuous (fun f : ℬ𝔽 ↦ ‖ε f‖) :=
      schwartzBruhat_evalNorm_continuous z
    simpa only [map_zero, norm_zero] using hc.tendsto (0 : ℬ𝔽)
  have hK : K𝔽 ≤ ε.ker := fun f hf ↦
    (existsUnique_globalThetaFourier_zero f (LinearMap.mem_ker.mp hf)).1
  let ev : Θ𝔽 →L[ℂ] ℂ :=
    ⟨(K𝔽).liftQ ε hK, (K𝔽).isQuotientMap_mkQ.continuous_iff.mpr hε⟩
  let evFourier := ev.comp fourier.toContinuousLinearMap
  have hev (f : ℬ𝔽) : ev ((K𝔽).mkQ f) = f z := rfl
  have hfourier (f : ℬ𝔽) : fourier ((K𝔽).mkQ f) =
      (K𝔽).mkQ (adeleSchwartzFourier f) :=
    (existsUnique_globalThetaFourier (F := F)).exists.choose_spec.2 f
  have hevF (f : ℬ𝔽) : evFourier ((K𝔽).mkQ f) = adeleSchwartzFourier f z :=
    (congrArg ev (hfourier f)).trans (hev _)
  refine ⟨ev, evFourier, fun f ↦ ⟨hev f, hevF f⟩, ?_⟩
  intro x g
  obtain ⟨f, rfl⟩ := (K𝔽).mkQ_surjective x
  rw [hfourier, hev, hevF]
  change adelicTheta (adeleSchwartzFourier f) g =
    (((m𝔽 g).val : ℝ)⁻¹ : ℝ) • (adelicTheta f g⁻¹ + f z) - adeleSchwartzFourier f z
  have h := adelicTheta_riemannRoch f g⁻¹
  simp only [inv_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv] at h
  let a : ℝ := (m𝔽 g).val
  have ha : a ≠ 0 := NNReal.coe_ne_zero.mpr (m𝔽 g).ne_zero
  have hrr : adelicTheta f g⁻¹ + f z =
      a • (adelicTheta (adeleSchwartzFourier f) g + adeleSchwartzFourier f z) := by
    rw [h, smul_add]
    exact sub_add_cancel _ _
  rw [hrr, inv_smul_smul₀ ha]
  exact (add_sub_cancel_right _ _).symm

end Fourier

end RiemannMasullo
