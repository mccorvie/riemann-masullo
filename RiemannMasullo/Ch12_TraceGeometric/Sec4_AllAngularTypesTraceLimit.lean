module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalTraceLimitUnconditional
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularTrace
public import RiemannMasullo.AppA_AlgebraicNT.Sec1
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AllAngularTypesDefects
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularBandCompression
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularKernelDecomposition
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularTraceSplitting
import RiemannMasullo.Ch12_TraceGeometric.Sec4_NormalAngularDecomposition
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ConcreteCofinalAnnularFamily
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusOrbit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_RadialOrbitLiftIndependence
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup

/-!
# Theorem 12.4.1.1 for tests with infinitely many angular types

Row C3 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354).

Theorem 12.4.1.1 (p. 514) assumes that the ring of S-integers has trivial Picard group and that
`S` contains the places of `F` ramified over `ℚ`. The proof of Theorem 12.5.1.1 (p. 520) chooses
such an `S`. All its further conditions concern the places outside `S`, so it may enlarge `S`.
Every finite set of finite places is contained in one with both properties
(`exists_finset_superset_pic_subsingleton_and_ramified`).

The main theorem is
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_allTypes`. Its proof
works with the normal angular lifts `v ω` of the pieces `Q(ω, Φ)` of the test
(`exists_sLocalTrace_normalAngularLifts_of_lift`). The compression of the operator `C_f` of the
whole lift to the full band of type `ω` is that of the operator of `v ω`
(`starProjection_comp_sLocalTraceOrbitKernelOperator_eq_angularPiece`). Its trace is the raw
diagonal of `v ω` plus a defect at most `Bd ω · g(p)`
(`exists_summable_sLocalTrace_typeTrace_sub_rawDiagonal_eventually_le`). The raw diagonals sum
to that of `f` (`hasSum_integral_sLocalTrace_rawDiagonal_of_profiles`), which tends to the sharp
sum. When the compression of `C_f` to the closed sum of all the full bands is nuclear, its trace
is the sum of the traces on the bands
(`hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_of_hasSum`). The full and polar-free bands
agree for every nontrivial type (`hasSum_hilbertTrace_compress_sLocalInvariantPWSobolev_of_hasSum`),
so the polar term comes from the trivial piece alone
(`exists_sLocalTrace_trivialPiece_polarTraceDifference_tendsto`).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology
  InnerProductSpace

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)

/-- Paper: Theorem 12.5.1.1, proof, p. 520. Every finite set `S₀` of finite places is contained
in a finite set `S` of finite places whose ring of S-integers has trivial Picard group and which
contains every finite place ramified over `ℚ` (every prime dividing the different). These are
the hypotheses of Theorem 12.4.1.1 on p. 514. The primes dividing the different are finitely
many, and adding finitely many primes kills the Picard group (`picard_uniformization`). -/
theorem exists_finset_superset_pic_subsingleton_and_ramified (S₀ : Finset V) :
    ∃ S : Finset V, S₀ ⊆ S ∧ Subsingleton (CommRing.Pic ((S : Set V).integer F)) ∧
      ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S := by
  classical
  have hfin : {v : V | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
    Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  obtain ⟨S, hS, hPic⟩ := (picard_uniformization F (S₀ ∪ hfin.toFinset)).1
  refine ⟨S, Finset.union_subset_left hS, hPic, fun v hv ↦ hS (Finset.mem_union_right _ ?_)⟩
  rw [Set.Finite.mem_toFinset]
  exact Ideal.dvd_iff_le.mpr hv

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "P(" s ")" => ((ν(s) : Measure J).prod ν(s))
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "orbitOrder" =>
  (2 * (((∑ w : InfinitePlace F, InfinitePlace.mult w) + Fintype.card S) + 1) : ℕ)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "𝒯" => BruhatCompactSupport I
local notation "piece(" o "," Ψ ")" =>
  bruhatCompactAngularProjection (continuousSIdeleQuotientNorm F S)
    (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) o Ψ

/-! ### The traces on the bands of all the angular types -/

section Bands

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

/-- Paper: Theorem 12.4.1.1, Step III, p. 519. Let `C_f` be a bounded operator of `W(s)` and,
for every angular type `ω`, `C ω` a nuclear operator with `P_ω C_f = P_ω C ω` for the projection
`P_ω` to the full band of type `ω` and radius `B`. If the traces of the compressions of the
`C ω` to their bands sum to `T`, then `T` is the trace of the compression of `C_f` to the closed
sum of all the full bands, whenever that compression is nuclear.
Reconstruction: the paper treats one angular type at a time. This is the passage from the types
to the whole band when the compression is known to be nuclear (Proposition C.3.5.1, through
`hasSum_hilbertTrace_compress_sLocalFullPWSobolev`). -/
theorem hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_of_hasSum {s : ℝ} (hs : 0 ≤ s)
    (B : ℝ) (Cf : W(s) →L[ℂ] W(s)) (C : PontryaginDual J₁ → nuclearEndomorphisms W(s))
    (T : ℂ) :
    let bandProj (om : PontryaginDual J₁) : W(s) →L[ℂ] W(s) :=
      let K : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om B
      letI : CompleteSpace K := (show IsClosed (K : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      K.starProjection
    let fullProj : W(s) →L[ℂ] W(s) :=
      let K : Submodule ℂ W(s) := (⨆ om, Isolated.sLocalFullPWSobolev (F := F) (S := S)
        (s := s) hs one_half_pos om B).topologicalClosure
      letI : CompleteSpace K := (show IsClosed (K : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      K.starProjection
    (∀ om, bandProj om ∘L Cf = bandProj om ∘L (C om).val) →
    HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (bandProj om) (C om))) T →
    ∀ hN : IsNuclearOperator (fullProj ∘L Cf ∘L fullProj), hilbertTrace ⟨_, hN⟩ = T := by
  intro bandProj fullProj hC hT hN
  let Kb (om : PontryaginDual J₁) : Submodule ℂ W(s) :=
    Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs one_half_pos om B
  let Kf : Submodule ℂ W(s) := (⨆ om, Kb om).topologicalClosure
  let : ∀ om, CompleteSpace (Kb om) := fun om ↦
    (show IsClosed ((Kb om : Submodule ℂ W(s)) : Set W(s)) from
      Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace Kf := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hle (om : PontryaginDual J₁) : Kb om ≤ Kf :=
    (le_iSup Kb om).trans (Submodule.le_topologicalClosure _)
  let X : nuclearEndomorphisms W(s) := ⟨_, hN⟩
  have hXv : X.val = Kf.starProjection ∘L Cf ∘L Kf.starProjection := rfl
  have hterm (om : PontryaginDual J₁) :
      hilbertTrace (Isolated.nuclearCompress (Kb om).starProjection X) =
        hilbertTrace (Isolated.nuclearCompress (bandProj om) (C om)) := by
    congr 1
    apply Subtype.ext
    change (Kb om).starProjection * X.val * (Kb om).starProjection =
      (Kb om).starProjection * (C om).val * (Kb om).starProjection
    rw [hXv]
    ext1 x
    have h1 (y : W(s)) : (Kb om).starProjection (Kf.starProjection y) =
        (Kb om).starProjection y := by
      have h := Submodule.starProjection_comp_starProjection_of_le (hle om)
      exact congrArg (fun G : W(s) →L[ℂ] W(s) ↦ G y) h
    have h2 (y : W(s)) : Kf.starProjection ((Kb om).starProjection y) =
        (Kb om).starProjection y :=
      Submodule.starProjection_eq_self_iff.mpr (hle om ((Kb om).starProjection_apply_mem y))
    have h3 (y : W(s)) : (Kb om).starProjection (Cf y) = (Kb om).starProjection ((C om).val y) :=
      congrArg (fun G : W(s) →L[ℂ] W(s) ↦ G y) (hC om)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h2, h1, h3]
  have hT' : HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (Kb om).starProjection X))
      T := by
    simpa only [hterm] using hT
  have hfull : HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (Kb om).starProjection X))
      (hilbertTrace (Isolated.nuclearCompress Kf.starProjection X)) :=
    hasSum_hilbertTrace_compress_sLocalFullPWSobolev (F := F) (S := S) hs B X hT'.summable
  have hXX : Isolated.nuclearCompress Kf.starProjection X = X := by
    apply Subtype.ext
    change Kf.starProjection * X.val * Kf.starProjection = X.val
    rw [hXv]
    ext1 x
    have hP (y : W(s)) : Kf.starProjection (Kf.starProjection y) = Kf.starProjection y :=
      Submodule.starProjection_eq_self_iff.mpr (Kf.starProjection_apply_mem y)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hP]
  rw [hXX] at hfull
  exact hfull.unique hT'

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. If the traces of the compressions of nuclear
operators `C ω` of `W(s)` to the full bands of their types `ω` and radius `B` sum to `T`, then
the traces of their compressions to the polar-free bands sum to `T` minus the order-`s` polar
trace difference of `C 1`. The full and polar-free bands agree for every nontrivial type
(`Isolated.sLocalFullPWSobolev_eq_of_ne_one`). -/
theorem hasSum_hilbertTrace_compress_sLocalInvariantPWSobolev_of_hasSum {s : ℝ} (hs : 0 ≤ s)
    (B : ℝ) (C : PontryaginDual J₁ → nuclearEndomorphisms W(s)) (T : ℂ) :
    let typeTrace (om : PontryaginDual J₁) : ℂ :=
      let K : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om B
      letI : CompleteSpace K := (show IsClosed (K : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress K.starProjection (C om))
    let polarFreeTrace (om : PontryaginDual J₁) : ℂ :=
      let K : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om B
      letI : CompleteSpace K := Isolated.completeSpace_sLocalInvariantPWSobolev (F := F)
        (S := S) hs one_half_pos om B
      hilbertTrace (Isolated.nuclearCompress K.starProjection (C om))
    HasSum typeTrace T →
      HasSum polarFreeTrace (T - sLocalOrderPolarTraceDifference (F := F) (S := S) hs B (C 1)) := by
  classical
  intro typeTrace polarFreeTrace hT
  have hproj : ∀ (K K' : Submodule ℂ W(s)) (hK : K.HasOrthogonalProjection)
      (hK' : K'.HasOrthogonalProjection), K = K' →
      (haveI := hK; K.starProjection) = (haveI := hK'; K'.starProjection) := by
    intro K K' _ _ h
    subst h
    rfl
  have hne (om : PontryaginDual J₁) (h : om ≠ 1) : polarFreeTrace om = typeTrace om := by
    have hV := Isolated.sLocalFullPWSobolev_eq_of_ne_one (F := F) (S := S) hs one_half_pos om h B
    simp only [polarFreeTrace, typeTrace]
    rw [hproj _ _ _ _ hV.symm]
  have hpd : sLocalOrderPolarTraceDifference (F := F) (S := S) hs B (C 1) =
      typeTrace 1 - polarFreeTrace 1 := rfl
  have h2 := hT.sub (hasSum_ite_eq (1 : PontryaginDual J₁) (typeTrace 1 - polarFreeTrace 1))
  rw [hpd]
  convert h2 using 1
  funext om
  by_cases h : om = 1
  · subst h
    simp
  · simp only [h, ↓reduceIte, sub_zero, hne om h]

end Bands

/-! ### The average of a test over the norm-one classes -/

section NormOneAverage

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1

/-- Averaging over the norm-one classes for the measure `sLocalNormOneQuotientMeasure` sees only
the trivial term of a uniformly convergent angular expansion. -/
private theorem integral_normOne_trivialTerm (Φ : J → ℂ) (hΦ : Continuous Φ)
    (P : PontryaginDual J₁ → J → ℂ) (hPc : ∀ om, Continuous (P om))
    (hP : ∀ om (h : J₁) (y : J), P om (h.val * y) = (om h : ℂ)⁻¹ * P om y)
    (hu : TendstoUniformly (fun E : Finset (PontryaginDual J₁) ↦ fun x ↦ ∑ om ∈ E, P om x) Φ
      atTop) (y : J) :
    ∫ h : J₁, P 1 (h.val * y) ∂(sLocalNormOneQuotientMeasure F S) =
      ∫ h : J₁, Φ (h.val * y) ∂(sLocalNormOneQuotientMeasure F S) := by
  classical
  let : BorelSpace J₁ := ⟨rfl⟩
  let : (sLocalNormOneQuotientMeasure F S).IsHaarMeasure :=
    (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  have hcont (G : J → ℂ) (hG : Continuous G) : Continuous fun h : J₁ ↦ G (h.val * y) :=
    hG.comp (continuous_subtype_val.mul continuous_const)
  have hint (G : J → ℂ) (hG : Continuous G) :
      Integrable (fun h : J₁ ↦ G (h.val * y)) (sLocalNormOneQuotientMeasure F S) :=
    (hcont G hG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero (om : PontryaginDual J₁) (hom : om ≠ 1) :
      ∫ h : J₁, P om (h.val * y) ∂(sLocalNormOneQuotientMeasure F S) = 0 := by
    have hc := integral_character_pair (sLocalNormOneQuotientMeasure F S) om 1
    simp only [hom, ↓reduceIte] at hc
    calc ∫ h : J₁, P om (h.val * y) ∂(sLocalNormOneQuotientMeasure F S)
        = ∫ h : J₁, star (om h : ℂ) * ((1 : PontryaginDual J₁) h : ℂ) * P om y
            ∂(sLocalNormOneQuotientMeasure F S) := by
          refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
          dsimp only
          rw [hP, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
            show (1 : PontryaginDual J₁) h = 1 from rfl, Circle.coe_one, mul_one, starRingEnd_apply]
      _ = 0 := by rw [integral_mul_const, hc, zero_mul]
  have hsum (E : Finset (PontryaginDual J₁)) (hE : 1 ∈ E) :
      ∫ h : J₁, ∑ om ∈ E, P om (h.val * y) ∂(sLocalNormOneQuotientMeasure F S) =
        ∫ h : J₁, P 1 (h.val * y) ∂(sLocalNormOneQuotientMeasure F S) := by
    rw [integral_finsetSum E (fun om _ ↦ hint _ (hPc om))]
    exact Finset.sum_eq_single_of_mem 1 hE fun om _ hom ↦ hzero om hom
  refine (eq_of_forall_dist_le fun δ hδ ↦ ?_).symm
  let c : ℝ := (sLocalNormOneQuotientMeasure F S).real univ
  have hc : 0 ≤ c := measureReal_nonneg
  obtain ⟨E, hE, hE1⟩ := ((Metric.tendstoUniformly_iff.mp hu (δ / (c + 1))
    (div_pos hδ (by linarith))).and (eventually_ge_atTop {1})).exists
  rw [← hsum E (Finset.singleton_subset_iff.mp hE1), dist_eq_norm,
    ← integral_sub (hint Φ hΦ) (integrable_finsetSum E fun om _ ↦ hint _ (hPc om))]
  calc ‖∫ h : J₁, (Φ (h.val * y) - ∑ om ∈ E, P om (h.val * y))
        ∂(sLocalNormOneQuotientMeasure F S)‖
      ≤ δ / (c + 1) * c := norm_integral_le_of_norm_le_const (ae_of_all _ fun h ↦ by
        rw [← dist_eq_norm]
        exact (hE (h.val * y)).le)
    _ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith

end NormOneAverage

/-! ### The operator of the whole lift and the theorem -/

section Lift

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instSAdeleMeasurableSpaceSec1 instSIdeleLocallyCompactSec1
  instSIdeleSecondCountableSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1 instSIdeleQuotientHaarMeasureSec1

local instance instSIdeleT2AllTypesTrace : T2Space I := (sIdeleGroup_description F S).2.1

local instance instAllTypesTraceCompact : CompactSpace J₁ :=
  isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))

local instance instAllTypesTraceNormOneLocallyCompact :
    LocallyCompactSpace (continuousSIdeleQuotientNorm F S).toMonoidHom.ker :=
  (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S)).isCompact_ker.isClosed
    |>.locallyCompactSpace

local instance instAllTypesTraceFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instAllTypesTraceInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

/-- Integral operators of equal kernels are equal. -/
private theorem integralKernelOperator_congr_kernel {s : ℝ} {K K' : J × J → ℂ}
    (hK : MemLp K 2 P(s)) (hK' : MemLp K' 2 P(s)) (h : K = K') :
    (integralKernelOperator ν(s) (hK.toLp K)).val =
      (integralKernelOperator ν(s) (hK'.toLp K')).val := by
  subst h
  rfl

/-- Paper: Theorem 12.4.1.1, Step II, pp. 515–516. At one annulus, given by a modulated spatial
cutoff `ρ` and a smooth frequency cutoff `b`, let `κ_f` be the orbit kernel of a compact lift `f`
and `κ ω` those of a normally convergent series of lifts `v ω` of the angular pieces `Q(ω, Φ)`
with sum `f`. The projection to the full band of type `ω` and radius `B` does not distinguish the
order-`s` integral operators of `κ_f` and of `κ ω`.
Reconstruction: the paper treats one angular type at a time. This is the compression of the
operator of a lift of a test with infinitely many types to the band of one type
(`integral_star_character_mul_sLocalTraceOrbitKernel` and
`starProjection_comp_integralKernelOperator_eq_of_integral_star_character`). -/
theorem starProjection_comp_sLocalTraceOrbitKernelOperator_eq_angularPiece {s : ℝ} (hs : 0 ≤ s)
    (Φ : BruhatCompactSupport J) (f : 𝒯) (v : PontryaginDual J₁ → 𝒯) (hv : HasSum v f)
    (hvn : ∀ p : Seminorm ℂ 𝒯, Continuous p → Summable fun om ↦ p (v om))
    (hvLift : ∀ om (x : I), HasSum (fun ξ : H ↦ (v om).val (ξ.val * x))
      ((piece(om, Φ)).val (QuotientGroup.mk x)))
    (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ} {ρ : J → ℝ} (hρ : IsModulatedCutoff Q Λ ερ ρ)
    (hb : ContDiff ℝ orbitOrder b) (hε : 0 < εb) (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb)
    (κf : J → J → ℂ) (hκfm : Measurable (uncurry κf))
    (hκf : ∀ x y : I, κf (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ b (modS(z))) x (ξ.val * y).val)
    (κ : PontryaginDual J₁ → J → J → ℂ)
    (hκ : ∀ om (x y : I), κ om (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel (v om) (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ b (modS(z))) x (ξ.val * y).val)
    (om : PontryaginDual J₁) (B : ℝ) :
    let N (q : J) : ℝ := (Q q).val
    let K (κ' : J → J → ℂ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ' x.1 x.2 /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
    ∀ (hKf : MemLp (K κf) 2 P(s)) (hKo : MemLp (K (κ om)) 2 P(s)),
      (let Bd : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
          one_half_pos om B
       letI : CompleteSpace Bd := (show IsClosed (Bd : Set W(s)) from
         Submodule.isClosed_topologicalClosure _).completeSpace_coe
       Bd.starProjection) ∘L (integralKernelOperator ν(s) (hKf.toLp (K κf))).val =
      (let Bd : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
          one_half_pos om B
       letI : CompleteSpace Bd := (show IsClosed (Bd : Set W(s)) from
         Submodule.isClosed_topologicalClosure _).completeSpace_coe
       Bd.starProjection) ∘L (integralKernelOperator ν(s) (hKo.toLp (K (κ om)))).val := by
  intro N K hKf hKo
  let : CompleteSpace
      (Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs one_half_pos om B) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- The kernels of the pieces have their types in the first variable.
  have hcov (om' : PontryaginDual J₁) (q y : J) (h : J₁) :
      κ om' (q * h.val) y = (om' h : ℂ)⁻¹ * κ om' q y :=
    ((sLocalTrace_fixedAnnulus_orbitLift_independence_and_angular_covariance b hρ hb hε
      hplateau hderiv).2 (v om') (piece(om', Φ)).val (hvLift om') (κ om') (hκ om') om'
      (angularPiece_mul_normOne Φ om')).1 q y h
  -- Averaging the kernel of the lift against `om` gives the kernel of the piece.
  let μ₁ : Measure J₁ := Measure.haar
  have hav := integral_star_character_mul_sLocalTraceOrbitKernel b hρ hb hε hplateau hderiv μ₁ v
    f hv hvn κ κf hκ hκf hcov om
  have hN (h : J₁) (x : J) : N (h.val⁻¹ * x) = N x := by
    have hh : sIdeleQuotientNorm F S h.val = 1 := MonoidHom.mem_ker.mp h.prop
    change ((sIdeleQuotientNorm F S (h.val⁻¹ * x)).val : ℝ) = ((sIdeleQuotientNorm F S x).val : ℝ)
    rw [map_mul, map_inv, hh, inv_one, one_mul]
  have havg (x y : J) : ∫ h, star (om h : ℂ) * K κf (h.val⁻¹ * x, y) ∂μ₁ =
      (μ₁.real univ : ℂ) * K (κ om) (x, y) := by
    let c : ℂ := (Real.sqrt (N x * N y) : ℂ) /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ y) : ℂ))
    calc ∫ h, star (om h : ℂ) * K κf (h.val⁻¹ * x, y) ∂μ₁
        = ∫ h, c * (star (om h : ℂ) * κf (h.val⁻¹ * x) y) ∂μ₁ := by
          refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
          change star (om h : ℂ) * ((Real.sqrt (N (h.val⁻¹ * x) * N y) : ℂ) *
            κf (h.val⁻¹ * x) y / ((sLocalTraceMeasureFactor S : ℂ) *
              (intervalSobolevDensity 0 0 s (ℓ y) : ℂ))) = c * (star (om h : ℂ) *
                κf (h.val⁻¹ * x) y)
          rw [hN]
          simp only [c]
          ring
      _ = c * ((μ₁.real univ : ℂ) * κ om x y) := by rw [integral_const_mul, hav]
      _ = (μ₁.real univ : ℂ) * K (κ om) (x, y) := by
          simp only [c, K]
          ring
  have hNc : Continuous N :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (map_continuous Q))
  have hKfm : Measurable (K κf) := by
    refine ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((hNc.comp continuous_fst).mul (hNc.comp continuous_snd)))).measurable.mul hκfm).div
      (measurable_const.mul (Complex.continuous_ofReal.comp
        ((continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S)
          s).comp continuous_snd)).measurable)
  exact starProjection_comp_integralKernelOperator_eq_of_integral_star_character hs om B μ₁
    (K κf) (K (κ om)) hKfm hKf hKo havg

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. The polar trace difference for the
trivial angular piece of a test. For an outside-unit-invariant compact global test `φ` with
S-local restriction `Φ`, at trivial S-class group and with the ramified places in `S`, let `u`
be a lift of the trivial piece `Q(1, Φ)`. Along every cofinal filter of the order-zero theorem
of #7854, with the same profiles, the order-`s` operators of the orbit kernels of `u` have polar
trace difference tending to `∫ k(t) e^{-|t|/2} dt`. Here `k` is the average of `Φ` itself over
the norm-one classes along `τ`, since the other pieces average to zero.
Reconstruction: as in the order-zero theorem of #7854, the limit `λ, λ' → ∞` of (12.4.1.1) is
read as a cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff
profiles. -/
theorem exists_sLocalTrace_trivialPiece_polarTraceDifference_tendsto
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport J)
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (u : 𝒯) (hu : ∀ x : I, HasSum (fun ξ : H ↦ u.val (ξ.val * x))
      ((piece(1, Φ)).val (QuotientGroup.mk x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    let N (q : J) : ℝ := (Q q).val
    let ρ (p : ℝ × ℝ) (q : J) := m p (N q) + m p ((N q)⁻¹) - 1
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    ∃ k : 𝓢(ℝ, ℂ),
      (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
        ∂(sLocalNormOneQuotientMeasure F S)) ∧
      ∃ (κ : ℝ × ℝ → J → J → ℂ) (C : ℝ × ℝ → nuclearEndomorphisms W(s)),
        let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
          ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
        (∀ᶠ p in l, (∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
            ∑' ξ : H, sLocalTraceCutoffKernel u (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
              (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
          ∃ hK : MemLp (K p) 2 P(s),
            (C p).val = (integralKernelOperator ν(s) (hK.toLp (K p))).val) ∧
        Tendsto (fun p ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C p)) l
          (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) := by
  intro N ρ b
  -- The global piece of the trivial type.
  obtain ⟨π, Φ', -, -, -, hSh', -, -, -, -, hShareP, -⟩ :=
    exists_sLocalTrace_normalAngularDecomposition hPic φ hOutside
  have hΦ' : Φ' = Φ := by
    apply Subtype.ext
    funext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hSh' x).trans (hShared x).symm
  subst hΦ'
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  obtain ⟨φ1, hφ1, hOut1⟩ : ∃ φ1 : BruhatCompactSupport C𝔽,
      (∀ x : I, (piece(1, Φ')).val (QuotientGroup.mk x) =
        φ1.val (QuotientGroup.mk (sIdeleInsertion F S x))) ∧
      ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
        φ1.val (QuotientGroup.mk a.val * g) = φ1.val g :=
    ⟨_, hShareP 1, fun a g ↦ bruhatCompactAngularProjection_period _ _ _ _ φ _ (hOutside a) g⟩
  have hType := exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles
    φ1 hPic hRam hOut1 (piece(1, Φ')) u hu hφ1 1 (angularPiece_mul_normOne Φ' 1) τ hτ D hD
    (exists_sLocalTraceSharpMass_smallRadius_bound u) ε hε l hl hSmall m b₀ hmSmooth hbSmooth
    hmAnti hbAnti hmLow hmHigh hbLow hbHigh hs
  obtain ⟨κ, C, hKC, -, hPol⟩ := hType
  obtain ⟨k, hk, hlim⟩ := hPol rfl
  -- The average of the trivial piece is the average of the test.
  have hAvg (y : J) : ∫ h : J₁, (piece(1, Φ')).val (h.val * y)
      ∂(sLocalNormOneQuotientMeasure F S) =
        ∫ h : J₁, Φ'.val (h.val * y) ∂(sLocalNormOneQuotientMeasure F S) := by
    refine integral_normOne_trivialTerm Φ'.val
      (schwartzBruhat_continuous ⟨Φ'.val, Φ'.mem_schwartz⟩)
      (fun om ↦ (piece(om, Φ')).val)
      (fun om ↦ schwartzBruhat_continuous ⟨(piece(om, Φ')).val, (piece(om, Φ')).mem_schwartz⟩)
      (fun om h y ↦ by rw [mul_comm h.val y]; exact angularPiece_mul_normOne Φ' om y h) ?_ y
    exact (bruhatCompactAngularProjection_hasSum_uniformly (continuousSIdeleQuotientNorm F S)
      (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
      (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) Φ').2
  exact ⟨k, fun x ↦ (hk x).trans (hAvg _), κ, C, hKC, hlim⟩

/-- One admissible stage of the main theorem: the type traces of the pieces sum to the raw
diagonal of the lift plus the defects, the defects are bounded, and the compressions of the
operator of the lift to the bands are those of the operators of the pieces. -/
private theorem allTypes_stage {s : ℝ} (hs : 0 ≤ s)
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (Φ : BruhatCompactSupport J) (f : 𝒯) (v : PontryaginDual J₁ → 𝒯) (hv : HasSum v f)
    (hvn : ∀ p : Seminorm ℂ 𝒯, Continuous p → Summable fun om ↦ p (v om))
    (hvLift : ∀ om (x : I), HasSum (fun ξ : H ↦ (v om).val (ξ.val * x))
      ((piece(om, Φ)).val (QuotientGroup.mk x)))
    {Λ B ε : ℝ} (m b₀ : ℝ → ℝ) (hmSmooth : ContDiff ℝ (∞ : ℕ∞ω) m)
    (hbSmooth : ContDiff ℝ (∞ : ℕ∞ω) b₀) (hmAnti : Antitone m) (hbAnti : Antitone b₀)
    (hmLow : ∀ r, r ≤ Λ - ε → m r = 1) (hmHigh : ∀ r, Λ ≤ r → m r = 0)
    (hbLow : ∀ r, r ≤ B - ε → b₀ r = 1) (hbHigh : ∀ r, B ≤ r → b₀ r = 0)
    (hΛ : 0 < Λ - ε) (hpos : 0 < B - ε) (ρ : J → ℝ)
    (hρdef : ∀ q, ρ q = m ((Q q).val) + m ((Q q).val)⁻¹ - 1)
    (hρ : IsModulatedCutoff Q Λ ε ρ) (κf : J → J → ℂ)
    (hrepF : ∀ x y : I, κf (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val)
    (κo : PontryaginDual J₁ → J → J → ℂ)
    (hrep : ∀ om (x y : I), κo om (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel (v om) (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val)
    (Bd : PontryaginDual J₁ → ℝ) (hBd : Summable Bd) (gp : ℝ)
    (hPTo : ∀ om : PontryaginDual J₁,
      let N (q : J) : ℝ := (Q q).val
      let K (r : ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κo om x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 r (ℓ x.2) : ℂ))
      Integrable (fun q ↦ K 0 (q, q)) ν(0) ∧
      ∃ (hK : MemLp (K s) 2 ((ν(s) : Measure J).prod ν(s)))
        (hN : IsNuclearOperator (integralKernelOperator ν(s) (hK.toLp (K s))).val),
        ‖(let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
            one_half_pos om B
          letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
          hilbertTrace (Isolated.nuclearCompress B.starProjection ⟨_, hN⟩)) -
          ∫ q, K 0 (q, q) ∂ν(0)‖ ≤ Bd om * gp) :
    let N (q : J) : ℝ := (Q q).val
    let Kk (r : ℝ) (κ' : J → J → ℂ) (x : J × J) : ℂ :=
      (Real.sqrt (N x.1 * N x.2) : ℂ) * κ' x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 r (ℓ x.2) : ℂ))
    let bandProj (om : PontryaginDual J₁) : W(s) →L[ℂ] W(s) :=
      let K : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om B
      letI : CompleteSpace K := (show IsClosed (K : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      K.starProjection
    let C (om : PontryaginDual J₁) : nuclearEndomorphisms W(s) :=
      @dite _ (∃ hK : MemLp (Kk s (κo om)) 2 P(s),
          IsNuclearOperator (integralKernelOperator ν(s) (hK.toLp (Kk s (κo om)))).val)
        (Classical.propDecidable _) (fun h ↦ ⟨_, h.choose_spec⟩) (fun _ ↦ 0)
    let typeTr (om : PontryaginDual J₁) : ℂ :=
      hilbertTrace (Isolated.nuclearCompress (bandProj om) (C om))
    let d (om : PontryaginDual J₁) : ℂ := typeTr om - ∫ q, Kk 0 (κo om) (q, q) ∂ν(0)
    HasSum typeTr ((∫ q, Kk 0 κf (q, q) ∂ν(0)) + ∑' om, d om) ∧
      ‖∑' om, d om‖ ≤ (∑' om, Bd om) * gp ∧
      (∃ hK : MemLp (Kk s κf) 2 P(s), ∀ om, bandProj om ∘L
        (integralKernelOperator ν(s) (hK.toLp (Kk s κf))).val = bandProj om ∘L (C om).val) ∧
      ∀ om, ∃ hK : MemLp (Kk s (κo om)) 2 P(s),
        (C om).val = (integralKernelOperator ν(s) (hK.toLp (Kk s (κo om)))).val := by
  intro N Kk bandProj C typeTr d
  have hCval (om : PontryaginDual J₁) : ∃ hK : MemLp (Kk s (κo om)) 2 P(s),
      (C om).val = (integralKernelOperator ν(s) (hK.toLp (Kk s (κo om)))).val := by
    obtain ⟨-, hK, hN, -⟩ := hPTo om
    have hex : ∃ hK : MemLp (Kk s (κo om)) 2 P(s),
        IsNuclearOperator (integralKernelOperator ν(s) (hK.toLp (Kk s (κo om)))).val :=
      ⟨hK, hN⟩
    refine ⟨hK, ?_⟩
    simp only [C]
    rw [dite_eq_left hex]
  have hdle (om : PontryaginDual J₁) : ‖d om‖ ≤ Bd om * gp := by
    obtain ⟨-, hK, hN, hle⟩ := hPTo om
    obtain ⟨_, hv'⟩ := hCval om
    have hCe : C om = ⟨_, hN⟩ := Subtype.ext hv'
    change ‖hilbertTrace (Isolated.nuclearCompress (bandProj om) (C om)) -
      ∫ q, Kk 0 (κo om) (q, q) ∂ν(0)‖ ≤ _
    rw [hCe]
    exact hle
  have hdiag : HasSum (fun om ↦ ∫ q, Kk 0 (κo om) (q, q) ∂ν(0)) (∫ q, Kk 0 κf (q, q) ∂ν(0)) :=
    hasSum_integral_sLocalTrace_rawDiagonal_of_profiles hRam τ hτ D hD v f hv m b₀ hmSmooth
      hbSmooth hmAnti hbAnti hmLow hmHigh hbLow hbHigh hΛ hpos ρ hρdef hρ κo κf hrep hrepF
  have hdsum : Summable d := Summable.of_norm_bounded (hBd.mul_right gp) hdle
  refine ⟨?_, ?_, ?_, hCval⟩
  · convert hdiag.add hdsum.hasSum using 1
    funext om
    simp only [d]
    ring
  · refine (norm_tsum_le_tsum_norm hdsum.norm).trans ?_
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum hdle hdsum.norm (hBd.mul_right _)
  · obtain ⟨hbI, -, hPlat, hDer⟩ := frequencyProfile_cutoffData hbSmooth hbAnti hbLow hbHigh hpos
    obtain ⟨Cb, hDeriv⟩ := hDer orbitOrder
    obtain ⟨-, κs, -, -, hκsm, -, hrepS, -, -, -, hMemS⟩ :=
      exists_sLocalTrace_halfDensityOrbitKernel_fixed_annulus_data f (fun r ↦ (b₀ r : ℂ)) hρ hs
        ((contDiff_infty.mp hbI) orbitOrder) hpos hPlat hDeriv
    have hκs : κs = κf := by
      funext q r
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
      exact (hrepS x y).trans (hrepF x y).symm
    subst hκs
    refine ⟨hMemS, fun om ↦ ?_⟩
    obtain ⟨hKo, hCo⟩ := hCval om
    rw [hCo]
    exact starProjection_comp_sLocalTraceOrbitKernelOperator_eq_angularPiece hs Φ f v hv hvn
      hvLift (fun r ↦ (b₀ r : ℂ)) hρ ((contDiff_infty.mp hbI) orbitOrder) hpos hPlat hDeriv κs
      hκsm hrepF κo hrep om B hMemS hKo

/-- The operators of the pieces and the facts at the admissible stages of the main theorem. -/
private theorem allTypes_eventually {s : ℝ} (hs : 0 ≤ s)
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (Φ : BruhatCompactSupport J) (f : 𝒯) (v : PontryaginDual J₁ → 𝒯) (hv : HasSum v f)
    (hvn : ∀ p : Seminorm ℂ 𝒯, Continuous p → Summable fun om ↦ p (v om))
    (hvLift : ∀ om (x : I), HasSum (fun ξ : H ↦ (v om).val (ξ.val * x))
      ((piece(om, Φ)).val (QuotientGroup.mk x)))
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹) (l : Filter (ℝ × ℝ))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    (ρ : ℝ × ℝ → J → ℝ) (hρdef : ∀ p q, ρ p q = m p ((Q q).val) + m p ((Q q).val)⁻¹ - 1)
    (κ : ℝ × ℝ → J → J → ℂ)
    (hGood : ∀ᶠ p in l, IsModulatedCutoff Q p.1 (ε p) (ρ p) ∧ p.1⁻¹ + ε p < p.1 - ε p ∧
      Continuous (ρ p) ∧ 0 < p.2 - ε p ∧
      ∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ p (modS(z)) : ℂ)) x (ξ.val * y).val)
    (Bd : PontryaginDual J₁ → ℝ) (hBd : Summable Bd) (g : ℝ × ℝ → ℝ)
    (hTypesEv : ∀ᶠ p in l, ∀ (om : PontryaginDual J₁) (ε : ℝ),
      0 < ε → ε ≤ (1 + |p.1|)⁻¹ → ∀ (ρ : J → ℝ) (b₀ : ℝ → ℝ),
      IsModulatedCutoff Q p.1 ε ρ → p.1⁻¹ + ε < p.1 - ε → Continuous ρ →
      ContDiff ℝ (∞ : ℕ∞ω) b₀ → Antitone b₀ → (∀ r, 0 ≤ b₀ r ∧ b₀ r ≤ 1) →
      (∀ r, r ≤ p.2 - ε → b₀ r = 1) → (∀ r, p.2 ≤ r → b₀ r = 0) → 0 < p.2 - ε →
      ∀ κ : J → J → ℂ, (∀ x y : I, κ (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel (v om) (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val) →
      let N (q : J) : ℝ := (Q q).val
      let K (r : ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 r (ℓ x.2) : ℂ))
      Integrable (fun q ↦ K 0 (q, q)) ν(0) ∧
      ∃ (hK : MemLp (K s) 2 ((ν(s) : Measure J).prod ν(s)))
        (hN : IsNuclearOperator (integralKernelOperator ν(s) (hK.toLp (K s))).val),
        ‖(let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
            one_half_pos om p.2
          letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
          hilbertTrace (Isolated.nuclearCompress B.starProjection ⟨_, hN⟩)) -
          ∫ q, K 0 (q, q) ∂ν(0)‖ ≤ Bd om * g p)
    (κ1 : ℝ × ℝ → J → J → ℂ) (C1 : ℝ × ℝ → nuclearEndomorphisms W(s))
    (hC1 : ∀ᶠ p in l, (∀ x y : I, κ1 p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel (v 1) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ p (modS(z)) : ℂ)) x (ξ.val * y).val) ∧
      ∃ hK : MemLp (fun x : J × J ↦ (Real.sqrt ((Q x.1).val * (Q x.2).val) : ℂ) *
          κ1 p x.1 x.2 / ((sLocalTraceMeasureFactor S : ℂ) *
            (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))) 2 P(s),
        (C1 p).val = (integralKernelOperator ν(s) (hK.toLp _)).val) :
    let N (q : J) : ℝ := (Q q).val
    let K (p : ℝ × ℝ) (x : J × J) : ℂ :=
      (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
    let bandProj (om : PontryaginDual J₁) (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om p.2
      letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      B.starProjection
    ∃ (C : PontryaginDual J₁ → ℝ × ℝ → nuclearEndomorphisms W(s))
      (d : PontryaginDual J₁ → ℝ × ℝ → ℂ), ∀ᶠ p in l,
      (HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p)))
          ((∫ q, (Real.sqrt (N q * N q) : ℂ) * κ p q q / ((sLocalTraceMeasureFactor S : ℂ) *
            (intervalSobolevDensity 0 0 0 (ℓ q) : ℂ)) ∂ν(0)) + ∑' om, d om p) ∧
        ‖∑' om, d om p‖ ≤ (∑' om, Bd om) * g p ∧
        ∃ hK : MemLp (K p) 2 P(s), ∀ om, bandProj om p ∘L
          (integralKernelOperator ν(s) (hK.toLp (K p))).val = bandProj om p ∘L (C om p).val) ∧
      (∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ p (modS(z)) : ℂ)) x (ξ.val * y).val) ∧
      C 1 p = C1 p := by
  classical
  intro N K bandProj
  have hbBounds (p : ℝ × ℝ) (r : ℝ) : 0 ≤ b₀ p r ∧ b₀ p r ≤ 1 := by
    have hLower := hbAnti p (le_max_left r p.2)
    have hUpper := hbAnti p (min_le_left r (p.2 - ε p))
    rw [hbHigh p _ (le_max_right r p.2)] at hLower
    rw [hbLow p _ (min_le_right r (p.2 - ε p))] at hUpper
    exact ⟨hLower, hUpper⟩
  -- The orbit kernels of the pieces.
  have hκex (p : ℝ × ℝ) (om : PontryaginDual J₁) : ∃ κ' : J → J → ℂ,
      IsModulatedCutoff Q p.1 (ε p) (ρ p) → 0 < p.2 - ε p →
      ∀ x y : I, κ' (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel (v om) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ p (modS(z)) : ℂ)) x (ξ.val * y).val := by
    by_cases h : IsModulatedCutoff Q p.1 (ε p) (ρ p) ∧ 0 < p.2 - ε p
    · obtain ⟨hb, -, hPlat, hDer⟩ :=
        frequencyProfile_cutoffData (hbSmooth p) (hbAnti p) (hbLow p) (hbHigh p) h.2
      obtain ⟨Cb, hDeriv⟩ := hDer orbitOrder
      obtain ⟨-, κ', -, -, -, -, hrep, -⟩ :=
        exists_sLocalTrace_halfDensityOrbitKernel_fixed_annulus_data (s := 0) (v om)
          (fun r ↦ (b₀ p r : ℂ)) h.1 le_rfl ((contDiff_infty.mp hb) orbitOrder) h.2 hPlat hDeriv
      exact ⟨κ', fun _ _ ↦ hrep⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose κo hκo using hκex
  -- The nuclear operators of the pieces.
  let Kk (r : ℝ) (κ' : J → J → ℂ) (x : J × J) : ℂ :=
    (Real.sqrt (N x.1 * N x.2) : ℂ) * κ' x.1 x.2 /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 r (ℓ x.2) : ℂ))
  let C (om : PontryaginDual J₁) (p : ℝ × ℝ) : nuclearEndomorphisms W(s) :=
    @dite _ (∃ hK : MemLp (Kk s (κo p om)) 2 P(s),
        IsNuclearOperator (integralKernelOperator ν(s) (hK.toLp (Kk s (κo p om)))).val)
      (Classical.propDecidable _) (fun h ↦ ⟨_, h.choose_spec⟩) (fun _ ↦ 0)
  let d (om : PontryaginDual J₁) (p : ℝ × ℝ) : ℂ :=
    hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p)) -
      ∫ q, Kk 0 (κo p om) (q, q) ∂ν(0)
  refine ⟨C, d, ?_⟩
  filter_upwards [(hGood.and hTypesEv).and hC1] with p hp
  obtain ⟨⟨⟨hρ, hInner, hρc, hpos, hrepF⟩, hPT⟩, hrep1, hK1, hC1v⟩ := hp
  have hΛ : 0 < p.1 - ε p := by linarith [inv_pos.mpr hρ.radius_pos, (hε p).1]
  have hrep (om : PontryaginDual J₁) := hκo p om hρ hpos
  obtain ⟨hSt1, hSt2, hSt3, hSt4⟩ := allTypes_stage hs hRam τ hτ D hD Φ f v hv hvn hvLift
    (m p) (b₀ p) (hmSmooth p) (hbSmooth p) (hmAnti p) (hbAnti p) (hmLow p) (hmHigh p)
    (hbLow p) (hbHigh p) hΛ hpos (ρ p) (hρdef p) hρ (κ p) hrepF (κo p) hrep Bd hBd (g p)
    (fun om ↦ hPT om (ε p) (hε p).1 (hε p).2 (ρ p) (b₀ p) hρ hInner hρc (hbSmooth p)
      (hbAnti p) (hbBounds p) (hbLow p) (hbHigh p) hpos (κo p om) (hrep om))
  refine ⟨⟨hSt1, hSt2, hSt3⟩, hrepF, ?_⟩
  have hκ1 : κ1 p = κo p 1 := by
    funext q r
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
    exact (hrep1 x y).trans (hrep 1 x y).symm
  obtain ⟨hKo, hCo⟩ := hSt4 1
  apply Subtype.ext
  rw [hCo, hC1v]
  exact integralKernelOperator_congr_kernel hKo hK1 (by simp only [hκ1])

/-- The assembly of the main theorem from its facts at the admissible stages. -/
private theorem allTypes_assemble {s : ℝ} (hs : 0 ≤ s) (f : 𝒯) (ρ : ℝ × ℝ → J → ℝ)
    (b : ℝ × ℝ → ℝ → ℂ) (l : Filter (ℝ × ℝ)) (κ : ℝ × ℝ → J → J → ℂ)
    (C : PontryaginDual J₁ → ℝ × ℝ → nuclearEndomorphisms W(s))
    (C1 : ℝ × ℝ → nuclearEndomorphisms W(s)) (Iₚ : ℝ × ℝ → ℂ)
    (d : PontryaginDual J₁ → ℝ × ℝ → ℂ) (Bs : ℝ) (g : ℝ × ℝ → ℝ) (hg : Tendsto g l (𝓝 0))
    (Lp : ℂ) (hLimit : Tendsto (fun p ↦ Iₚ p - ∑' ξ : H, sLocalTraceSharpMass f ξ (p.1 * p.2)) l
      (𝓝 0))
    (hPolar : Tendsto (fun p ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C1 p))
      l (𝓝 Lp)) :
    let N (q : J) : ℝ := (Q q).val
    let K (p : ℝ × ℝ) (x : J × J) : ℂ :=
      (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
    let bandProj (om : PontryaginDual J₁) (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om p.2
      letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      B.starProjection
    let polarFreeProj (om : PontryaginDual J₁) (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om p.2
      letI : CompleteSpace B := Isolated.completeSpace_sLocalInvariantPWSobolev (F := F)
        (S := S) hs one_half_pos om p.2
      B.starProjection
    let fullProj (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := (⨆ om, Isolated.sLocalFullPWSobolev (F := F) (S := S)
        (s := s) hs one_half_pos om p.2).topologicalClosure
      letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      B.starProjection
    (∀ᶠ p in l,
      (HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p)))
          (Iₚ p + ∑' om, d om p) ∧
        ‖∑' om, d om p‖ ≤ Bs * g p ∧
        ∃ hK : MemLp (K p) 2 P(s), ∀ om, bandProj om p ∘L
          (integralKernelOperator ν(s) (hK.toLp (K p))).val = bandProj om p ∘L (C om p).val) ∧
      (∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      C 1 p = C1 p) →
    let T (p : ℝ × ℝ) : ℂ :=
      ∑' om, hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p))
    let Tpf (p : ℝ × ℝ) : ℂ :=
      T p - sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C 1 p)
    (∀ᶠ p in l, (∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      ∃ hK : MemLp (K p) 2 ((ν(s) : Measure J).prod ν(s)),
        let Cf : W(s) →L[ℂ] W(s) := (integralKernelOperator ν(s) (hK.toLp (K p))).val
        (∀ om, bandProj om p ∘L Cf = bandProj om p ∘L (C om p).val) ∧
        ∀ hN : IsNuclearOperator (fullProj p ∘L Cf ∘L fullProj p),
          hilbertTrace ⟨_, hN⟩ = T p) ∧
    (∀ᶠ p in l,
      HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p)))
        (T p) ∧
      HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (polarFreeProj om p) (C om p)))
        (Tpf p)) ∧
    Tendsto (fun p ↦ T p - ∑' ξ : H, sLocalTraceSharpMass f ξ (p.1 * p.2)) l (𝓝 0) ∧
    Tendsto (fun p ↦ T p - Tpf p) l (𝓝 Lp) := by
  intro N K bandProj polarFreeProj fullProj hMain T Tpf
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hMain] with p hp
    obtain ⟨⟨hA, -, ⟨hK, hId⟩⟩, hrepF, -⟩ := hp
    refine ⟨hrepF, hK, ?_⟩
    intro Cf
    exact ⟨hId, hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_of_hasSum hs p.2 Cf
      (fun om ↦ C om p) (T p) hId hA.summable.hasSum⟩
  · filter_upwards [hMain] with p hp
    have hT := hp.1.1.summable.hasSum
    exact ⟨hT, hasSum_hilbertTrace_compress_sLocalInvariantPWSobolev_of_hasSum hs p.2
      (fun om ↦ C om p) (T p) hT⟩
  · have hErr : Tendsto (fun p ↦ ∑' om, d om p) l (𝓝 0) := by
      refine squeeze_zero_norm' (hMain.mono fun p hp ↦ hp.1.2.1) ?_
      simpa using hg.const_mul Bs
    have h00 : 𝓝 ((0 : ℂ) + 0) = 𝓝 0 := by rw [add_zero]
    have hSum := (hLimit.add hErr).mono_right h00.le
    refine hSum.congr' ?_
    filter_upwards [hMain] with p hp
    change _ = (∑' om, hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p))) - _
    rw [hp.1.1.tsum_eq]
    ring
  · refine hPolar.congr' ?_
    filter_upwards [hMain] with p hp
    change sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C1 p) =
      T p - (T p - sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C 1 p))
    rw [hp.2.2]
    ring

/-- Paper: Theorem 12.4.1.1, pp. 514–519. Let `φ` be an outside-unit-invariant compact Bruhat test
with S-local restriction `Φ` and compact lift `f` as in (12.4.1.4). No restriction is put on the
angular types that occur. Take a filter `l ≤ atTop ×ˢ atTop` with `p.2 / (p.1 - ε p) → 0`, smooth
antitone profiles `m p` (radius `p.1`) and `b₀ p` (radius `p.2`), and a Sobolev order `s ≥ 0`.
Then there are:
- kernels `κ p`, the smooth annular orbit kernels of `f` with the spatial cutoff
  `ρ p q = m p (N q) + m p (N q)⁻¹ - 1` and the frequency cutoff `b₀ p`;
- for every angular type `ω`, nuclear operators `C ω p` of `W(s)`;
- numbers `T p` and `Tpf p`.

Eventually along `l`, the kernel `K p (x, y) = √(N x N y) κ p x y / (c_S w_s(ℓ y))` is square
integrable. Its integral operator `C_f` is the operator of the test, and it satisfies:
- `P_ω C_f = P_ω (C ω p)` for the projection `P_ω` to the full band of type `ω` and radius
  `p.2`, so the compressions of `C_f` to the bands are nuclear;
- `T p` is the sum over all `ω` of the traces of these compressions;
- `T p` is the trace of the compression of `C_f` to the closed sum `B̄` of all the full bands
  whenever that compression is nuclear;
- `Tpf p` is the corresponding sum for the polar-free bands.

Along `l`:
- `T p` minus the sharp orbital sum `Σ_ξ sharp(f, ξ, p.1 p.2)` tends to zero;
- `T p - Tpf p` tends to `∫ k(t) e^{-|t|/2} dt`, where `k` is the average of `Φ` over the
  norm-one classes along `τ`.

The hypotheses `hPic` (the ring of S-integers has trivial Picard group) and `hRam` (`S` contains
every place of `F` ramified over `ℚ`) are those of Theorem 12.4.1.1 on p. 514. The proof of
Theorem 12.5.1.1 on p. 520 can always meet them, since its other conditions on `S` concern the
places outside `S` (`exists_finset_superset_pic_subsingleton_and_ramified`).

Nuclearity of the operator `C_f` of the whole lift, or of its compression to `B̄`, is not proved
here for a test with infinitely many angular types. Step III of the paper uses it to pass to a
trace on the diagonal, and for a cutoff with an inner radius the question is open
(ERRATA I395). `T p` is therefore the sum over the types of the traces of the compressions to
the bands, which are nuclear. It equals the trace of the compression to `B̄` when that is
nuclear.

The proof works with the normal angular lifts of the pieces of `Φ`
(`exists_sLocalTrace_normalAngularLifts_of_lift`). The compression of `C_f` to a band is that of
the operator of the matching piece
(`hilbertTrace_compress_sLocalFullPWSobolev_eq_of_integral_star_character`). Each such trace is
the raw diagonal of the piece plus a projection defect
(`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`). The raw
diagonals sum to that of `f` (`hasSum_fixedAnnulus_rawDiagonal_of_hasSum`), which tends to the
sharp sum. The defects are bounded by `Bd ω · g p`, with `Bd` summable and `g p → 0`
(`exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_eventually_le`). The full
and polar-free bands agree for every nontrivial type, so `T p - Tpf p` is the polar trace
difference of the trivial piece (L14).
Reconstruction: as in the order-zero theorem of #7854, the limit `λ, λ' → ∞` of (12.4.1.1) is
read as a cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff
profiles.
Deviation: The band is the closure of the sum of the full bands of all angular types. The trace
on it is replaced by the sum over the types described above. The smooth frequency multiplier is
kept in the kernels. The inner radius of the spatial cutoff is the inverse of the outer one. -/
theorem exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_allTypes
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    let N (q : J) : ℝ := (Q q).val
    let ρ (p : ℝ × ℝ) (q : J) := m p (N q) + m p ((N q)⁻¹) - 1
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    let bandProj (om : PontryaginDual J₁) (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om p.2
      letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      B.starProjection
    let polarFreeProj (om : PontryaginDual J₁) (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        one_half_pos om p.2
      letI : CompleteSpace B := Isolated.completeSpace_sLocalInvariantPWSobolev (F := F)
        (S := S) hs one_half_pos om p.2
      B.starProjection
    let fullProj (p : ℝ × ℝ) : W(s) →L[ℂ] W(s) :=
      let B : Submodule ℂ W(s) := (⨆ om, Isolated.sLocalFullPWSobolev (F := F) (S := S)
        (s := s) hs one_half_pos om p.2).topologicalClosure
      letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
      B.starProjection
    ∃ (κ : ℝ × ℝ → J → J → ℂ) (C : PontryaginDual J₁ → ℝ × ℝ → nuclearEndomorphisms W(s))
      (T Tpf : ℝ × ℝ → ℂ),
      let K (p : ℝ × ℝ) (x : J × J) : ℂ :=
        (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
          ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ᶠ p in l, (∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
          ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
            (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
        ∃ hK : MemLp (K p) 2 ((ν(s) : Measure J).prod ν(s)),
          let Cf : W(s) →L[ℂ] W(s) := (integralKernelOperator ν(s) (hK.toLp (K p))).val
          (∀ om, bandProj om p ∘L Cf = bandProj om p ∘L (C om p).val) ∧
          ∀ hN : IsNuclearOperator (fullProj p ∘L Cf ∘L fullProj p),
            hilbertTrace ⟨_, hN⟩ = T p) ∧
      (∀ᶠ p in l,
        HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p)))
          (T p) ∧
        HasSum (fun om ↦ hilbertTrace (Isolated.nuclearCompress (polarFreeProj om p) (C om p)))
          (Tpf p)) ∧
      Tendsto (fun p ↦ T p - ∑' ξ : H, sLocalTraceSharpMass f ξ (p.1 * p.2)) l (𝓝 0) ∧
      ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun p ↦ T p - Tpf p) l (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) := by
  classical
  intro N ρ b bandProj polarFreeProj fullProj
  -- The lifts of the angular pieces, and the lift of the global test.
  obtain ⟨v, -, hv, hvn, hvLift, -⟩ := exists_sLocalTrace_normalAngularLifts_of_lift Φ f hLift
  have hLiftGlobal (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  -- Eventually the frequency radius is below the spatial radius.
  have hRad : ∀ᶠ p in l, p.2 ≤ p.1 := by
    filter_upwards [hSmall.eventually (gt_mem_nhds (zero_lt_one' ℝ)),
      (tendsto_fst.mono_left hl).eventually (eventually_ge_atTop (2 : ℝ))] with p hp hp1
    have hε1 : ε p ≤ 1 :=
      (hε p).2.trans (inv_le_one_of_one_le₀ (by linarith [abs_nonneg p.1]))
    have hpos : 0 < p.1 - ε p := by linarith
    rw [inv_mul_lt_iff₀ hpos, mul_one] at hp
    linarith [(hε p).1]
  -- The orbit kernels of the lift, and the limit of their raw diagonals.
  obtain ⟨κ, hGoodF, hLimit⟩ := exists_sLocalTrace_annularOrbitKernelFamily_of_survivalProfiles
    φ hPic hRam hOutside f hLiftGlobal τ hτ D hD (s := 0) le_rfl
    (exists_sLocalTraceSharpMass_smallRadius_bound f) ε hε l hl hSmall m b₀ hmSmooth hbSmooth
    hmAnti hbAnti hmLow hmHigh hbLow hbHigh
  -- The projection defects of the types.
  obtain ⟨Bd, hBd, -, hTypes⟩ :=
    exists_summable_sLocalTrace_typeTrace_sub_rawDiagonal_eventually_le hs τ hτ Φ v hvLift
  obtain ⟨g, hg, hTypesEv⟩ := hTypes l hl hRad
  -- The polar limit of the trivial piece.
  obtain ⟨k, hk, κ1, C1, hC1, hPolar⟩ :=
    exists_sLocalTrace_trivialPiece_polarTraceDifference_tendsto φ hPic hRam hOutside Φ hShared
      (v 1) (hvLift 1) τ hτ D hD ε hε l hl hSmall m b₀ hmSmooth hbSmooth hmAnti hbAnti hmLow
      hmHigh hbLow hbHigh hs
  -- The operators of the pieces and the facts at the admissible stages.
  obtain ⟨C, d, hMain⟩ := allTypes_eventually hs hRam τ hτ D hD Φ f v hv hvn hvLift ε hε l m b₀
    hmSmooth hbSmooth hmAnti hbAnti hmLow hmHigh hbLow hbHigh ρ (fun _ _ ↦ rfl) κ
    (hGoodF.mono fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩) Bd hBd g hTypesEv
    κ1 C1 hC1
  let T (p : ℝ × ℝ) : ℂ :=
    ∑' om, hilbertTrace (Isolated.nuclearCompress (bandProj om p) (C om p))
  let Tpf (p : ℝ × ℝ) : ℂ :=
    T p - sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C 1 p)
  refine ⟨κ, C, T, Tpf, ?_⟩
  intro K
  obtain ⟨h1, h2, h3, h4⟩ := allTypes_assemble hs f ρ b l κ C C1 _ d (∑' om, Bd om) g hg _
    hLimit hPolar hMain
  exact ⟨h1, h2, h3, k, hk, h4⟩

end Lift

end RiemannMasullo
