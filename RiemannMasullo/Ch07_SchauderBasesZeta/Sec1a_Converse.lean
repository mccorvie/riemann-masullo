module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec1a_Separation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Algebra.IsOpenUnits
import RiemannMasullo.Ch05_ThetaZSpaces.Sec3b
import RiemannMasullo.ForMathlib.Analysis.Calculus.ContDiff.TrigonometricSeries
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.InfiniteAdeleRing
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup

/-!
# Product tests for the converse of Theorem 7.1.2.3 (#7279)

Helpers for open problem #7279 (Theorem 7.1.2.3, pp. 318, 322–323) that do not use the
declarations of `Sec1a_Isolated.lean`. Only `Sec1a_Isolated.lean` imports this file.

The product test `f = (b Σ_j c_j |x|_∞^{-i T_j}) ⊗ 1_{O_v} ⊗ 1_{O_w} ⊗ 1_{H_u}` with a smooth
archimedean bump `b` (`exists_archimedean_bump`) and rapidly decreasing coefficients satisfies
`(1 - χ_v(π_v) q_v^{-z})(1 - χ_w(π_w) q_w^{-z}) Z(f, z) = κ Σ_j c_j B(z - i T_j)` on
`0 < Re z ≤ 1` (`exists_productTest_zeta_eq`), and its residues at the poles of `v` on the
imaginary axis are computed by `complexResidue_zFunction_eq_of_cleared`.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

section Sep

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "Tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S
local notation "ρ(" χ ")" => fun z : ℂ ↦ sLocalRhoFactor (chart(χ) z)
local notation "Z(" χ ", " f ")" => fun z : ℂ ↦ sLocalIdelicZFunction f (chart(χ) z)
local notation "θ(" χ ")" => sLocalHomogeneousAdelicTheta F S (sLocalNormOneQuotientMeasure F S)
  (ContinuousMonoidHom.comp χ (⟨(normₛ).ker.subtype, continuous_subtype_val⟩ : (normₛ).ker →ₜ* Jₛ))

local instance sec1aConverseNormOneMeasurableSpace : MeasurableSpace (normₛ).ker := borel _
local instance sec1aConverseNormOneHaar : (sLocalNormOneQuotientMeasure F S).IsHaarMeasure :=
  (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1

/-! ### Residues along a ray -/

open scoped ContDiff

/-- The real ray `ε ↦ a + ε`, `ε → 0⁺`, approaches `a` from a punctured neighborhood. -/
private theorem tendsto_add_ofReal_nhdsGT (a : ℂ) :
    Tendsto (fun ε : ℝ ↦ a + (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] a) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun ε : ℝ ↦ a + (ε : ℂ)) (𝓝 0) (𝓝 (a + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
    exact hε.ne'

/-- Paper: Theorem 7.1.2.3, p. 322 (used in the converse, #7279). The residue of a meromorphic
function at `a` is the limit of `ε Z(a + ε)` along real `ε → 0⁺`, whenever that limit exists. -/
private theorem complexResidue_eq_of_tendsto_ray {Z : ℂ → ℂ} {a L : ℂ} (hZ : MeromorphicAt Z a)
    (h : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * Z (a + ε)) (𝓝[>] 0) (𝓝 L)) :
    complexResidue Z a = L := by
  have hray := tendsto_add_ofReal_nhdsGT a
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Complex.ofReal_ne_zero.mpr hε.ne'
  rcases h_ord : meromorphicOrderAt Z a with _ | n
  · have hZ0 : Z =ᶠ[𝓝[≠] a] fun _ ↦ (0 : ℂ) / (· - a) a := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp h_ord] with z hz
      simp [hz]
    have hL : L = 0 := by
      refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
      filter_upwards [hray.eventually (meromorphicOrderAt_eq_top_iff.mp h_ord)] with ε hε
      simp [hε]
    rw [complexResidue_congr_of_eventuallyEq (g := fun z ↦ (fun _ ↦ (0 : ℂ)) z / (z - a))
      (by filter_upwards [hZ0] with z hz; simpa using hz),
      complexResidue_div_sub analyticAt_const, hL]
  · obtain ⟨g, hg, hg0, hZg⟩ := (meromorphicOrderAt_eq_int_iff hZ).mp h_ord
    have hgt : Tendsto (fun ε : ℝ ↦ g (a + ε)) (𝓝[>] 0) (𝓝 (g a)) :=
      hg.continuousAt.tendsto.comp (hray.mono_right nhdsWithin_le_nhds)
    by_cases hn : -1 ≤ n
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, n = (N : ℤ) - 1 := ⟨(n + 1).toNat, by omega⟩
      let H : ℂ → ℂ := fun z ↦ (z - a) ^ N * g z
      have hH : AnalyticAt ℂ H a := ((analyticAt_id.sub analyticAt_const).pow N).mul hg
      have hfac (z : ℂ) (hz : z - a ≠ 0) : (z - a) ^ n • g z = H z / (z - a) := by
        rw [hN, zpow_sub₀ hz, zpow_one, zpow_natCast, smul_eq_mul]
        simp only [H]
        ring
      have heq : Z =ᶠ[𝓝[≠] a] fun z ↦ H z / (z - a) := by
        filter_upwards [hZg, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
        rw [hz, hfac z (sub_ne_zero.mpr hza)]
      rw [complexResidue_congr_of_eventuallyEq heq, complexResidue_div_sub hH]
      have hHt : Tendsto (fun ε : ℝ ↦ H (a + ε)) (𝓝[>] 0) (𝓝 (H a)) :=
        hH.continuousAt.tendsto.comp (hray.mono_right nhdsWithin_le_nhds)
      refine tendsto_nhds_unique (hHt.congr' ?_) h
      filter_upwards [hray.eventually heq, hpos] with ε hε hε0
      rw [hε, add_sub_cancel_left]
      field_simp
    · exfalso
      obtain ⟨N, hN⟩ : ∃ N : ℕ, n = -(N : ℤ) - 1 := ⟨(-(n + 1)).toNat, by omega⟩
      have hN1 : 1 ≤ N := by omega
      have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ N * ((ε : ℂ) * Z (a + ε))) (𝓝[>] 0)
          (𝓝 (((0 : ℝ) : ℂ) ^ N * L)) :=
        ((((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).pow N).mul h)
      have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) ^ N * ((ε : ℂ) * Z (a + ε)) = g (a + ε) := by
        filter_upwards [hray.eventually hZg, hpos] with ε hε hε0
        rw [hε, add_sub_cancel_left, smul_eq_mul, hN, zpow_sub₀ hε0, zpow_neg, zpow_one,
          zpow_natCast]
        field_simp
      have := tendsto_nhds_unique (h1.congr' heq) hgt
      rw [Complex.ofReal_zero, zero_pow (by omega), zero_mul] at this
      exact hg0 this.symm

/-! ### Zeta integrals of tests with an archimedean block -/

local instance converseInfiniteMeasurableSpace (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _
local instance converseFiniteMeasurableSpace (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance converseFiniteUnitsMeasurableSpace (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F)ˣ := borel _
local instance converseInfiniteAdeleMeasurableSpace : MeasurableSpace (InfiniteAdeleRing F) :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance converseSAdeleMeasurableSpace : MeasurableSpace (SAdeleRing F S) :=
  inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : S) → v.val.adicCompletion F)))

local notation "eProd" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "eArch" => ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
local notation "eFin" => ContinuousMulEquiv.piUnits
  (M := fun v : S ↦ HeightOneSpectrum.adicCompletion F (Subtype.val v))

/-- The archimedean block of a zeta integral: `∫ g(a) ∏_w c_w(a_w) d^×a` over
`∏_w F_w^×`, with the restrictions of the quasi-character `c`. -/
private def archBlockZeta (g : InfiniteAdeleRing F → ℂ) (c : QuasiCharacter Jₛ) : ℂ :=
  ∫ a : (w : InfinitePlace F) → w.Completionˣ,
    g (fun w ↦ (a w).val) * ∏ w, sLocalInfiniteRestriction w c (a w)
      ∂(Measure.pi (infiniteLocalMultiplicativeTamagawaMeasure F))

/-- A quasi-character of `J_S` at the class of an S-idele with archimedean units `a` and finite
units `b` is the product of its local restrictions. -/
private theorem quasiCharacter_mk_eq_prod_restrictions (c : QuasiCharacter Jₛ)
    (a : (w : InfinitePlace F) → w.Completionˣ) (b : (v : S) → (v.val.adicCompletion F)ˣ) :
    c (QuotientGroup.mk ((eProd).symm ((eArch).symm a, (eFin).symm b))) =
      (∏ w, sLocalInfiniteRestriction w c (a w)) * ∏ v, sLocalFiniteRestriction v c (b v) := by
  classical
  obtain ⟨A, B, hA, hB, h⟩ := sIdeleQuotientCharacter_eq_prod_restrictions F S c
  have h' := h ((eProd).symm ((eArch).symm a, (eFin).symm b))
  rw [(eProd).apply_symm_apply, (eArch).apply_symm_apply, (eFin).apply_symm_apply] at h'
  have hf (v : S) (y : (v.val.adicCompletion F)ˣ) : B v y = sLocalFiniteRestriction v c y := by
    refine (hB v y).trans ?_
    apply congrArg (fun u ↦ c (QuotientGroup.mk ((eProd).symm (1, (eFin).symm u))))
    congr 1
    exact Subsingleton.elim _ _
  exact h'.trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ hA w _)
    (Finset.prod_congr rfl fun v _ ↦ hf v _))

/-- Paper: Remark 3.3.1.4, p. 131. The S-local zeta integral of a test whose archimedean part is
an arbitrary block `g` and whose finite part is a pure tensor factors as the archimedean block
times the finite local zeta integrals.
Reconstruction: The proof is that of the private `sLocal_zeta_prod` of `Ch03_IdelicZeta/Sec3.lean`,
with the archimedean product replaced by one block. -/
private theorem sLocalIdelicZetaIntegral_archBlock (χ : PontryaginDual Jₛ) (z : ℂ)
    (hz : 0 < z.re) (f : Tests) (g : InfiniteAdeleRing F → ℂ)
    (fFin : (v : S) → v.val.adicCompletion F → ℂ)
    (hf : ∀ x : SAdeleRing F S, f (Multiplicative.ofAdd x) = g x.1 * ∏ v : S, fFin v (x.2 v)) :
    sLocalIdelicZetaIntegral f (chart(χ) z) =
      archBlockZeta g (chart(χ) z) *
      ∏ v : S, localIdelicZetaIntegral
        (finiteLocalMultiplicativeTamagawaMeasure F v.val) (fFin v)
        (sLocalFiniteRestriction v (chart(χ) z)) := by
  classical
  set c := chart(χ) z
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (w : InfinitePlace F) : BorelSpace w.Completionˣ := ⟨by
    change (borel w.Completion).comap Units.val = _
    rw [← borel_comap, ← (Units.isEmbedding_val₀ (G₀ := w.Completion)).eq_induced]⟩
  let (v : S) : BorelSpace (v.val.adicCompletion F)ˣ := ⟨rfl⟩
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    (Units.isEmbedding_val₀ (G₀ := w.Completion)).secondCountableTopology
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    (Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F)).secondCountableTopology
  let (w : InfinitePlace F) : LocallyCompactSpace w.Completionˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
  let (v : S) : LocallyCompactSpace (v.val.adicCompletion F) :=
    locallyCompactSpace_adicCompletion v.val
  let (v : S) : LocallyCompactSpace (v.val.adicCompletion F)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.val.adicCompletion F)).locallyCompactSpace
  let : BorelSpace (SAdeleRing F S)ˣ := sIdeleGroup_borelSpace
  let μa := infiniteLocalMultiplicativeTamagawaMeasure F
  let μb := fun v : S ↦ finiteLocalMultiplicativeTamagawaMeasure F v.val
  let (w : InfinitePlace F) : (μa w).IsHaarMeasure :=
    infiniteLocalMultiplicativeTamagawaMeasure_isHaarMeasure w
  let (v : S) : (μb v).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v.val
  let E := (eProd).toHomeomorph.trans ((eArch).toHomeomorph.prodCongr (eFin).toHomeomorph)
  let φ (x : (SAdeleRing F S)ˣ) := f (Multiplicative.ofAdd x.val) * c (QuotientGroup.mk x)
  let A (a : (w : InfinitePlace F) → w.Completionˣ) :=
    g (fun w ↦ (a w).val) * ∏ w, sLocalInfiniteRestriction w c (a w)
  let B (v : S) (u : (v.val.adicCompletion F)ˣ) :=
    fFin v u.val * sLocalFiniteRestriction v c u
  have hχ (a : (w : InfinitePlace F) → w.Completionˣ) (b : (v : S) → (v.val.adicCompletion F)ˣ) :
      c (QuotientGroup.mk (E.symm (a, b))) = (∏ w, sLocalInfiniteRestriction w c (a w)) *
        ∏ v, sLocalFiniteRestriction v c (b v) :=
    quasiCharacter_mk_eq_prod_restrictions c a b
  have hφ (a b) : φ (E.symm (a, b)) = A a * ∏ v, B v (b v) := by
    dsimp only [φ]
    rw [hf, hχ]
    change (g (fun w ↦ (a w).val) * ∏ v, fFin v (b v).val) * _ = _
    simp only [A, B, Finset.prod_mul_distrib]
    ring
  change (∫ x, φ x ∂(((Measure.pi μa).prod (Measure.pi μb)).map E.symm)) =
    (∫ a, A a ∂(Measure.pi μa)) * ∏ v, ∫ u, B v u ∂μb v
  have hi : Integrable φ (sMultiplicativeTamagawaMeasure F S) :=
    sLocalIdelicZetaIntegral_integrable f c ⟨χ, z, hz, rfl⟩
  exact (integral_map (φ := E.symm) E.symm.measurable.aemeasurable hi.aestronglyMeasurable).trans
    (by
      change (∫ p, φ (E.symm (p.1, p.2)) ∂((Measure.pi μa).prod (Measure.pi μb))) = _
      simp_rw [hφ]
      exact (integral_prod_mul (μ := Measure.pi μa) (ν := Measure.pi μb)
        A (fun b ↦ ∏ v, B v (b v))).trans
        (congrArg₂ (· * ·) rfl (integral_fintype_prod_eq_prod B)))

/-! ### The archimedean test in mixed coordinates -/

section ArchimedeanTest

open scoped ContDiff Classical

local notation "Mixed" => mixedEmbedding.mixedSpace F
local notation "mixed" => InfiniteAdeleRing.ringEquiv_mixedSpace F

/-- The logarithm `Σ_w mult_w log ‖y_w‖` of the archimedean norm, in mixed coordinates. -/
private def mixedLogNorm (y : Mixed) : ℝ :=
  (∑ w : {w : InfinitePlace F // w.IsReal}, Real.log ‖y.1 w‖) +
    ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * Real.log ‖y.2 w‖

/-- The mixed points all of whose coordinates are nonzero. -/
private def mixedUnits : Set Mixed := {y | (∀ w, y.1 w ≠ 0) ∧ ∀ w, y.2 w ≠ 0}

/-- The mixed points with all coordinates nonzero form an open set. -/
private theorem isOpen_mixedUnits : IsOpen (mixedUnits (F := F)) := by
  have h1 : IsOpen {y : Mixed | ∀ w, y.1 w ≠ 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_ne_fun ((continuous_apply w).comp continuous_fst) continuous_const
  have h2 : IsOpen {y : Mixed | ∀ w, y.2 w ≠ 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_ne_fun ((continuous_apply w).comp continuous_snd) continuous_const
  exact h1.inter h2

/-- The logarithmic norm is smooth where all coordinates are nonzero. -/
private theorem contDiffOn_mixedLogNorm : ContDiffOn ℝ ∞ (mixedLogNorm (F := F)) mixedUnits := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.add (ContDiffAt.sum fun w _ ↦ ?_) (ContDiffAt.sum fun w _ ↦ ?_)
  · have hp : ContDiff ℝ ∞ fun y : Mixed ↦ y.1 w := by fun_prop
    exact (hp.contDiffAt.norm ℝ (hy.1 w)).log (norm_ne_zero_iff.mpr (hy.1 w))
  · have hp : ContDiff ℝ ∞ fun y : Mixed ↦ y.2 w := by fun_prop
    exact contDiffAt_const.mul
      ((hp.contDiffAt.norm ℝ (hy.2 w)).log (norm_ne_zero_iff.mpr (hy.2 w)))

/-- In adelic coordinates the logarithmic norm is `Σ_w mult_w log ‖x_w‖`. -/
private theorem mixedLogNorm_mixed (x : InfiniteAdeleRing F) :
    mixedLogNorm (mixed x) = ∑ w, (w.mult : ℝ) * Real.log ‖x w‖ := by
  classical
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w ↦ (w.mult : ℝ) * Real.log ‖x w‖), mixedLogNorm]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, w.2.mult_eq_one, Nat.cast_one, one_mul]
    simp only
    rw [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).norm_map_of_map_zero
      (map_zero _)]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, w.2.mult_eq_two]
    simp only
    rw [(InfinitePlace.Completion.isometry_extensionEmbedding w.1).norm_map_of_map_zero
      (map_zero _)]
    norm_num

/-- Each adelic coordinate is within the mixed distance of `1`. -/
private theorem norm_sub_one_le_mixed (x : InfiniteAdeleRing F) (w : InfinitePlace F) :
    ‖x w - 1‖ ≤ ‖mixed x - mixed 1‖ := by
  rw [← map_sub]
  set y := x - 1
  change ‖y w‖ ≤ _
  by_cases hw : w.IsReal
  · have h1 : ‖y w‖ = ‖(mixed y).1 ⟨w, hw⟩‖ := by
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) _).symm
    rw [h1]
    exact (norm_le_pi_norm ((mixed y).1) ⟨w, hw⟩).trans (norm_fst_le _)
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have h1 : ‖y w‖ = ‖(mixed y).2 ⟨w, hc⟩‖ := by
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      exact ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) _).symm
    rw [h1]
    exact (norm_le_pi_norm ((mixed y).2) ⟨w, hc⟩).trans (norm_snd_le _)

/-- A closed ball of radius less than `1` around the unit point consists of mixed units. -/
private theorem closedBall_subset_mixedUnits {r : ℝ} (hr : r < 1) :
    Metric.closedBall (mixed 1) r ⊆ mixedUnits (F := F) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  obtain ⟨x, rfl⟩ := (mixed).surjective y
  have hx (w : InfinitePlace F) : x w ≠ 0 := by
    intro h0
    have := (norm_sub_one_le_mixed x w).trans hy
    rw [h0, zero_sub, norm_neg, norm_one] at this
    linarith
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (map_ne_zero _).mpr (hx w.1)
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (map_ne_zero _).mpr (hx w.1)

/-- Paper: Theorem 7.1.2.3 (the converse, #7279).
Reconstruction: A bump `b` near the unit point, modulated by a smooth function `Φ` of the
logarithmic norm, is a Schwartz function in mixed coordinates. -/
private theorem exists_schwartz_bump_mul (b : ContDiffBump (mixed 1)) (hb : b.rOut < 1)
    (Φ : ℝ → ℂ) (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ G : SchwartzMap Mixed ℂ, ∀ y, G y = (b y : ℂ) * Φ (mixedLogNorm y) := by
  set g : Mixed → ℂ := fun y ↦ (b y : ℂ) * Φ (mixedLogNorm y)
  have hsupp : tsupport (fun y ↦ (b y : ℂ)) ⊆ mixedUnits (F := F) := by
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rw [b.tsupport_eq]
    exact closedBall_subset_mixedUnits hb
  have hsmooth : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ mixedUnits (F := F)
    · have h1 : ContDiffAt ℝ ∞ (fun y ↦ (b y : ℂ)) y :=
        (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun y ↦ Φ (mixedLogNorm y)) y :=
        hΦ.contDiffAt.comp y ((contDiffOn_mixedLogNorm y hy).contDiffAt
          (isOpen_mixedUnits.mem_nhds hy))
      exact h1.mul h2
    · have hy' : y ∉ tsupport (fun y ↦ (b y : ℂ)) := fun h ↦ hy (hsupp h)
      have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz
        simp only [g]
        rw [show (b z : ℂ) = 0 from hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcs : HasCompactSupport g :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  exact ⟨hcs.toSchwartzMap hsmooth, fun y ↦ rfl⟩

/-- The coordinates of a family of archimedean units. -/
def archUnitsVal (a : (w : InfinitePlace F) → w.Completionˣ) : InfiniteAdeleRing F :=
  fun w ↦ (a w).val

omit [NumberField F] in
/-- The mixed coordinates of a family of archimedean units form an inducing map. -/
private theorem isInducing_mixed_archVal :
    Topology.IsInducing fun a : (w : InfinitePlace F) → w.Completionˣ ↦ mixed (archUnitsVal a) := by
  have h1 : Topology.IsInducing (archUnitsVal (F := F)) :=
    Topology.IsInducing.piMap fun w ↦ (Units.isEmbedding_val₀ (G₀ := w.Completion)).isInducing
  exact (infiniteAdeleHomeomorphMixedSpace F).isInducing.comp h1

omit [NumberField F] in
/-- Preimages of compact sets of mixed units are compact. -/
private theorem isCompact_preimage_mixed_archVal {K : Set Mixed} (hK : IsCompact K)
    (hKU : K ⊆ mixedUnits) : IsCompact ((fun a ↦ mixed (archUnitsVal a)) ⁻¹' K) := by
  refine (isInducing_mixed_archVal.isCompact_preimage_iff ?_).mpr hK
  intro y hy
  obtain ⟨x, rfl⟩ := (mixed).surjective y
  have hx (w : InfinitePlace F) : x w ≠ 0 := by
    intro h0
    by_cases hw : w.IsReal
    · apply (hKU hy).1 ⟨w, hw⟩
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      simp [h0]
    · apply (hKU hy).2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      simp [h0]
  exact ⟨fun w ↦ Units.mk0 (x w) (hx w), rfl⟩

/-- Paper: Theorem 7.1.2.3 (the converse, #7279). Reconstruction: A smooth bump near the unit
point, of radius at most `1/2`, on whose support the product of the archimedean restrictions of
`χ` has real part greater than `1/2`. -/
theorem exists_archimedean_bump (χ : PontryaginDual Jₛ) :
    ∃ b : ContDiffBump (mixed 1), b.rOut ≤ 1 / 2 ∧ ∀ a : (w : InfinitePlace F) → w.Completionˣ,
      mixed (archUnitsVal a) ∈ Metric.closedBall (mixed 1) b.rOut →
      1 / 2 < (∏ w, sLocalInfiniteRestriction w (chart(χ) 0) (a w)).re := by
  set ψ : ((w : InfinitePlace F) → w.Completionˣ) → ℂ :=
    fun a ↦ ∏ w, sLocalInfiniteRestriction w (chart(χ) 0) (a w)
  have hψc : Continuous ψ := continuous_finsetProd _ fun w _ ↦
    (sLocalInfiniteRestriction w (chart(χ) 0)).continuous.comp (continuous_apply w)
  have hψ1 : ψ 1 = 1 := by
    simp only [ψ, Pi.one_apply, map_one, Finset.prod_const_one]
  have hnhds : {a | 1 / 2 < (ψ a).re} ∈ 𝓝 (1 : (w : InfinitePlace F) → w.Completionˣ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hψc)).mem_nhds
      (by show 1 / 2 < (ψ 1).re; rw [hψ1, Complex.one_re]; norm_num)
  rw [isInducing_mixed_archVal.nhds_eq_comap] at hnhds
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have h1 : mixed (archUnitsVal (1 : (w : InfinitePlace F) → w.Completionˣ)) = mixed 1 := rfl
  set r : ℝ := min (ε / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  refine ⟨⟨r / 2, r, by positivity, by linarith⟩, min_le_right _ _, fun a ha ↦ hVsub (hball ?_)⟩
  rw [h1]
  refine Metric.closedBall_subset_ball ?_ ha
  change r < ε
  linarith [min_le_left (ε / 2) (1 / 2)]

local notation "archIns(" w ")" => fun x ↦ (QuotientGroup.mk ((eProd).symm ((eArch).symm
  (@Pi.mulSingle _ _ _ (Classical.decEq _) w x), 1)) : Jₛ)

/-- At an archimedean place, the restriction of `chart(χ) z` is its unitary part times the
`z`-th power of the normalized local module `‖x‖^{mult}`. -/
private theorem sLocalInfiniteRestriction_chart_apply (χ : PontryaginDual Jₛ) (w : InfinitePlace F)
    (z : ℂ) (x : w.Completionˣ) :
    sLocalInfiniteRestriction w (chart(χ) z) x =
      sLocalInfiniteRestriction w (chart(χ) 0) x *
        ((‖(x : w.Completion)‖ ^ w.mult : ℝ) : ℂ) ^ z := by
  have hm := sLocalInfiniteRestriction_norm (S := S) w x
  change (((1 : PontryaginDual Jₛ) (archIns(w) x) : Circle) : ℂ) *
    ((((normₛ (archIns(w) x) : ℝ≥0) : ℝ) : ℂ)) ^ (1 : ℂ) = _ at hm
  change ((χ (archIns(w) x) : Circle) : ℂ) * ((((normₛ (archIns(w) x) : ℝ≥0) : ℝ) : ℂ)) ^ z =
    (((χ (archIns(w) x) : Circle) : ℂ) *
      ((((normₛ (archIns(w) x) : ℝ≥0) : ℝ) : ℂ)) ^ (0 : ℂ)) * _
  rw [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at hm
  rw [Complex.cpow_zero, mul_one, hm]
  congr 2

/-- The unitary part of an archimedean restriction has norm one. -/
private theorem norm_sLocalInfiniteRestriction_chart_zero (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (x : w.Completionˣ) :
    ‖sLocalInfiniteRestriction w (chart(χ) 0) x‖ = 1 := by
  change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
  rw [Complex.cpow_zero, mul_one, Circle.norm_coe]

/-- The integrand of the archimedean block of a bump at the exponent `z`. -/
def archBumpIntegrand (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1)) (z : ℂ)
    (a : (w : InfinitePlace F) → w.Completionˣ) : ℂ :=
  (b (mixed (archUnitsVal a)) : ℂ) * ∏ w, sLocalInfiniteRestriction w (chart(χ) z) (a w)

omit [NumberField F] in
/-- The mixed coordinates of archimedean units are continuous. -/
private theorem continuous_mixed_archVal :
    Continuous fun a : (w : InfinitePlace F) → w.Completionˣ ↦ mixed (archUnitsVal a) :=
  isInducing_mixed_archVal.continuous

/-- The bump composed with the mixed coordinates of archimedean units is continuous. -/
private theorem continuous_bump_mixed_archVal (b : ContDiffBump (mixed 1)) :
    Continuous fun a : (w : InfinitePlace F) → w.Completionˣ ↦ b (mixed (archUnitsVal a)) :=
  b.continuous.comp (continuous_mixed_archVal (F := F))

/-- The bump composed with the mixed coordinates of archimedean units has compact support. -/
private theorem hasCompactSupport_bump_mixed_archVal (b : ContDiffBump (mixed 1))
    (hb : b.rOut < 1) :
    HasCompactSupport fun a : (w : InfinitePlace F) → w.Completionˣ ↦ b (mixed (archUnitsVal a)) := by
  have hK := isCompact_preimage_mixed_archVal (isCompact_closedBall (mixed 1) b.rOut)
    (closedBall_subset_mixedUnits hb)
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  refine (tsupport_comp_subset_preimage (⇑b) (continuous_mixed_archVal (F := F))).trans ?_
  rw [b.tsupport_eq]

/-- The bump integrand is continuous in the units. -/
private theorem continuous_bumpIntegrand (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (z : ℂ) : Continuous (archBumpIntegrand χ b z) :=
  (Complex.continuous_ofReal.comp (continuous_bump_mixed_archVal b)).mul
    (continuous_finsetProd _ fun w _ ↦
      (sLocalInfiniteRestriction w (chart(χ) z)).continuous.comp (continuous_apply w))

/-- The bump integrand is the bump times the unitary part times the powers of the modules. -/
private theorem bumpIntegrand_eq (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1)) (z : ℂ)
    (a : (w : InfinitePlace F) → w.Completionˣ) :
    archBumpIntegrand χ b z a = (b (mixed (archUnitsVal a)) : ℂ) *
      ∏ w, (sLocalInfiniteRestriction w (chart(χ) 0) (a w) *
        ((‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult : ℝ) : ℂ) ^ z) := by
  simp only [archBumpIntegrand, sLocalInfiniteRestriction_chart_apply χ _ z]

/-- On the support of a bump of radius at most `1/2`, every coordinate has norm at most `3/2`,
so every module power with exponent in `[0, 1]` is at most `4`. -/
private theorem norm_bumpIntegrand_le (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (a : (w : InfinitePlace F) → w.Completionˣ) :
    ‖archBumpIntegrand χ b z a‖ ≤ 4 ^ Fintype.card (InfinitePlace F) * b (mixed (archUnitsVal a)) := by
  by_cases hb0 : b (mixed (archUnitsVal a)) = 0
  · rw [archBumpIntegrand, hb0]; simp
  have hin : mixed (archUnitsVal a) ∈ Metric.ball (mixed 1) b.rOut := by
    rw [← b.support_eq]; exact hb0
  rw [Metric.mem_ball, dist_eq_norm] at hin
  have hw (w : InfinitePlace F) : ‖((a w : w.Completionˣ) : w.Completion)‖ ≤ 3 / 2 := by
    have h1 := (norm_sub_one_le_mixed (archUnitsVal a) w).trans hin.le
    have h2 := norm_sub_norm_le ((a w : w.Completionˣ) : w.Completion) 1
    change ‖(archUnitsVal a) w - 1‖ ≤ _ at h1
    simp only [archUnitsVal] at h1
    rw [norm_one] at h2
    linarith
  rw [bumpIntegrand_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg,
    norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ b.nonneg
  refine le_of_le_of_eq (b := ∏ _w : InfinitePlace F, (4 : ℝ)) ?_ (by
    rw [Finset.prod_const, Finset.card_univ])
  refine Finset.prod_le_prod₀ (fun w _ ↦ norm_nonneg _) fun w _ ↦ ?_
  have hpos : 0 < ‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult :=
    pow_pos (norm_pos_iff.mpr (a w).ne_zero) _
  rw [norm_mul, norm_sLocalInfiniteRestriction_chart_zero, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hle : ‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult ≤ 9 / 4 := by
    have hm : w.mult ≤ 2 := by
      by_cases h : w.IsReal
      · rw [h.mult_eq_one]; norm_num
      · rw [(InfinitePlace.not_isReal_iff_isComplex.mp h).mult_eq_two]
    calc ‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult ≤ (3 / 2) ^ w.mult :=
          pow_le_pow_left₀ (norm_nonneg _) (hw w) _
      _ ≤ (3 / 2) ^ 2 := pow_le_pow_right₀ (by norm_num) hm
      _ = 9 / 4 := by norm_num
  rcases le_or_gt (‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult) 1 with h1 | h1
  · exact (Real.rpow_le_one hpos.le h1 hz.1).trans (by norm_num)
  · calc (‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult) ^ z.re
        ≤ (‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le hz.2
      _ ≤ 4 := by rw [Real.rpow_one]; linarith

local instance converseInfiniteBorelSpace (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
local instance converseInfiniteUnitsBorelSpace (w : InfinitePlace F) :
    BorelSpace w.Completionˣ := ⟨by
  change (borel w.Completion).comap Units.val = _
  rw [← borel_comap, ← (Units.isEmbedding_val₀ (G₀ := w.Completion)).eq_induced]⟩
local instance converseInfiniteSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
local instance converseInfiniteUnitsSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completionˣ :=
  (Units.isEmbedding_val₀ (G₀ := w.Completion)).secondCountableTopology
local instance converseInfiniteUnitsLocallyCompact (w : InfinitePlace F) :
    LocallyCompactSpace w.Completionˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
local instance converseInfiniteHaar (w : InfinitePlace F) :
    (infiniteLocalMultiplicativeTamagawaMeasure F w).IsHaarMeasure :=
  infiniteLocalMultiplicativeTamagawaMeasure_isHaarMeasure w

local notation "μ∞" => Measure.pi (infiniteLocalMultiplicativeTamagawaMeasure F)

/-- The archimedean block of the bump at the exponent `z`. -/
def archBumpZeta (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1)) (z : ℂ) : ℂ :=
  ∫ a, archBumpIntegrand χ b z a ∂μ∞

/-- The bump in the units is integrable. -/
private theorem integrable_bump_mixed_archVal (b : ContDiffBump (mixed 1)) (hb : b.rOut < 1) :
    Integrable (fun a : (w : InfinitePlace F) → w.Completionˣ ↦ b (mixed (archUnitsVal a))) μ∞ :=
  (continuous_bump_mixed_archVal b).integrable_of_hasCompactSupport
    (hasCompactSupport_bump_mixed_archVal b hb)

/-- The bump integrand is integrable for exponents with real part in `[0, 1]`. -/
private theorem integrable_bumpIntegrand (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    Integrable (archBumpIntegrand χ b z) μ∞ :=
  ((integrable_bump_mixed_archVal b (by linarith)).const_mul _).mono'
    (continuous_bumpIntegrand χ b z).aestronglyMeasurable
    (Eventually.of_forall (norm_bumpIntegrand_le χ b hb hz))

/-- The archimedean block of the bump is bounded on `0 ≤ Re z ≤ 1`. -/
theorem norm_archBumpZeta_le (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    ‖archBumpZeta χ b z‖ ≤ 4 ^ Fintype.card (InfinitePlace F) * ∫ a, b (mixed (archUnitsVal a)) ∂μ∞ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_bump_mixed_archVal b (by linarith)).const_mul _)
    (Eventually.of_forall (norm_bumpIntegrand_le χ b hb hz))

/-- The archimedean block of the bump is continuous on `0 ≤ Re z ≤ 1`. -/
private theorem continuousOn_bumpZeta (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) : ContinuousOn (archBumpZeta χ b) {z | z.re ∈ Icc (0 : ℝ) 1} := by
  refine continuousOn_of_dominated (fun z _ ↦ (continuous_bumpIntegrand χ b z).aestronglyMeasurable)
    (fun z hz ↦ Eventually.of_forall (norm_bumpIntegrand_le χ b hb hz))
    ((integrable_bump_mixed_archVal b (by linarith)).const_mul _)
    (Eventually.of_forall fun a ↦ ?_)
  have heq : (fun z ↦ archBumpIntegrand χ b z a) = fun z ↦ (b (mixed (archUnitsVal a)) : ℂ) *
      ∏ w, (sLocalInfiniteRestriction w (chart(χ) 0) (a w) *
        ((‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult : ℝ) : ℂ) ^ z) :=
    funext fun z ↦ bumpIntegrand_eq χ b z a
  rw [heq]
  refine Continuous.continuousOn (continuous_const.mul (continuous_finsetProd _ fun w _ ↦
    continuous_const.mul (continuous_id.const_cpow (Or.inl ?_))))
  exact Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr (a w).ne_zero) _).ne'

/-- Paper: Theorem 7.1.2.3 (the converse, #7279). The archimedean block of the bump does not
vanish at `0`: its real part is the integral of the bump times a function with real part above
`1/2`. -/
theorem archBumpZeta_zero_ne_zero (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) (hre : ∀ a : (w : InfinitePlace F) → w.Completionˣ,
      mixed (archUnitsVal a) ∈ Metric.closedBall (mixed 1) b.rOut →
      1 / 2 < (∏ w, sLocalInfiniteRestriction w (chart(χ) 0) (a w)).re) :
    archBumpZeta χ b 0 ≠ 0 := by
  intro h0
  have hint := integrable_bumpIntegrand χ b hb (z := 0) (by simp)
  have hre_int : ∫ a, (archBumpIntegrand χ b 0 a).re ∂μ∞ = (archBumpZeta χ b 0).re := integral_re hint
  rw [h0, Complex.zero_re] at hre_int
  have hval (a : (w : InfinitePlace F) → w.Completionˣ) : (archBumpIntegrand χ b 0 a).re =
      b (mixed (archUnitsVal a)) * (∏ w, sLocalInfiniteRestriction w (chart(χ) 0) (a w)).re := by
    rw [archBumpIntegrand, Complex.re_ofReal_mul]
  have hnonneg : 0 ≤ fun a ↦ (archBumpIntegrand χ b 0 a).re := by
    intro a
    show 0 ≤ (archBumpIntegrand χ b 0 a).re
    rw [hval]
    by_cases hb0 : b (mixed (archUnitsVal a)) = 0
    · rw [hb0, zero_mul]
    · have hin : mixed (archUnitsVal a) ∈ Metric.closedBall (mixed 1) b.rOut :=
        Metric.ball_subset_closedBall (by rw [← b.support_eq]; exact hb0)
      exact mul_nonneg b.nonneg (by linarith [hre a hin])
  have hpos : 0 < ∫ a, (archBumpIntegrand χ b 0 a).re ∂μ∞ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
      (Complex.continuous_re.comp (continuous_bumpIntegrand χ b 0)) ?_ hnonneg ?_
    · refine (hasCompactSupport_bump_mixed_archVal b (by linarith)).mono fun a ha ↦ ?_
      intro hb0
      apply ha
      change (archBumpIntegrand χ b 0 a).re = 0
      rw [hval, show b (mixed (archUnitsVal a)) = 0 from hb0, zero_mul]
    · rw [hval]
      have h1 : b (mixed (archUnitsVal (1 : (w : InfinitePlace F) → w.Completionˣ))) = 1 :=
        b.one_of_mem_closedBall (by
          rw [show mixed (archUnitsVal (1 : (w : InfinitePlace F) → w.Completionˣ)) = mixed 1 from rfl]
          exact Metric.mem_closedBall_self b.rIn_pos.le)
      rw [h1, one_mul]
      simp only [Pi.one_apply, map_one, Finset.prod_const_one, Complex.one_re]
      norm_num
  linarith

/-- Paper: Theorem 7.1.2.3 (the converse, #7279). Modulating the bump by `exp(-iT log |x|_∞)`
shifts the exponent by `-iT`. -/
private theorem bumpIntegrand_modulate (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (T : ℝ) (z : ℂ) (a : (w : InfinitePlace F) → w.Completionˣ) :
    (b (mixed (archUnitsVal a)) : ℂ) *
        Complex.exp (-((T : ℂ) * Complex.I) * (mixedLogNorm (mixed (archUnitsVal a)) : ℂ)) *
        ∏ w, sLocalInfiniteRestriction w (chart(χ) z) (a w) =
      archBumpIntegrand χ b (z - T * Complex.I) a := by
  set n : InfinitePlace F → ℝ := fun w ↦ ‖((a w : w.Completionˣ) : w.Completion)‖ ^ w.mult
    with hn_def
  have hn (w : InfinitePlace F) : ((n w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr (a w).ne_zero) _).ne'
  have hsplit (w : InfinitePlace F) :
      ((n w : ℝ) : ℂ) ^ (z - T * Complex.I) =
        ((n w : ℝ) : ℂ) ^ z * ((n w : ℝ) : ℂ) ^ (-((T : ℂ) * Complex.I)) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (hn w)]
  have hlog (w : InfinitePlace F) : Complex.log ((n w : ℝ) : ℂ) =
      (((w.mult : ℝ) * Real.log ‖((a w : w.Completionˣ) : w.Completion)‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (pow_nonneg (norm_nonneg _) _), Real.log_pow]
  have hexp : Complex.exp (-((T : ℂ) * Complex.I) * (mixedLogNorm (mixed (archUnitsVal a)) : ℂ)) =
      ∏ w, ((n w : ℝ) : ℂ) ^ (-((T : ℂ) * Complex.I)) := by
    have h1 : ∀ w, ((n w : ℝ) : ℂ) ^ (-((T : ℂ) * Complex.I)) =
        Complex.exp ((((w.mult : ℝ) * Real.log ‖((a w : w.Completionˣ) : w.Completion)‖ : ℝ) : ℂ) *
          (-((T : ℂ) * Complex.I))) := fun w ↦ by
      rw [Complex.cpow_def_of_ne_zero (hn w), hlog w]
    rw [Finset.prod_congr rfl fun w _ ↦ h1 w, ← Complex.exp_sum, mixedLogNorm_mixed]
    congr 1
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, mul_comm]
    rfl
  have hmain : archBumpIntegrand χ b (z - T * Complex.I) a = (b (mixed (archUnitsVal a)) : ℂ) *
      ∏ w, (sLocalInfiniteRestriction w (chart(χ) 0) (a w) * (((n w : ℝ) : ℂ) ^ z *
        ((n w : ℝ) : ℂ) ^ (-((T : ℂ) * Complex.I)))) := by
    rw [bumpIntegrand_eq]
    congr 1
    exact Finset.prod_congr rfl fun w _ ↦ by rw [← hsplit w]
  have hz : ∏ w, sLocalInfiniteRestriction w (chart(χ) z) (a w) =
      ∏ w, (sLocalInfiniteRestriction w (chart(χ) 0) (a w) * ((n w : ℝ) : ℂ) ^ z) :=
    Finset.prod_congr rfl fun w _ ↦ sLocalInfiniteRestriction_chart_apply χ w z (a w)
  rw [hmain, hexp, hz, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun w _ ↦ ?_)
  rw [mul_comm, mul_assoc]

/-- Paper: Theorem 7.1.2.3 (the converse, #7279). The archimedean block of the modulated bump
`b(x) Σ_j c_j exp(-i T_j log |x|_∞)` is `Σ_j c_j B(z - i T_j)`, where `B` is the block of `b`. -/
private theorem archBlockZeta_modulated (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) (c : ℕ → ℂ) (T : ℕ → ℝ) (hc : Summable fun j ↦ ‖c j‖) {z : ℂ}
    (hz : z.re ∈ Icc (0 : ℝ) 1) :
    archBlockZeta (fun x ↦ (b (mixed x) : ℂ) * ∑' j, c j *
        Complex.exp (-((T j : ℂ) * Complex.I) * (mixedLogNorm (mixed x) : ℂ))) (chart(χ) z) =
      ∑' j, c j * archBumpZeta χ b (z - T j * Complex.I) := by
  have hz' (j : ℕ) : (z - T j * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hz
  have hpt (a : (w : InfinitePlace F) → w.Completionˣ) :
      (b (mixed (archUnitsVal a)) : ℂ) * (∑' j, c j * Complex.exp (-((T j : ℂ) * Complex.I) *
        (mixedLogNorm (mixed (archUnitsVal a)) : ℂ))) * ∏ w, sLocalInfiniteRestriction w (chart(χ) z) (a w) =
      ∑' j, c j * archBumpIntegrand χ b (z - T j * Complex.I) a := by
    simp_rw [← bumpIntegrand_modulate χ b _ z a]
    rw [← tsum_mul_left, ← tsum_mul_right]
    congr 1
    funext j
    ring
  unfold archBlockZeta
  change ∫ a, (b (mixed (archUnitsVal a)) : ℂ) * (∑' j, c j * Complex.exp (-((T j : ℂ) * Complex.I) *
    (mixedLogNorm (mixed (archUnitsVal a)) : ℂ))) * ∏ w, sLocalInfiniteRestriction w (chart(χ) z) (a w)
      ∂μ∞ = _
  simp_rw [hpt]
  have hint (j : ℕ) := (integrable_bumpIntegrand χ b hb (hz' j)).const_mul (c j)
  have hsum : Summable fun j ↦ ∫ a, ‖c j * archBumpIntegrand χ b (z - T j * Complex.I) a‖ ∂μ∞ := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun a ↦ norm_nonneg _)
      (fun j ↦ ?_) (hc.mul_right (4 ^ Fintype.card (InfinitePlace F) *
        ∫ a, b (mixed (archUnitsVal a)) ∂μ∞))
    simp_rw [norm_mul]
    rw [integral_const_mul]
    gcongr
    rw [← integral_const_mul]
    exact integral_mono (integrable_bumpIntegrand χ b hb (hz' j)).norm
      ((integrable_bump_mixed_archVal b (by linarith)).const_mul _)
      (norm_bumpIntegrand_le χ b hb (hz' j))
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [integral_const_mul]
  rfl

/-- The sum `Σ_j c_j B(z - i T_j)` is continuous on `0 ≤ Re z ≤ 1`. -/
theorem continuousOn_tsum_archBumpZeta (χ : PontryaginDual Jₛ) (b : ContDiffBump (mixed 1))
    (hb : b.rOut ≤ 1 / 2) (c : ℕ → ℂ) (T : ℕ → ℝ) (hc : Summable fun j ↦ ‖c j‖) :
    ContinuousOn (fun z ↦ ∑' j, c j * archBumpZeta χ b (z - T j * Complex.I))
      {z | z.re ∈ Icc (0 : ℝ) 1} := by
  refine continuousOn_tsum (fun j ↦ ?_) (hc.mul_right (4 ^ Fintype.card (InfinitePlace F) *
    ∫ a, b (mixed (archUnitsVal a)) ∂μ∞)) fun j z hz ↦ ?_
  · refine continuousOn_const.mul ((continuousOn_bumpZeta χ b hb).comp
      (continuousOn_id.sub continuousOn_const) fun z hz ↦ ?_)
    simpa using hz
  · rw [norm_mul]
    gcongr
    exact norm_archBumpZeta_le χ b hb (by simpa using hz)

end ArchimedeanTest

/-! ### Finite local tests -/

section FiniteTests

local notation "finIns(" v ")" => fun x ↦ (QuotientGroup.mk ((eProd).symm
  (1, (eFin).symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v x))) : Jₛ)
local notation "O(" v ")" =>
  (HeightOneSpectrum.adicCompletionIntegers F v : Set (HeightOneSpectrum.adicCompletion F v))
local notation "ballTest(" v ")" => (O(v)).indicator (fun _ ↦ (1 : ℂ))
local notation "U(" v ")" => (HeightOneSpectrum.adicCompletionIntegers F v).units
local notation "μ𝔭(" v ")" => finiteLocalMultiplicativeTamagawaMeasure F v
local notation "chart𝔭[" v "," χ "]" => quasiCharacterNormTwist
  (Units.map nnNormHom.toMonoidHom : (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
  (continuous_finiteLocalModule v) ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "q(" v ")" => (Ideal.absNorm (HeightOneSpectrum.asIdeal v))

/-- Restricting a unitary chart to a finite place gives a unitary chart with the same exponent.
Copied from the private `sLocalFinite_chart` of `Ch03_IdelicZeta/Sec3.lean`. -/
private theorem converse_sLocalFinite_chart (χ : PontryaginDual Jₛ) (v : S) :
    ∃ η : PontryaginDual (v.val.adicCompletion F)ˣ, ∀ s : ℂ,
      sLocalFiniteRestriction v (chart(χ) s) = chart𝔭[v.val, η] s := by
  let h := sLocalFiniteInsertion_properties v
  let i : (v.val.adicCompletion F)ˣ →ₜ* Jₛ := ⟨⟨⟨finIns(v), h.1⟩, h.2.1⟩, h.2.2⟩
  refine ⟨χ.comp i, fun s ↦ ?_⟩
  ext1 g
  change (χ (i g) : ℂ) * ((((normₛ (i g) : ℝ≥0) : ℝ) : ℂ)) ^ s = (χ (i g) : ℂ) * _ ^ s
  have hm := sLocalFiniteRestriction_norm v g
  change ((1 : PontryaginDual Jₛ) (i g) : ℂ) * ((((normₛ (i g) : ℝ≥0) : ℝ) : ℂ)) ^ (1 : ℂ) = _ at hm
  simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using
    congrArg (fun t : ℂ ↦ (χ (i g) : ℂ) * t ^ s) hm

/-- For the discrete normalized norm, the open unit ball is the closed ball of radius the
inverse residue cardinality. Copied from the private `finite_norm_lt_one` of
`Ch03_IdelicZeta/Sec3b.lean`. -/
private theorem converse_finite_norm_lt_one (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) : ‖u.val‖ < 1 ↔ ‖u.val‖ ≤ (q(v) : ℝ)⁻¹ := by
  have hq : 1 < (q(v) : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hnorm : ‖u.val‖ = (q(v) : ℝ) ^ WithZero.log (Valued.v u.val) := by
    rw [NumberField.FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simp [u.ne_zero]),
      NNReal.coe_zpow]
    rfl
  rw [hnorm, ← zpow_neg_one, ← zpow_zero (q(v) : ℝ), zpow_lt_zpow_iff_right₀ hq,
    zpow_le_zpow_iff_right₀ hq]
  omega

/-- Changing variables by a local unit multiplies the zeta integral by its character value.
Copied from the private `finiteZeta_dilate` of `Ch03_IdelicZeta/Sec3b.lean`. -/
private theorem converse_finiteZeta_dilate (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) (c : QuasiCharacter (v.adicCompletion F)ˣ)
    (a : (v.adicCompletion F)ˣ) :
    localIdelicZetaIntegral μ𝔭(v) (fun x ↦ f (a.inv * x)) c =
      c a * localIdelicZetaIntegral μ𝔭(v) f c := by
  let : BorelSpace (v.adicCompletion F)ˣ := ⟨rfl⟩
  let : μ𝔭(v).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v
  rw [localIdelicZetaIntegral, ← integral_mul_left_eq_self (μ := μ𝔭(v)) _ a,
    localIdelicZetaIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [Units.val_mul, ← mul_assoc, a.inv_val, one_mul, map_mul]
  ring

/-- The integer ring is a compact open test set. Copied from the private `finiteBall_test` of
`Ch03_IdelicZeta/Sec3b.lean`. -/
private theorem converse_finiteBall_test (v : HeightOneSpectrum (𝓞 F)) :
    ∃ f : SchwartzBruhat (Multiplicative (v.adicCompletion F)),
      (fun x ↦ f (Multiplicative.ofAdd x)) = ballTest(v) := by
  have hcl : IsClopen O(v) :=
    ⟨Valued.isClosed_valuationSubring _, Valued.isOpen_valuationSubring _⟩
  have hc : IsCompact O(v) :=
    isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v)
  obtain ⟨f, hf⟩ := (mem_finitePlaceSchwartz_iff F v (ballTest(v))).2
    ⟨(LocallyConstant.charFn ℂ hcl).isLocallyConstant,
      hc.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hcl.1)⟩
  exact ⟨f, funext hf⟩

/-- Splitting the integer ring into integer units and a dilate of the integer ring gives the
geometric factor. Copied from the private `finiteBall_integral` of `Ch03_IdelicZeta/Sec3b.lean`. -/
private theorem converse_finiteBall_integral (v : HeightOneSpectrum (𝓞 F))
    (χ : PontryaginDual (v.adicCompletion F)ˣ)
    (p : (v.adicCompletion F)ˣ) (hp : ‖p.val‖ = (q(v) : ℝ)⁻¹) {s : ℂ} (hs : 0 < s.re) :
    (1 - chart𝔭[v, χ] s p) * localIdelicZetaIntegral μ𝔭(v) (ballTest(v)) (chart𝔭[v, χ] s) =
      ∫ u in U(v), (χ u : ℂ) ∂μ𝔭(v) := by
  classical
  let K := v.adicCompletion F
  let c := chart𝔭[v, χ] s
  let μ := μ𝔭(v)
  let B := ballTest(v)
  let : BorelSpace Kˣ := ⟨rfl⟩
  let : μ.IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v
  have hO (x : K) : x ∈ O(v) ↔ ‖x‖ ≤ 1 := by
    change Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1
    exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm
  have hU (u : Kˣ) : u ∈ U(v) ↔ ‖u.val‖ = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.trans
      Valued.toNormedField.norm_eq_one_iff.symm
  have ho := Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)
  have hk := Submonoid.units_isCompact (isCompact_iff_compactSpace.mpr
    (compactSpace_adicCompletionIntegers v (K := F)))
  let A (u : Kˣ) := (U(v) : Set Kˣ).indicator (fun t ↦ (χ t : ℂ)) u
  have hA : Integrable A μ := (integrable_indicator_iff ho.measurableSet).2
    ((continuous_subtype_val.comp χ.continuous).continuousOn.integrableOn_compact hk)
  obtain ⟨f, hf⟩ := converse_finiteBall_test v
  have hB : Integrable (fun u : Kˣ ↦ B u.val * c u) μ := by
    change Integrable (fun u : Kˣ ↦ ballTest(v) u.val * c u) μ
    rw [← hf]
    exact finiteLocalIdelicZetaIntegral_integrable v f χ hs
  have hd (u : Kˣ) : p.inv * u.val ∈ O(v) ↔ ‖u.val‖ < 1 := by
    rw [hO, Units.inv_eq_val_inv, Units.val_inv_eq_inv_val, norm_mul, norm_inv, ← div_eq_inv_mul,
      div_le_one (norm_pos_iff.mpr p.ne_zero), hp, ← converse_finite_norm_lt_one]
  have heq (u : Kˣ) : B (p.inv * u.val) * c u = B u.val * c u - A u := by
    rcases lt_trichotomy ‖u.val‖ 1 with h | h | h
    · simp only [B, A, one_mul, sub_zero, Set.indicator_of_mem ((hd u).2 h),
        Set.indicator_of_mem ((hO _).2 h.le),
        Set.indicator_of_notMem (show u ∉ U(v) from fun hu ↦ h.ne ((hU u).1 hu))]
    · have hc : c u = (χ u : ℂ) := by
        change (χ u : ℂ) * ((‖u.val‖ : ℝ) : ℂ) ^ s = _
        rw [h, Complex.ofReal_one, Complex.one_cpow, mul_one]
      simp only [B, A, one_mul, zero_mul, sub_self,
        Set.indicator_of_notMem (show p.inv * u.val ∉ O(v) from fun hx ↦ h.not_lt ((hd u).1 hx)),
        Set.indicator_of_mem ((hO _).2 h.le), Set.indicator_of_mem ((hU u).2 h), hc]
    · simp only [B, A, zero_mul, sub_self,
        Set.indicator_of_notMem (show p.inv * u.val ∉ O(v) from fun hx ↦ h.asymm ((hd u).1 hx)),
        Set.indicator_of_notMem (show u.val ∉ O(v) from fun hx ↦ h.not_ge ((hO _).1 hx)),
        Set.indicator_of_notMem (show u ∉ U(v) from fun hx ↦ h.ne' ((hU _).1 hx))]
  have he := converse_finiteZeta_dilate v B c p
  change (∫ u : Kˣ, B (p.inv * u.val) * c u ∂μ) = c p * localIdelicZetaIntegral μ B c at he
  simp_rw [heq] at he
  rw [integral_sub hB hA, show (∫ u, A u ∂μ) = _ from integral_indicator ho.measurableSet] at he
  change localIdelicZetaIntegral μ B c - _ = c p * localIdelicZetaIntegral μ B c at he
  change (1 - c p) * localIdelicZetaIntegral μ B c = _
  linear_combination he

/-- Paper: Lemma 7.1.2.2(2), p. 317, and Equation (3.3.1.25), p. 134. At an unramified finite
place the zeta integral of the integer ring is `μ(O_v^×) / (1 - χ_v(π_v) q_v^{-z})`, in the form
`(1 - χ_v(π_v) q_v^{-z}) Z_v = μ(O_v^×)`. -/
private theorem finiteIntegers_zeta (χ : PontryaginDual Jₛ) (v : S)
    (hv : SLocalUnramifiedAt χ v) {z : ℂ} (hz : 0 < z.re) :
    (1 - sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) *
      localIdelicZetaIntegral μ𝔭(v.val) (ballTest(v.val)) (sLocalFiniteRestriction v (chart(χ) z)) =
    (((μ𝔭(v.val)) (U(v.val))).toReal : ℂ) := by
  obtain ⟨η, hη⟩ := converse_sLocalFinite_chart χ v
  let K := v.val.adicCompletion F
  let : BorelSpace Kˣ := ⟨rfl⟩
  set p : Kˣ := sLocalUniformizer v with hpdef
  have hp : ‖p.val‖ = (q(v.val) : ℝ)⁻¹ :=
    norm_uniformizer_adicCompletion v.val _
      (Valued.v : Valuation (v.val.adicCompletion F)
        (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec
  have hcz (s : ℂ) (g : Kˣ) : chart𝔭[v.val, η] s g = (η g : ℂ) * ((‖g.val‖ : ℝ) : ℂ) ^ s := rfl
  have hα : sLocalUniformizerPhase χ v = (η p : ℂ) := by
    rw [sLocalUniformizerPhase, hη 0, hcz, Complex.cpow_zero, mul_one]
  have hcp : chart𝔭[v.val, η] z p = sLocalUniformizerPhase χ v *
      ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) := by
    have harg : ((q(v.val) : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_ne_zero.symm
    rw [hcz, hp, hα, Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg,
      Complex.ofReal_natCast]
  have hU : ∫ u in U(v.val), (η u : ℂ) ∂μ𝔭(v.val) =
      (((μ𝔭(v.val)) (U(v.val))).toReal : ℂ) := by
    have hone : ∀ u ∈ (U(v.val) : Set Kˣ), (η u : ℂ) = 1 := by
      intro u hu
      have h1 := hv ⟨⟨u.val, hu.1⟩, ⟨(u⁻¹ : Kˣ).val, hu.2⟩, Subtype.ext u.mul_inv,
        Subtype.ext u.inv_mul⟩
      rw [hη 0, hcz, Complex.cpow_zero, mul_one] at h1
      exact h1
    have hmeas : MeasurableSet (U(v.val) : Set Kˣ) :=
      (Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)).measurableSet
    rw [setIntegral_congr_fun hmeas hone, setIntegral_const, Measure.real_def, Complex.real_smul,
      mul_one]
  rw [hη z, ← hcp, converse_finiteBall_integral v.val η p hp hz, hU]

/-- A set integral of a function with real part above `1/2` on a set of positive finite mass
does not vanish. -/
private theorem setIntegral_ne_zero_of_half_lt_re {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {H : Set X} (hH : MeasurableSet H) (hpos : 0 < μ.real H) (hfin : μ H ≠ ⊤)
    {f : X → ℂ} (hf : IntegrableOn f H μ) (hre : ∀ x ∈ H, 1 / 2 < (f x).re) :
    ∫ x in H, f x ∂μ ≠ 0 := by
  intro h0
  have hreI := integral_re hf
  rw [h0] at hreI
  have hmono : ∫ _x in H, (1 / 2 : ℝ) ∂μ ≤ ∫ x in H, (f x).re ∂μ :=
    setIntegral_mono_on (integrableOn_const hfin) hf.re hH fun x hx ↦ (hre x hx).le
  rw [setIntegral_const] at hmono
  change _ ≤ ∫ x in H, RCLike.re (f x) ∂μ at hmono
  rw [hreI] at hmono
  simp only [smul_eq_mul, map_zero] at hmono
  nlinarith

/-- Paper: Theorem 7.1.2.3 (the converse, #7279). Reconstruction: At every finite place there is a
locally constant compactly supported test, the indicator of a small compact open subgroup of the
integer units, whose local zeta integral is a nonzero constant. -/
private theorem exists_finiteUnitTest (χ : PontryaginDual Jₛ) (u : S) :
    ∃ (h : u.val.adicCompletion F → ℂ) (κ : ℂ), κ ≠ 0 ∧ IsLocallyConstant h ∧
      HasCompactSupport h ∧ ∀ z : ℂ,
        localIdelicZetaIntegral μ𝔭(u.val) h (sLocalFiniteRestriction u (chart(χ) z)) = κ := by
  classical
  obtain ⟨η, hη⟩ := converse_sLocalFinite_chart χ u
  let K := u.val.adicCompletion F
  let : ProperSpace K := properSpace_adicCompletion u.val
  let : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  let : TotallyDisconnectedSpace Kˣ :=
    (Units.isEmbedding_val₀ (G₀ := K)).isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : BorelSpace Kˣ := ⟨rfl⟩
  let : (μ𝔭(u.val)).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure u.val
  have ho : IsOpen (U(u.val) : Set Kˣ) := Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)
  have hηc : Continuous fun x : Kˣ ↦ (η x : ℂ) := continuous_subtype_val.comp η.continuous
  have hW : {x : Kˣ | 1 / 2 < (η x : ℂ).re} ∈ 𝓝 (1 : Kˣ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hηc)).mem_nhds
      (by show 1 / 2 < ((η 1 : Circle) : ℂ).re; rw [map_one, Circle.coe_one, Complex.one_re]; norm_num)
  obtain ⟨H, hHc, hsub⟩ := exists_compact_openSubgroup_sub_mem_nhds (G := Kˣ)
    (Filter.inter_mem (ho.mem_nhds (U(u.val)).one_mem) hW)
  let V := Units.val '' (H : Set Kˣ)
  have hV : IsCompact V := hHc.image Units.continuous_val
  have hcl : IsClopen V :=
    ⟨hV.isClosed, (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).isOpenMap _ H.isOpen⟩
  have hnorm (x : Kˣ) (hx : x ∈ (H : Set Kˣ)) : ‖x.val‖ = 1 :=
    Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (hsub hx).1)
  refine ⟨V.indicator (fun _ ↦ (1 : ℂ)), ∫ x in (H : Set Kˣ), (η x : ℂ) ∂μ𝔭(u.val), ?_,
    (LocallyConstant.charFn ℂ hcl).isLocallyConstant,
    hV.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hcl.1),
    fun z ↦ ?_⟩
  · exact setIntegral_ne_zero_of_half_lt_re _ H.isOpen.measurableSet
      (ENNReal.toReal_pos (H.isOpen.measure_pos _ ⟨1, H.one_mem⟩).ne' hHc.measure_lt_top.ne)
      hHc.measure_lt_top.ne (hηc.continuousOn.integrableOn_compact hHc) fun x hx ↦ (hsub hx).2
  · rw [localIdelicZetaIntegral]
    have heq : ∀ g : Kˣ, V.indicator (fun _ ↦ (1 : ℂ)) g.val *
        sLocalFiniteRestriction u (chart(χ) z) g = (H : Set Kˣ).indicator (fun x ↦ (η x : ℂ)) g := by
      intro g
      by_cases hg : g ∈ (H : Set Kˣ)
      · rw [Set.indicator_of_mem (mem_image_of_mem _ hg), Set.indicator_of_mem hg, one_mul, hη z]
        change (η g : ℂ) * ((‖g.val‖ : ℝ) : ℂ) ^ z = _
        rw [hnorm g hg, Complex.ofReal_one, Complex.one_cpow, mul_one]
      · have : g.val ∉ V := by
          rintro ⟨x, hx, hxg⟩
          exact hg (Units.ext hxg ▸ hx)
        rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hg, zero_mul]
    simp_rw [heq]
    exact integral_indicator H.isOpen.measurableSet

end FiniteTests

/-- The slope of `1 - q^{-ε}` at `ε = 0⁺` is `log q`, so `ε / (1 - q^{-ε}) → 1 / log q`. -/
private theorem tendsto_ofReal_div_one_sub_cpow {q : ℝ} (hq : 1 < q) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) / (1 - (q : ℂ) ^ (-(ε : ℂ)))) (𝓝[>] 0)
      (𝓝 (1 / (Real.log q : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hlog : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  have hfun : (fun x : ℝ ↦ (q : ℂ) ^ (-(x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (-(Real.log q : ℂ) * x) := by
    funext x
    rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log (by linarith)]
    ring_nf
  have hg : HasDerivAt (fun x : ℝ ↦ (q : ℂ) ^ (-(x : ℂ))) (-(Real.log q : ℂ)) 0 := by
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ -(Real.log q : ℂ) * (x : ℂ)) (-(Real.log q : ℂ) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul _
    simpa using h1.cexp
  have h2 : Tendsto (fun ε : ℝ ↦ (1 - (q : ℂ) ^ (-(ε : ℂ))) / ε) (𝓝[>] 0)
      (𝓝 (Real.log q : ℂ)) := by
    have := hg.tendsto_slope_zero_right.neg
    rw [neg_neg] at this
    refine this.congr' (Eventually.of_forall fun ε ↦ ?_)
    simp only [zero_add, Complex.ofReal_zero, neg_zero, Complex.cpow_zero, Complex.real_smul]
    rw [Complex.ofReal_inv]
    ring
  have h3 := h2.inv₀ hlog
  rw [← one_div] at h3
  exact h3.congr fun ε ↦ by rw [inv_div]

/-! ### The witnessing test -/

section Assembly

open scoped ContDiff Classical

local notation "mixed" => InfiniteAdeleRing.ringEquiv_mixedSpace F

/-- The integer ring of a finite place is a locally constant, compactly supported test. -/
private theorem isLocallyConstant_hasCompactSupport_ballTest (u : S) :
    IsLocallyConstant ((u.val.adicCompletionIntegers F : Set (u.val.adicCompletion F)).indicator
      (fun _ ↦ (1 : ℂ))) ∧
    HasCompactSupport ((u.val.adicCompletionIntegers F : Set (u.val.adicCompletion F)).indicator
      (fun _ ↦ (1 : ℂ))) := by
  obtain ⟨g, hg⟩ := converse_finiteBall_test u.val
  exact (mem_finitePlaceSchwartz_iff F u.val _).mp ⟨g, congrFun hg⟩

/-- The integer units of a finite place have positive finite mass. -/
private theorem integerUnits_measure_toReal_pos (u : S) :
    0 < ((finiteLocalMultiplicativeTamagawaMeasure F u.val)
      (u.val.adicCompletionIntegers F).units).toReal := by
  let K := u.val.adicCompletion F
  let : LocallyCompactSpace K := locallyCompactSpace_adicCompletion u.val
  let : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  let : BorelSpace Kˣ := ⟨rfl⟩
  let : (finiteLocalMultiplicativeTamagawaMeasure F u.val).IsHaarMeasure :=
    finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure u.val
  have ho := Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)
  have hk := Submonoid.units_isCompact (isCompact_iff_compactSpace.mpr
    (compactSpace_adicCompletionIntegers u.val (K := F)))
  exact ENNReal.toReal_pos (ho.measure_pos _ ⟨1, Subgroup.one_mem _⟩).ne' hk.measure_lt_top.ne

/-- A Schwartz function in mixed coordinates and locally constant, compactly supported finite
factors give the test that is their pure tensor. -/
private theorem exists_tensor_test (G : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ)
    (hfun : (u : S) → u.val.adicCompletion F → ℂ)
    (hfin : ∀ u, IsLocallyConstant (hfun u) ∧ HasCompactSupport (hfun u)) :
    ∃ f : Tests, ∀ x : SAdeleRing F S,
      f (Multiplicative.ofAdd x) = G (mixed x.1) * ∏ u, hfun u (x.2 u) := by
  have hmem := (mem_archimedeanSchwartzBruhat_iff (g := fun x ↦ G (mixed x))).mpr
    ⟨G, fun x ↦ rfl⟩
  let Garch : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) := ⟨_, hmem⟩
  have hSB (u : S) : ∃ g : SchwartzBruhat (Multiplicative (u.val.adicCompletion F)),
      ∀ x, g (Multiplicative.ofAdd x) = hfun u x :=
    (mem_finitePlaceSchwartz_iff F u.val (hfun u)).mpr (hfin u)
  choose g hg using hSB
  obtain ⟨Tq, hTq⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  refine ⟨Tq (TensorProduct.tmul ℂ Garch (PiTensorProduct.tprod ℂ g)), fun x ↦ ?_⟩
  rw [hTq]
  simp only [hg]
  rfl

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (the converse, #7279).
Reconstruction: For rapidly decreasing coefficients `c_j` and ordinates `T_j`, the product test
`(b Σ_j c_j |x|_∞^{-i T_j}) ⊗ 1_{O_v} ⊗ 1_{O_w} ⊗ (1_{H_u})_{u ≠ v, w}` satisfies, on
`0 < Re z ≤ 1`, `(1 - χ_v(π_v) q_v^{-z})(1 - χ_w(π_w) q_w^{-z}) Z(f, z) = κ Σ_j c_j B(z - i T_j)`,
with `κ ≠ 0` and `B` the archimedean block of the bump `b`. -/
theorem exists_productTest_zeta_eq (χ : PontryaginDual Jₛ) (v w : S) (hvw : v ≠ w)
    (hv : SLocalUnramifiedAt χ v) (hw : SLocalUnramifiedAt χ w)
    (b : ContDiffBump (mixed 1)) (hb : b.rOut ≤ 1 / 2) (c : ℕ → ℂ) (T : ℕ → ℝ)
    (hc : ∀ k : ℕ, Summable fun j ↦ ‖c j‖ * (1 + |T j|) ^ k) :
    ∃ (f : Tests) (κ : ℂ), κ ≠ 0 ∧ ∀ z : ℂ, 0 < z.re → z.re ≤ 1 →
      (1 - sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) *
        (1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) *
        sLocalIdelicZFunction f (chart(χ) z) =
      κ * ∑' j, c j * archBumpZeta χ b (z - T j * Complex.I) := by
  let Φ : ℝ → ℂ := fun u ↦ ∑' j, c j * Complex.exp (-((T j : ℂ) * Complex.I) * u)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_tsum_cexp c T hc
  obtain ⟨G, hG⟩ := exists_schwartz_bump_mul b (by linarith) Φ hΦ
  choose hU κU hκU hLC hCS hZU using exists_finiteUnitTest χ
  let hfun : (u : S) → u.val.adicCompletion F → ℂ := fun u ↦
    if u = v ∨ u = w then
      (u.val.adicCompletionIntegers F : Set (u.val.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ))
    else hU u
  obtain ⟨f, hf⟩ := exists_tensor_test G hfun fun u ↦ by
    simp only [hfun]
    split_ifs
    · exact isLocallyConstant_hasCompactSupport_ballTest u
    · exact ⟨hLC u, hCS u⟩
  have hwmem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
  refine ⟨f, ((((finiteLocalMultiplicativeTamagawaMeasure F v.val)
      (v.val.adicCompletionIntegers F).units).toReal : ℝ) : ℂ) *
    ((((finiteLocalMultiplicativeTamagawaMeasure F w.val)
      (w.val.adicCompletionIntegers F).units).toReal : ℝ) : ℂ) * ∏ u ∈ (Finset.univ.erase v).erase w, κU u, ?_,
    fun z hz hz1 ↦ ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hκU u)
    · exact Complex.ofReal_ne_zero.mpr (integerUnits_measure_toReal_pos v).ne'
    · exact Complex.ofReal_ne_zero.mpr (integerUnits_measure_toReal_pos w).ne'
  · rw [sLocalIdelicZFunction_eq_integral f ⟨χ, z, hz, rfl⟩,
      sLocalIdelicZetaIntegral_archBlock χ z hz f (fun x ↦ G (mixed x)) hfun hf]
    have harch : archBlockZeta (fun x ↦ G (mixed x)) (chart(χ) z) =
        ∑' j, c j * archBumpZeta χ b (z - T j * Complex.I) := by
      rw [show (fun x ↦ G (mixed x)) =
          (fun x ↦ (b (mixed x) : ℂ) * Φ (mixedLogNorm (mixed x))) from funext fun x ↦ hG _]
      exact archBlockZeta_modulated χ b hb c T
        ((hc 0).congr fun j ↦ by simp) ⟨hz.le, hz1⟩
    rw [harch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ hwmem]
    have hv' : hfun v = (v.val.adicCompletionIntegers F :
        Set (v.val.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) := ite_eq_left (Or.inl rfl)
    have hw' : hfun w = (w.val.adicCompletionIntegers F :
        Set (w.val.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) := ite_eq_left (Or.inr rfl)
    have hrestZ : ∀ u ∈ (Finset.univ.erase v).erase w, localIdelicZetaIntegral
        (finiteLocalMultiplicativeTamagawaMeasure F u.val) (hfun u)
        (sLocalFiniteRestriction u (chart(χ) z)) = κU u := by
      intro u hu
      have huw : u ≠ w := (Finset.mem_erase.mp hu).1
      have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have : hfun u = hU u := ite_eq_right (by tauto)
      rw [this, hZU]
    rw [Finset.prod_congr rfl hrestZ, hv', hw']
    have hZv := finiteIntegers_zeta χ v hv hz
    have hZw := finiteIntegers_zeta χ w hw hz
    linear_combination
      ((∑' j, c j * archBumpZeta χ b (z - T j * Complex.I)) * (∏ u ∈ (Finset.univ.erase v).erase w, κU u) *
        ((1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) *
          localIdelicZetaIntegral (finiteLocalMultiplicativeTamagawaMeasure F w.val)
            ((w.val.adicCompletionIntegers F : Set (w.val.adicCompletion F)).indicator
              (fun _ ↦ (1 : ℂ))) (sLocalFiniteRestriction w (chart(χ) z)))) * hZv +
      ((∑' j, c j * archBumpZeta χ b (z - T j * Complex.I)) * (∏ u ∈ (Finset.univ.erase v).erase w, κU u) *
        ((((finiteLocalMultiplicativeTamagawaMeasure F v.val)
          (v.val.adicCompletionIntegers F).units).toReal : ℝ) : ℂ)) * hZw

end Assembly

/-! ### Residues of the witnessing test -/

section Residues

open scoped Classical

local notation "mixed" => InfiniteAdeleRing.ringEquiv_mixedSpace F

/-- For `q > 1` and `ε > 0`, `q^{-ε} ≠ 1`. -/
private theorem one_sub_ofReal_cpow_neg_ne_zero {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 < ε) :
    1 - (q : ℂ) ^ (-(ε : ℂ)) ≠ 0 := by
  intro h0
  have h1 : (q : ℂ) ^ (-(ε : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
  have h2 := congrArg norm h1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq), norm_one] at h2
  simp only [Complex.neg_re, Complex.ofReal_re] at h2
  have h3 : q ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  linarith

/-- To the right of the imaginary axis the local factor `1 - χ_w(π_w) q_w^{-z}` does not
vanish. -/
private theorem one_sub_phase_cpow_ne_zero (χ : PontryaginDual Jₛ) (w : S) {z : ℂ}
    (hz : 0 < z.re) :
    1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) ≠ 0 := by
  have hqw : (1 : ℝ) < (w.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.val
  intro h0
  have h1 : sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) = 1 :=
    (sub_eq_zero.mp h0).symm
  have h2 := congrArg norm h1
  rw [norm_mul, norm_sLocalUniformizerPhase, one_mul, norm_one,
    Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (zero_lt_one.trans hqw))] at h2
  simp only [Complex.neg_re] at h2
  have h3 : (w.val.asIdeal.absNorm : ℝ) ^ (-z.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hqw (by linarith)
  linarith

/-- Paper: Theorem 7.1.2.3, p. 322 (the converse, #7279). Let `f` satisfy
`(1 - χ_v(π_v) q_v^{-z})(1 - χ_w(π_w) q_w^{-z}) Z(f, z) = κ A(z)` on `0 < Re z ≤ 1`, with `A`
continuous there. At a pole `s` of `v` on the imaginary axis with `D(s) = 1 - χ_w(π_w) q_w^{-s} ≠ 0`
the residue of `Z(f, ·)` is `κ A(s) / (log q_v · D(s))`. -/
theorem complexResidue_zFunction_eq_of_cleared (χ : PontryaginDual Jₛ) (v w : S) (f : Tests)
    (κ : ℂ) (A : ℂ → ℂ) (hA : ContinuousOn A {z | z.re ∈ Icc (0 : ℝ) 1})
    (hZ : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 →
      (1 - sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) *
        (1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z)) *
        sLocalIdelicZFunction f (chart(χ) z) = κ * A z)
    {s : ℂ} (hs : sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s) = 1)
    (hre : s.re = 0)
    (hD : 1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s) ≠ 0) :
    complexResidue (fun z ↦ sLocalIdelicZFunction f (chart(χ) z)) s =
      κ * A s / ((Real.log (v.val.asIdeal.absNorm : ℝ) : ℂ) *
        (1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-s))) := by
  have hqv : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hqw : (1 : ℝ) < (w.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.val
  have hqv0 : ((v.val.asIdeal.absNorm : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hqv).ne'
  have hqw0 : ((w.val.asIdeal.absNorm : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hqw).ne'
  set Dw : ℂ → ℂ := fun z ↦
    1 - sLocalUniformizerPhase χ w * ((w.val.asIdeal.absNorm : ℕ) : ℂ) ^ (-z) with hDw
  have hDwc : Continuous Dw :=
    continuous_const.sub (continuous_const.mul (continuous_neg.const_cpow (Or.inl hqw0)))
  have hcast : ((v.val.asIdeal.absNorm : ℕ) : ℂ) = (((v.val.asIdeal.absNorm : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_natCast]
  -- For `ε > 0` the two factors are nonzero, and the first one is `1 - q_v^{-ε}`.
  have hfac (ε : ℝ) : sLocalUniformizerPhase χ v * ((v.val.asIdeal.absNorm : ℕ) : ℂ) ^
      (-(s + (ε : ℂ))) = (((v.val.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ (-(ε : ℂ)) := by
    rw [neg_add, Complex.cpow_add _ _ hqv0, ← mul_assoc, hs, one_mul, hcast]
  have hray := tendsto_add_ofReal_nhdsGT s
  have hevI : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- The limit of `ε Z(s + ε)`.
  have hAlim : Tendsto (fun ε : ℝ ↦ A (s + ε)) (𝓝[>] 0) (𝓝 (A s)) := by
    have hcw : ContinuousWithinAt A {z | z.re ∈ Icc (0 : ℝ) 1} s :=
      hA s (by simp [hre])
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hray.mono_right nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [hevI] with ε hε
    simp only [Complex.add_re, hre, Complex.ofReal_re, zero_add]
    exact ⟨hε.1.le, hε.2.le⟩
  have hVlim := tendsto_ofReal_div_one_sub_cpow hqv
  have hWlim : Tendsto (fun ε : ℝ ↦ (Dw (s + ε))⁻¹) (𝓝[>] 0) (𝓝 (Dw s)⁻¹) :=
    ((hDwc.tendsto s).comp (hray.mono_right nhdsWithin_le_nhds)).inv₀ hD
  have hlim := ((tendsto_const_nhds (x := κ)).mul hAlim).mul hVlim |>.mul hWlim
  refine complexResidue_eq_of_tendsto_ray
    ((sLocalIdelicZFunction_meromorphic f χ) (mem_univ s)).meromorphicAt ?_
  have hval : κ * A s * (1 / (Real.log (v.val.asIdeal.absNorm : ℝ) : ℂ)) * (Dw s)⁻¹ =
      κ * A s / ((Real.log (v.val.asIdeal.absNorm : ℝ) : ℂ) * Dw s) := by
    field_simp
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [hevI] with ε hε
  have hZε := hZ (s + ε) (by simp [hre, hε.1]) (by simp [hre, hε.2.le])
  rw [hfac ε] at hZε
  have h1 := one_sub_ofReal_cpow_neg_ne_zero hqv hε.1
  have h2 : Dw (s + ε) ≠ 0 := one_sub_phase_cpow_ne_zero χ w (by simp [hre, hε.1])
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
  change (1 - (((v.val.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ (-(ε : ℂ))) * Dw (s + ε) *
    sLocalIdelicZFunction f (chart(χ) (s + ε)) = κ * A (s + ε) at hZε
  have hZsol : sLocalIdelicZFunction f (chart(χ) (s + ε)) =
      κ * A (s + ε) / ((1 - (((v.val.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ (-(ε : ℂ))) * Dw (s + ε)) := by
    rw [← hZε]
    field_simp
  rw [hZsol]
  field_simp

end Residues

end Sep

end RiemannMasullo.Isolated
