module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec2a
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import RiemannMasullo.ForMathlib.Analysis.InnerProductSpace.Subspace
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.Prod

/-! # Strong continuity and the Hilbert-space isotypic transform -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal InnerProductSpace NNReal

section Regular

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Paper: Definition 7.3.1.1, p. 327. The space of the regular representation
consists of complex square-integrable functions modulo equality almost everywhere.
Deviation: Mathlib's inner product is conjugate-linear in the first slot.
The paper uses the swapped order, as made explicit in `regularL2_inner`. -/
abbrev RegularL2 (ν : Measure G) := Lp ℂ 2 ν

/-- Paper: Definition 7.3.1.1, p. 327. Swapping the arguments of Mathlib's inner
product gives the integral of the first function times the conjugate of the second. -/
theorem regularL2_inner (ν : Measure G) (f h : RegularL2 ν) :
    ⟪h, f⟫_ℂ = ∫ x, f x * star (h x) ∂ν := by
  rfl

variable (ν : Measure G) [hν : ν.IsHaarMeasure]

include hν

/-- Paper: Lemma 7.3.1.3, p. 328. Haar measure is regular. -/
theorem regularL2_haar_regular : ν.Regular := by infer_instance

/-- Paper: Lemma 7.3.1.3, p. 328. Haar measure is Radon, expressed by inner
regularity by compact sets together with finiteness on compact sets. -/
theorem regularL2_haar_radon : ν.InnerRegular ∧ IsFiniteMeasureOnCompacts ν :=
  ⟨inferInstance, inferInstance⟩

/-- Paper: Lemma 7.3.1.3, p. 328. Haar measure on the second-countable group is
sigma-finite. -/
theorem regularL2_haar_sigmaFinite : SigmaFinite ν := by infer_instance

/-- Paper: Remark 7.3.1.4, p. 328. A continuous compactly supported function
is square-integrable. -/
theorem regularL2_memLp_compactlySupported (f : G →C_c ℂ) :
    MemLp (f : G → ℂ) 2 ν := by
  exact f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- Paper: Remark 7.3.1.4, p. 328. A compactly supported continuous function is
determined everywhere by its Haar L² class. -/
theorem regularL2_compactlySupported_injective :
    Injective (fun f : G →C_c ℂ ↦ (regularL2_memLp_compactlySupported ν f).toLp f) := by
  intro f g h
  exact DFunLike.coe_injective
    (Measure.eq_of_ae_eq ((MemLp.toLp_eq_toLp_iff _ _).mp h) f.continuous g.continuous)

/-- Paper: Remark 7.3.1.4, p. 328. Classes of continuous compactly
supported functions are dense in Haar L². -/
theorem regularL2_compactlySupported_dense :
    DenseRange (fun f : G →C_c ℂ ↦ (regularL2_memLp_compactlySupported ν f).toLp f) := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  obtain ⟨g, hs, hdist, hc, hg⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε.ne'
  let k : G →C_c ℂ := ⟨⟨g, hc⟩, hs⟩
  refine ⟨hg.toLp g, ⟨k, rfl⟩, ?_⟩
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]

/-- Paper: Lemma 7.3.1.5(1), p. 328. The Haar L² space is separable. -/
theorem regularL2_separable : SeparableSpace (RegularL2 ν) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Paper: Lemma 7.3.1.5(2), p. 328. Left translation on Haar L² is precomposition
with multiplication by the inverse group element, extending the action in (7.3.1.4), p. 328. -/
def regularTranslate (g : G) (f : RegularL2 ν) : RegularL2 ν :=
  DomMulAct.mk g⁻¹ • f

/-- Paper: Lemma 7.3.1.5(2), p. 328. The representative of the L² left translate
agrees almost everywhere with the inverse-translation formula in (7.3.1.4), p. 328. -/
theorem regularTranslate_ae_eq (g : G) (f : RegularL2 ν) :
    (regularTranslate ν g f : G → ℂ) =ᵐ[ν] fun x ↦ f (g⁻¹ * x) := by
  exact DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g⁻¹) f

private theorem regularTranslate_toLp_ae_eq (g : G) (f : G →C_c ℂ) :
    (regularTranslate ν g ((regularL2_memLp_compactlySupported ν f).toLp f) : G → ℂ)
      =ᵐ[ν] fun x ↦ f (g⁻¹ * x) := by
  exact ((regularL2_memLp_compactlySupported ν f).comp_measurePreserving
    (measurePreserving_mul_left ν g⁻¹)).coeFn_toLp

private theorem eq_regularTranslate_of_compactlySupported (g : G)
    (T : RegularL2 ν →L[ℂ] RegularL2 ν)
    (hT : ∀ f : G →C_c ℂ, (T ((regularL2_memLp_compactlySupported ν f).toLp f) : G → ℂ)
      =ᵐ[ν] fun x ↦ f (g⁻¹ * x)) (u : RegularL2 ν) : T u = regularTranslate ν g u := by
  refine (regularL2_compactlySupported_dense ν).induction_on u
    (isClosed_eq T.continuous (continuous_const_smul (DomMulAct.mk g⁻¹))) ?_
  intro f
  exact Lp.ext ((hT f).trans (regularTranslate_toLp_ae_eq ν g f).symm)

/-- Paper: Lemma 7.3.1.5(2), p. 328. Translation extends to a unique strongly
continuous linear action on Haar L². Its values on compactly supported
continuous functions agree almost everywhere with the original formula. -/
theorem existsUnique_regularL2_action :
    ∃! ρ : G →* (RegularL2 ν →L[ℂ] RegularL2 ν),
      (∀ f : RegularL2 ν, Continuous fun g ↦ ρ g f) ∧
      ∀ (g : G) (f : G →C_c ℂ),
        (ρ g ((regularL2_memLp_compactlySupported ν f).toLp f) : G → ℂ)
          =ᵐ[ν] fun x ↦ f (g⁻¹ * x) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let ρ : G →* (RegularL2 ν →L[ℂ] RegularL2 ν) :=
    { toFun := fun g ↦
        (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹)).toContinuousLinearMap
      map_one' := by
        ext f : 1
        change DomMulAct.mk (1 : G)⁻¹ • f = f
        simp
      map_mul' := by
        intro g h
        ext f : 1
        change DomMulAct.mk (g * h)⁻¹ • f = DomMulAct.mk g⁻¹ • DomMulAct.mk h⁻¹ • f
        rw [mul_inv_rev, DomMulAct.mk_mul]
        exact (inferInstance : MulAction Gᵈᵐᵃ (RegularL2 ν)).mul_smul _ _ _ }
  refine ⟨ρ, ⟨fun f ↦ ?_, regularTranslate_toLp_ae_eq ν⟩, ?_⟩
  · exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
  · intro σ hσ
    ext g f : 2
    exact eq_regularTranslate_of_compactlySupported ν g (σ g) (hσ.2 g) f

/-- Paper: Lemma 7.3.1.5(2), p. 328. The regular representation uses the unique
strongly continuous extension of translation from compactly supported functions. -/
def regularL2Action : G →* (RegularL2 ν →L[ℂ] RegularL2 ν) :=
  Classical.choose (existsUnique_regularL2_action ν).exists

/-- Paper: Lemma 7.3.1.5(2), p. 328. The extended action agrees with
measure-preserving precomposition on every L² class. -/
theorem regularL2Action_apply (g : G) (f : RegularL2 ν) :
    regularL2Action ν g f = regularTranslate ν g f := by
  exact eq_regularTranslate_of_compactlySupported ν g _
    ((existsUnique_regularL2_action ν).exists.choose_spec.2 g) f

/-- Paper: Lemma 7.3.1.5(2), p. 328. Left translations preserve the Hermitian
inner product as in (7.3.1.5). The inverse translation formula follows separately from
the group action law for `regularL2Action`. -/
theorem regularL2Action_inner (g : G) (f h : RegularL2 ν) :
    ⟪regularL2Action ν g f, regularL2Action ν g h⟫_ℂ = ⟪f, h⟫_ℂ := by
  rw [regularL2Action_apply, regularL2Action_apply]
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹)).inner_map_map f h

/-- Paper: Lemma 7.3.1.5(3), p. 328. Composing the regular representation
with a continuous section of the module gives a strongly continuous
one-parameter group of unitary operators. -/
theorem regularL2Action_section (m : G →ₜ* ℝ≥0ˣ) (_hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (_hτ : RightInverse τ m) :
    (∀ f : RegularL2 ν, Continuous fun t ↦ ((regularL2Action ν).comp τ.toMonoidHom) t f) ∧
    ∀ (t : ℝ≥0ˣ) (f h : RegularL2 ν),
      ⟪regularL2Action ν (τ t) f, regularL2Action ν (τ t) h⟫_ℂ = ⟪f, h⟫_ℂ := by
  exact ⟨fun f ↦ ((existsUnique_regularL2_action ν).exists.choose_spec.1 f).comp τ.continuous,
    fun t ↦ regularL2Action_inner ν (τ t)⟩

/-- Paper: Remark 7.3.1.6, p. 329. The regular Hilbert space of a group with
surjective module is infinite dimensional. -/
theorem regularL2_infiniteDimensional (m : G →ₜ* ℝ≥0ˣ) (_hm : IsModulation m)
    (_hsurj : Surjective m) : ¬ FiniteDimensional ℂ (RegularL2 ν) := by
  let e : ℝ ≃ₜ ℝ≥0ˣ :=
    Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let a : ℕ → ℝ := fun n ↦ (2 * n : ℝ) * Real.log 2
  let b : ℕ → ℝ := fun n ↦ (2 * n + 1 : ℝ) * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hab : ∀ n, a n < b n := fun n ↦
    mul_lt_mul_of_pos_right (by linarith) hlog
  let U : ℕ → Set G := fun n ↦ m ⁻¹' (e '' Ioo (a n) (b n))
  have hopen : ∀ n, IsOpen (U n) := fun n ↦
    (e.isOpen_image.mpr isOpen_Ioo).preimage m.continuous
  have hmeas : ∀ n, MeasurableSet (U n) := fun n ↦ (hopen n).measurableSet
  have hne : ∀ n, (U n).Nonempty := fun n ↦ by
    obtain ⟨t, ht⟩ := (nonempty_Ioo.mpr (hab n)).image e
    obtain ⟨g, rfl⟩ := _hsurj t
    exact ⟨g, ht⟩
  have hfin : ∀ n, ν (U n) ≠ ∞ := fun n ↦ by
    have hK : IsCompact (m ⁻¹' (e '' Icc (a n) (b n))) :=
      _hm.1.isCompact_preimage (isCompact_Icc.image e.continuous)
    exact ((measure_mono (preimage_mono (image_mono Ioo_subset_Icc_self))).trans_lt
      hK.measure_lt_top).ne
  have hpos : ∀ n, 0 < ν (U n) := fun n ↦ (hopen n).measure_pos ν (hne n)
  have hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    refine (Set.disjoint_image_of_injective e.injective ?_).preimage m
    refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hba : b i < a j := mul_lt_mul_of_pos_right (by linarith) hlog
      linarith [hi.2, hj.1]
    · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hba : b j < a i := mul_lt_mul_of_pos_right (by linarith) hlog
      linarith [hj.2, hi.1]
  let v : ℕ → RegularL2 ν := fun n ↦ indicatorConstLp 2 (hmeas n) (hfin n) (1 : ℂ)
  have hv_ne : ∀ n, v n ≠ 0 := by
    intro n hn
    have hinner : ⟪v n, v n⟫_ℂ = (ν.real (U n) : ℂ) := by
      simpa [v] using L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
        (hmeas n) (hmeas n) (hfin n) (hfin n)
    rw [hn, inner_zero_left] at hinner
    have hreal : ν.real (U n) = 0 := by exact_mod_cast hinner.symm
    exact (ENNReal.toReal_pos (hpos n).ne' (hfin n)).ne' hreal
  have hv_ortho : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    simpa [v, (hdisj hij).inter_eq] using L2.inner_indicatorConstLp_one_indicatorConstLp_one
      (𝕜 := ℂ) (hmeas i) (hmeas j) (hfin i) (hfin j)
  have hli : LinearIndependent ℂ v :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_ortho
  intro _
  exact Module.Finite.not_linearIndependent_of_infinite v hli

section Unitary
omit hν

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "U" => H ≃ₗᵢ[ℂ] H

local instance instUnitaryStrongTopologySec3a : TopologicalSpace U :=
  TopologicalSpace.induced (fun u : U ↦ (u : H → H)) inferInstance


/-- Paper: Remark 7.3.1.6, p. 328. Multiplication and inversion on the unitary
group are continuous for pointwise norm convergence on vectors. -/
theorem strongUnitary_isTopologicalGroup : IsTopologicalGroup U := by
  have hev (x : H) : Continuous fun u : U ↦ u x :=
    (continuous_apply x).comp continuous_induced_dom
  have hmul : Continuous fun p : U × U ↦ p.1 * p.2 := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro x
    rw [continuous_iff_continuousAt]
    intro ⟨u₀, v₀⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hle (p : U × U) :
        ‖(p.1 * p.2) x - (u₀ * v₀) x‖ ≤ ‖p.2 x - v₀ x‖ + ‖p.1 (v₀ x) - u₀ (v₀ x)‖ := by
      calc ‖(p.1 * p.2) x - (u₀ * v₀) x‖
          = ‖p.1 (p.2 x - v₀ x) + (p.1 (v₀ x) - u₀ (v₀ x))‖ := by
            simp only [LinearIsometryEquiv.coe_mul, comp_apply, map_sub, sub_add_sub_cancel]
        _ ≤ ‖p.1 (p.2 x - v₀ x)‖ + ‖p.1 (v₀ x) - u₀ (v₀ x)‖ := norm_add_le _ _
        _ = ‖p.2 x - v₀ x‖ + ‖p.1 (v₀ x) - u₀ (v₀ x)‖ := by rw [p.1.norm_map]
    have ht1 : Tendsto (fun p : U × U ↦ ‖p.2 x - v₀ x‖) (nhds (u₀, v₀)) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hev x).comp continuous_snd).continuousAt
    have ht2 : Tendsto (fun p : U × U ↦ ‖p.1 (v₀ x) - u₀ (v₀ x)‖) (nhds (u₀, v₀)) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hev (v₀ x)).comp continuous_fst).continuousAt
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (by simpa using ht1.add ht2)
  have hinv : Continuous fun u : U ↦ u⁻¹ := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro x
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have heq (u : U) : ‖u⁻¹ x - u₀⁻¹ x‖ = ‖u (u₀⁻¹ x) - u₀ (u₀⁻¹ x)‖ := by
      calc ‖u⁻¹ x - u₀⁻¹ x‖
          = ‖u (u⁻¹ x - u₀⁻¹ x)‖ := (u.norm_map _).symm
        _ = ‖u₀ (u₀⁻¹ x) - u (u₀⁻¹ x)‖ := by
            simp only [map_sub, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
        _ = ‖u (u₀⁻¹ x) - u₀ (u₀⁻¹ x)‖ := norm_sub_rev _ _
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hev (u₀⁻¹ x)).continuousAt).congr
      fun u ↦ (heq u).symm
  exact { continuous_mul := hmul, continuous_inv := hinv }

private theorem exists_orthonormal_seq_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℂ H) : ∃ v : ℕ → H, Orthonormal ℂ v := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Infinite ι := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have := Fintype.ofFinite ι
    let coeLin : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] (ι → ℂ) :=
      { toFun := fun x ↦ (x : ι → ℂ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ (lp (fun _ : ι ↦ ℂ) 2) :=
      Module.Finite.of_injective coeLin fun _ _ hxy ↦ lp.ext hxy
    exact hinf (Module.Finite.equiv b.repr.symm.toLinearEquiv)
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  exact ⟨fun n ↦ b (e n), ⟨fun n ↦ b.orthonormal.1 (e n),
    fun m n hmn ↦ b.orthonormal.2 (e.injective.ne hmn)⟩⟩

private theorem tendsto_inner_zero_of_orthonormal {v : ℕ → H} (hv : Orthonormal ℂ v) (x : H) :
    Tendsto (fun n ↦ ⟪v n, x⟫_ℂ) atTop (nhds 0) := by
  have hsq : Tendsto (fun n ↦ ‖⟪v n, x⟫_ℂ‖ ^ 2) atTop (nhds 0) :=
    (hv.inner_products_summable x).tendsto_atTop_zero
  have hnorm : Tendsto (fun n ↦ ‖⟪v n, x⟫_ℂ‖) atTop (nhds 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Paper: Remark 7.3.1.6, p. 328. On the full group of invertible bounded
operators, inversion is discontinuous in the strong topology in infinite dimension. -/
theorem strongGL_not_continuousInv (_hinf : ¬ FiniteDimensional ℂ H) :
    letI : TopologicalSpace (H ≃L[ℂ] H) :=
      TopologicalSpace.induced (fun A : H ≃L[ℂ] H ↦ (A : H → H)) inferInstance
    ¬ Continuous (fun A : H ≃L[ℂ] H ↦ A.symm) := by
  let : TopologicalSpace (H ≃L[ℂ] H) :=
    TopologicalSpace.induced (fun A : H ≃L[ℂ] H ↦ (A : H → H)) inferInstance
  intro hcont
  obtain ⟨v, hv⟩ := exists_orthonormal_seq_of_not_finiteDimensional _hinf
  let c (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹
  have hc0 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  let P (n : ℕ) : H →L[ℂ] H := (innerSL ℂ (v n)).smulRight (v n)
  let T (n : ℕ) : H →L[ℂ] H := ContinuousLinearMap.id ℂ H + (c n - 1) • P n
  let S (n : ℕ) : H →L[ℂ] H := ContinuousLinearMap.id ℂ H + (n : ℂ) • P n
  have hPP (n : ℕ) (x : H) : P n (P n x) = P n x := by
    simp [P, hv.1 n]
  let A (n : ℕ) : H ≃L[ℂ] H :=
    { T n with
      invFun := S n
      left_inv := fun x ↦ by
        change S n (T n x) = x
        have h1 : S n (T n x) = x + (c n - 1) • P n x + (n : ℂ) • (P n x + (c n - 1) • P n x) := by
          simp [S, T, hPP]
        rw [h1]
        have hcoeff : (c n - 1) + (n : ℂ) + (n : ℂ) * (c n - 1) = 0 := by
          simp only [c]; field_simp [hc0 n]; ring
        calc x + (c n - 1) • P n x + (n : ℂ) • (P n x + (c n - 1) • P n x)
            = x + ((c n - 1) + (n : ℂ) + (n : ℂ) * (c n - 1)) • P n x := by
              rw [smul_add, smul_smul]; module
          _ = x := by rw [hcoeff, zero_smul, add_zero]
      right_inv := fun x ↦ by
        change T n (S n x) = x
        have h1 : T n (S n x) = x + (n : ℂ) • P n x + (c n - 1) • (P n x + (n : ℂ) • P n x) := by
          simp [S, T, hPP]
        rw [h1]
        have hcoeff : (n : ℂ) + (c n - 1) + (c n - 1) * (n : ℂ) = 0 := by
          simp only [c]; field_simp [hc0 n]; ring
        calc x + (n : ℂ) • P n x + (c n - 1) • (P n x + (n : ℂ) • P n x)
            = x + ((n : ℂ) + (c n - 1) + (c n - 1) * (n : ℂ)) • P n x := by
              rw [smul_add, smul_smul]; module
          _ = x := by rw [hcoeff, zero_smul, add_zero]
      continuous_toFun := (T n).continuous
      continuous_invFun := (S n).continuous }
  have hA_tendsto : Tendsto A atTop (nhds (ContinuousLinearEquiv.refl ℂ H)) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro x
    change Tendsto (fun n ↦ x + (c n - 1) • (⟪v n, x⟫_ℂ • v n)) atTop (nhds x)
    have hzero : Tendsto (fun n ↦ (c n - 1) • (⟪v n, x⟫_ℂ • v n)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_inner_zero_of_orthonormal hv x))
      rw [norm_smul, norm_smul, hv.1 n, mul_one]
      have hle : ‖c n - 1‖ ≤ 1 := by
        have h1 : (c n - 1 : ℂ) = (-((n : ℝ) / ((n : ℝ) + 1)) : ℝ) := by
          push_cast [c]; field_simp [hc0 n]; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hzero
  have hsum_v : Summable (fun n : ℕ ↦ c n • v n) := by
    refine (summable_iff_summable_sq_norm_of_orthogonal (𝕜 := ℂ) ?_).2 ?_
    · intro m n hmn
      rw [inner_smul_left, inner_smul_right, hv.2 hmn, mul_zero, mul_zero]
    · have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
        simpa [Function.comp_def, Nat.cast_succ] using
          (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
      refine hp.congr fun n ↦ ?_
      rw [norm_smul, hv.1 n, mul_one]
      have hcn : ‖c n‖ = ((n : ℝ) + 1)⁻¹ := by
        have : c n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast [c]; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hcn, one_div, inv_pow]
  let x : H := ∑' n : ℕ, c n • v n
  have hinner_x (n : ℕ) : ⟪v n, x⟫_ℂ = c n := by
    have h := (innerSL ℂ (v n)).hasSum hsum_v.hasSum
    have hsingle : HasSum (fun k : ℕ ↦ innerSL ℂ (v n) (c k • v k)) (c n) := by
      have heq : (fun k : ℕ ↦ innerSL ℂ (v n) (c k • v k)) =
          fun k ↦ if k = n then c n else 0 := by
        funext k
        by_cases hk : k = n
        · subst hk; simp [innerSL_apply_apply, hv.1 k]
        · simp [hk, innerSL_apply_apply, hv.2 (Ne.symm hk)]
      rw [heq]
      exact hasSum_ite_eq n (c n)
    exact h.unique hsingle
  have hinv_tendsto : Tendsto (fun n ↦ (A n).symm x) atTop (nhds x) := by
    have h1 := (hcont.tendsto (ContinuousLinearEquiv.refl ℂ H)).comp hA_tendsto
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at h1
    simpa using h1 x
  have hdiff_zero : Tendsto (fun n ↦ ‖(A n).symm x - x‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ hinv_tendsto.sub tendsto_const_nhds)
  have hdiff_val (n : ℕ) : ‖(A n).symm x - x‖ = (n : ℝ) / ((n : ℝ) + 1) := by
    have hsub : (A n).symm x - x = ((n : ℂ) * c n) • v n := by
      change x + (n : ℂ) • (⟪v n, x⟫_ℂ • v n) - x = _
      rw [add_sub_cancel_left, hinner_x n, smul_smul]
    rw [hsub, norm_smul, hv.1 n, mul_one]
    have hval : (n : ℂ) * c n = (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast [c, div_eq_mul_inv]; rfl
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hdiff_one : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hinv
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]; ring
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique hdiff_zero (hdiff_one.congr fun n ↦ (hdiff_val n).symm)
  norm_num at h01

private theorem strongUnitary_tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → U} {u : U} :
    Tendsto f l (nhds u) ↔ ∀ x : H, Tendsto (fun i ↦ f i x) l (nhds (u x)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private theorem strongUnitary_continuous_apply (x : H) : Continuous (fun u : U ↦ u x) :=
  (continuous_apply x).comp continuous_induced_dom

private theorem strongUnitary_continuous_symm : Continuous (fun u : U ↦ u.symm) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, strongUnitary_tendsto_iff]
  intro x
  have h1 : Tendsto (fun u : U ↦ u (u₀.symm x)) (nhds u₀) (nhds x) := by
    simpa using (strongUnitary_continuous_apply (u₀.symm x)).tendsto u₀
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with u hu
  rw [dist_eq_norm] at hu ⊢
  have hnorm : ‖u.symm x - u₀.symm x‖ = ‖u (u₀.symm x) - x‖ := by
    calc ‖u.symm x - u₀.symm x‖ = ‖u (u.symm x - u₀.symm x)‖ := (u.norm_map _).symm
      _ = ‖x - u (u₀.symm x)‖ := by rw [map_sub, u.apply_symm_apply]
      _ = ‖u (u₀.symm x) - x‖ := norm_sub_rev _ _
  rwa [hnorm]

/-- Paper: Remark 7.3.1.6, p. 329. For a separable Hilbert space the strong
unitary group is second countable and admits a compatible complete metric. -/
theorem strongUnitary_polish [SeparableSpace H] : PolishSpace U := by
  let h : ℕ → H := denseSeq H
  let φ : U → (ℕ → H × H) := fun u n ↦ (u (h n), u.symm (h n))
  have hcont : Continuous φ :=
    continuous_pi fun n ↦
      (strongUnitary_continuous_apply (h n)).prodMk
        ((strongUnitary_continuous_apply (h n)).comp strongUnitary_continuous_symm)
  have hind : Topology.IsInducing φ := by
    rw [Topology.isInducing_iff_nhds]
    intro u₀
    refine le_antisymm (hcont.tendsto u₀).le_comap (tendsto_id'.mp ?_)
    rw [strongUnitary_tendsto_iff]
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hxn⟩ :=
      (denseRange_denseSeq H).exists_dist_lt x (by positivity : (0 : ℝ) < ε / 3)
    have hcomp : Tendsto (fun u : U ↦ u (h n)) (comap φ (nhds (φ u₀))) (nhds (u₀ (h n))) :=
      ((continuous_fst.comp (continuous_apply n)).tendsto (φ u₀)).comp tendsto_comap
    filter_upwards [Metric.tendsto_nhds.mp hcomp (ε / 3) (by positivity)] with u hu
    calc dist (u x) (u₀ x)
        ≤ dist (u x) (u (h n)) + dist (u (h n)) (u₀ (h n)) + dist (u₀ (h n)) (u₀ x) :=
          dist_triangle4 _ _ _ _
      _ = dist x (h n) + dist (u (h n)) (u₀ (h n)) + dist (h n) x := by
          rw [u.isometry.dist_eq, u₀.isometry.dist_eq]
      _ = dist x (h n) + dist (u (h n)) (u₀ (h n)) + dist x (h n) := by rw [dist_comm (h n) x]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hinj : Injective φ := by
    intro u v huv
    apply LinearIsometryEquiv.ext
    intro x
    exact congrFun ((denseRange_denseSeq H).equalizer u.continuous v.continuous
      (funext fun n ↦ congrArg Prod.fst (congrFun huv n))) x
  have hclosed : IsClosed (range φ) := by
    refine IsSeqClosed.isClosed fun seq p hseq hp ↦ ?_
    choose u hu using hseq
    have hconv (n : ℕ) :
        Tendsto (fun k ↦ u k (h n)) atTop (nhds (p n).1) ∧
        Tendsto (fun k ↦ (u k).symm (h n)) atTop (nhds (p n).2) := by
      have h1 : Tendsto (fun k ↦ φ (u k) n) atTop (nhds (p n)) := by
        have := (tendsto_pi_nhds.mp hp n)
        simpa only [hu] using this
      exact ⟨continuous_fst.continuousAt.tendsto.comp h1,
        continuous_snd.continuousAt.tendsto.comp h1⟩
    have hcauchy_of (f : ℕ → U) (hf : ∀ n, CauchySeq (fun k ↦ f k (h n))) (x : H) :
        CauchySeq (fun k ↦ f k x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hxn⟩ :=
        (denseRange_denseSeq H).exists_dist_lt x (by positivity : (0 : ℝ) < ε / 3)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hf n) (ε / 3) (by positivity)
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      calc dist (f j x) (f k x)
          ≤ dist (f j x) (f j (h n)) + dist (f j (h n)) (f k (h n)) +
              dist (f k (h n)) (f k x) := dist_triangle4 _ _ _ _
        _ = dist x (h n) + dist (f j (h n)) (f k (h n)) + dist (h n) x := by
            rw [(f j).isometry.dist_eq, (f k).isometry.dist_eq]
        _ = dist x (h n) + dist (f j (h n)) (f k (h n)) + dist x (h n) := by
            rw [dist_comm (h n) x]
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hN j hj k hk]
        _ = ε := by ring
    have hS_ex (x : H) : ∃ y : H, Tendsto (fun k ↦ u k x) atTop (nhds y) :=
      cauchySeq_tendsto_of_complete (hcauchy_of u (fun n ↦ (hconv n).1.cauchySeq) x)
    have hT_ex (x : H) : ∃ y : H, Tendsto (fun k ↦ (u k).symm x) atTop (nhds y) :=
      cauchySeq_tendsto_of_complete
        (hcauchy_of (fun k ↦ (u k).symm) (fun n ↦ (hconv n).2.cauchySeq) x)
    choose S hS using hS_ex
    choose T hT using hT_ex
    have hST (x : H) : S (T x) = x := by
      have h0 : Tendsto (fun k ↦ ‖S (T x) - u k (T x)‖ + ‖T x - (u k).symm x‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ ‖S (T x) - u k (T x)‖) atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp
            (sub_self (S (T x)) ▸ tendsto_const_nhds.sub (hS (T x)))
        have h2 : Tendsto (fun k ↦ ‖T x - (u k).symm x‖) atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp
            (sub_self (T x) ▸ tendsto_const_nhds.sub (hT x))
        simpa only [add_zero] using h1.add h2
      have hle (k : ℕ) : ‖S (T x) - x‖ ≤ ‖S (T x) - u k (T x)‖ + ‖T x - (u k).symm x‖ := by
        calc ‖S (T x) - x‖
            = ‖S (T x) - u k ((u k).symm x)‖ := by rw [(u k).apply_symm_apply]
          _ = ‖(S (T x) - u k (T x)) + u k (T x - (u k).symm x)‖ := by
              rw [map_sub, sub_add_sub_cancel]
          _ ≤ ‖S (T x) - u k (T x)‖ + ‖u k (T x - (u k).symm x)‖ := norm_add_le _ _
          _ = ‖S (T x) - u k (T x)‖ + ‖T x - (u k).symm x‖ := by rw [(u k).norm_map]
      have hnorm0 : ‖S (T x) - x‖ = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h0 (Eventually.of_forall hle))
          (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hTS (x : H) : T (S x) = x := by
      have h0 : Tendsto (fun k ↦ ‖T (S x) - (u k).symm (S x)‖ + ‖S x - u k x‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ ‖T (S x) - (u k).symm (S x)‖) atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp
            (sub_self (T (S x)) ▸ tendsto_const_nhds.sub (hT (S x)))
        have h2 : Tendsto (fun k ↦ ‖S x - u k x‖) atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp
            (sub_self (S x) ▸ tendsto_const_nhds.sub (hS x))
        simpa only [add_zero] using h1.add h2
      have hle (k : ℕ) : ‖T (S x) - x‖ ≤ ‖T (S x) - (u k).symm (S x)‖ + ‖S x - u k x‖ := by
        calc ‖T (S x) - x‖
            = ‖T (S x) - (u k).symm (u k x)‖ := by rw [(u k).symm_apply_apply]
          _ = ‖(T (S x) - (u k).symm (S x)) + (u k).symm (S x - u k x)‖ := by
              rw [map_sub, sub_add_sub_cancel]
          _ ≤ ‖T (S x) - (u k).symm (S x)‖ + ‖(u k).symm (S x - u k x)‖ := norm_add_le _ _
          _ = ‖T (S x) - (u k).symm (S x)‖ + ‖S x - u k x‖ := by rw [(u k).symm.norm_map]
      have hnorm0 : ‖T (S x) - x‖ = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h0 (Eventually.of_forall hle))
          (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    let u₀ : U :=
      { toFun := S
        invFun := T
        map_add' := fun x y ↦ tendsto_nhds_unique (hS (x + y))
          (by simpa only [map_add] using (hS x).add (hS y))
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply]
          exact tendsto_nhds_unique (hS (c • x))
            (by simpa only [map_smul] using tendsto_const_nhds.smul (hS x))
        left_inv := hTS
        right_inv := hST
        norm_map' := fun x ↦ tendsto_nhds_unique (hS x).norm
          (by simpa only [LinearIsometryEquiv.norm_map] using tendsto_const_nhds) }
    refine ⟨u₀, funext fun n ↦ Prod.ext ?_ ?_⟩
    · exact tendsto_nhds_unique (hS (h n)) (hconv n).1
    · exact tendsto_nhds_unique (hT (h n)) (hconv n).2
  exact (Topology.IsClosedEmbedding.mk ⟨hind, hinj⟩ hclosed).polishSpace

/-- Paper: Remark 7.3.1.6, p. 329. In finite dimension the unitary group is compact. -/
theorem strongUnitary_compact [FiniteDimensional ℂ H] : CompactSpace U := by
  let d := Module.finrank ℂ H
  let b : OrthonormalBasis (Fin d) ℂ H := stdOrthonormalBasis ℂ H
  let B := Metric.closedBall (0 : H) 1
  have hB : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : H) 1)
  let φ : U → (Fin d → B) := fun u i ↦
    ⟨u (b i), by simp [B, Metric.mem_closedBall, b.orthonormal.1 i]⟩
  have hcont : Continuous φ :=
    continuous_pi fun i ↦ (strongUnitary_continuous_apply (b i)).subtype_mk _
  have hind : Topology.IsInducing φ := by
    rw [Topology.isInducing_iff_nhds]
    intro u₀
    refine le_antisymm (hcont.tendsto u₀).le_comap (tendsto_id'.mp ?_)
    rw [strongUnitary_tendsto_iff]
    intro x
    have hsum (u : U) : u x = ∑ i : Fin d, ⟪b i, x⟫_ℂ • u (b i) := by
      conv_lhs => rw [← b.sum_repr' x]
      simp [map_sum, map_smul]
    simp_rw [hsum]
    have hc : Continuous (fun w : Fin d → B ↦ ∑ i : Fin d, ⟪b i, x⟫_ℂ • (w i : H)) := by
      fun_prop
    exact (hc.tendsto (φ u₀)).comp tendsto_comap
  have hinj : Injective φ := by
    intro u v huv
    apply LinearIsometryEquiv.ext
    intro x
    conv_lhs => rw [← b.sum_repr' x]
    conv_rhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : u (b i) = v (b i) := congrArg Subtype.val (congrFun huv i)
    rw [hbi]
  have hclosed : IsClosed (range φ) := by
    have hrange : range φ =
        ⋂ (i : Fin d) (j : Fin d),
          {w : Fin d → B | ⟪(w i : H), (w j : H)⟫_ℂ = if i = j then 1 else 0} := by
      ext w
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨u, rfl⟩ i j
        change ⟪u (b i), u (b j)⟫_ℂ = _
        rw [u.inner_map_map, orthonormal_iff_ite.mp b.orthonormal i j]
      · intro hw
        let L : H →ₗ[ℂ] H := b.toBasis.constr ℂ (fun i ↦ (w i : H))
        have hLb (i : Fin d) : L (b i) = (w i : H) := by simp [L]
        have hnorm (x : H) : ‖L x‖ = ‖x‖ := by
          have hx : x = ∑ i : Fin d, ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
          have hLx : L x = ∑ i : Fin d, ⟪b i, x⟫_ℂ • (w i : H) := by
            conv_lhs => rw [hx]
            simp [map_sum, map_smul, hLb]
          have hinner : ⟪L x, L x⟫_ℂ = ⟪x, x⟫_ℂ := by
            conv_lhs => rw [hLx]
            conv_rhs => rw [hx]
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
              hw, orthonormal_iff_ite.mp b.orthonormal]
          have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
            have h1 := congrArg Complex.re hinner
            simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
              ← Complex.ofReal_pow, Complex.ofReal_re] using h1
          nlinarith [norm_nonneg (L x), norm_nonneg x]
        let f : H →ₗᵢ[ℂ] H := ⟨L, hnorm⟩
        have hsurj : Surjective f := LinearMap.injective_iff_surjective.mp f.injective
        refine ⟨LinearIsometryEquiv.ofSurjective f hsurj, funext fun i ↦ Subtype.ext ?_⟩
        change L (b i) = (w i : H)
        exact hLb i
    rw [hrange]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    exact (continuous_subtype_val.comp (continuous_apply i)).inner
      (continuous_subtype_val.comp (continuous_apply j))
  have hce : Topology.IsClosedEmbedding φ := ⟨⟨hind, hinj⟩, hclosed⟩
  exact ⟨by simpa using hce.isCompact_preimage isCompact_univ⟩

private def householderRefl (w : H) (hw : ‖w‖ = 1) : U :=
  let T : H →ₗ[ℂ] H := LinearMap.id - (2 : ℂ) • (innerSL ℂ w).toLinearMap.smulRight w
  have hT (x : H) : T x = x - (2 : ℂ) • ⟪w, x⟫_ℂ • w := rfl
  have hTT (x : H) : T (T x) = x := by
    rw [hT, hT, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hw]
    simp only [one_pow, Complex.coe_algebraMap, Complex.ofReal_one, mul_one]
    module
  have hnorm (x : H) : ‖T x‖ = ‖x‖ := by
    have hinner : ⟪T x, T x⟫_ℂ = ⟪x, x⟫_ℂ := by
      have hww : ⟪w, w⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw]
        simp
      rw [hT, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hww, ← inner_conj_symm w x]
      simp only [map_ofNat, starRingEnd_self_apply]
      ring
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := congrArg Complex.re hinner
      simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
        ← Complex.ofReal_pow, Complex.ofReal_re] using h1
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  { T with
    invFun := T
    left_inv := hTT
    right_inv := hTT
    norm_map' := hnorm }

/-- Paper: Remark 7.3.1.6, p. 329. In infinite dimension the strong unitary
group fails to be locally compact. -/
theorem strongUnitary_not_locallyCompact (_hinf : ¬ FiniteDimensional ℂ H) :
    ¬ LocallyCompactSpace U := by
  intro hlc
  obtain ⟨K, hKc, hKmem⟩ := exists_compact_mem_nhds (1 : U)
  have h1K : (1 : U) ∈ K := mem_of_mem_nhds hKmem
  rw [nhds_induced, Filter.mem_comap] at hKmem
  obtain ⟨t, ht, hsub⟩ := hKmem
  rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at ht
  obtain ⟨s, p, hp, hpt⟩ := ht
  let V : Submodule ℂ H := Submodule.span ℂ (s : Set H)
  have hVfin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have hVorth_inf : ¬ FiniteDimensional ℂ Vᗮ := by
    intro hfin
    have hcomp : IsCompl V Vᗮ := V.isCompl_orthogonal
    have : FiniteDimensional ℂ (V × Vᗮ) := inferInstance
    exact _hinf (Module.Finite.equiv (Submodule.prodEquivOfIsCompl V Vᗮ hcomp))
  obtain ⟨e', he'⟩ := exists_orthonormal_seq_of_not_finiteDimensional (H := Vᗮ) hVorth_inf
  let e (n : ℕ) : H := (e' n : H)
  have he : Orthonormal ℂ e := ⟨fun n ↦ he'.1 n, fun m n hmn ↦ he'.2 hmn⟩
  have he_orth (n : ℕ) (x : H) (hx : x ∈ V) : ⟪e n, x⟫_ℂ = 0 :=
    (V.mem_orthogonal' (e n)).mp (e' n).property x hx
  have hu_ex (n : ℕ) : ∃ u : U, u ∈ K ∧ u (e 0) = e n := by
    by_cases hn : n = 0
    · subst hn
      exact ⟨1, h1K, rfl⟩
    · have hnorm_diff : ‖e 0 - e n‖ = Real.sqrt 2 := by
        have hsq : ‖e 0 - e n‖ ^ 2 = 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), he.1 0, he.1 n, he.2 (Ne.symm hn)]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      let w : H := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e 0 - e n)
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), hnorm_diff,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
      let u : U := householderRefl w hw
      have huK : u ∈ K := by
        apply hsub
        apply hpt
        intro x hx
        have hwx : ⟪w, x⟫_ℂ = 0 := by
          simp only [w, inner_smul_left, inner_sub_left,
            he_orth 0 x (Submodule.subset_span hx),
            he_orth n x (Submodule.subset_span hx), sub_self, mul_zero]
        have hux : u x = x := by
          change x - (2 : ℂ) • ⟪w, x⟫_ℂ • w = x
          rw [hwx, zero_smul, smul_zero, sub_zero]
        change u x ∈ p x
        rw [hux]
        exact mem_of_mem_nhds (hp x)
      have hue0 : u (e 0) = e n := by
        change e 0 - (2 : ℂ) • ⟪w, e 0⟫_ℂ • w = e n
        have he00 : ⟪e 0, e 0⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, he.1 0]
          simp
        have hwe0 : ⟪w, e 0⟫_ℂ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
          rw [show w = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e 0 - e n) from rfl,
            inner_smul_left, inner_sub_left, he00, he.2 hn, sub_zero, mul_one,
            map_inv₀, Complex.conj_ofReal]
        rw [hwe0]
        simp only [w, smul_smul]
        have hcoeff : (2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
          norm_cast
          have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
          linarith
        rw [← mul_assoc, hcoeff, one_smul, sub_sub_cancel]
      exact ⟨u, huK, hue0⟩
  choose u huK hue using hu_ex
  have hcomp_img : IsCompact ((fun v : U ↦ v (e 0)) '' K) :=
    hKc.image (strongUnitary_continuous_apply (e 0))
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_img.tendsto_subseq fun n ↦ ⟨u n, huK n, hue n⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq 1 zero_lt_one
  have hlt : dist (e (φ N)) (e (φ (N + 1))) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  have hdist : dist (e (φ N)) (e (φ (N + 1))) = Real.sqrt 2 := by
    rw [dist_eq_norm]
    have hsq : ‖e (φ N) - e (φ (N + 1))‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), he.1 (φ N), he.1 (φ (N + 1)), he.2 hne]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hdist] at hlt
  have h12 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Paper: Remark 7.3.1.6, p. 329. Every unitary can be joined to the identity
by a strongly continuous path. -/
theorem strongUnitary_pathConnected : PathConnectedSpace U := by
  have hjoin_unitary (v : unitary (H →L[ℂ] H)) : Joined (1 : unitary (H →L[ℂ] H)) v := by
    let T : H →L[ℂ] H := (v : H →L[ℂ] H)
    let A : H →L[ℂ] H := (2⁻¹ : ℝ) • (T + star T)
    have hA : IsSelfAdjoint A := by
      rw [isSelfAdjoint_iff, star_smul, star_add, star_star, star_trivial, add_comm]
    have hA_re (x : H) : (⟪x, A x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
      have h1 : ⟪x, A x⟫_ℂ = (2⁻¹ : ℝ) • (⟪x, T x⟫_ℂ + ⟪x, star T x⟫_ℂ) := by
        simp only [A, smul_apply, add_apply]
        rw [← Complex.coe_smul, inner_smul_right, inner_add_right, Complex.real_smul]
      rw [h1, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re]
      have hstar : (⟪x, star T x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
        change (⟪x, ContinuousLinearMap.adjoint T x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re
        rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_to_complex,
          inner_re_symm (𝕜 := ℂ), RCLike.re_to_complex]
      rw [hstar]
      ring
    have hT_comm : Commute T (star T) :=
      (Unitary.mem_iff.mp v.2).2.trans (Unitary.mem_iff.mp v.2).1.symm
    have hAT : Commute A T := by
      show (2⁻¹ : ℝ) • (T + star T) * T = T * ((2⁻¹ : ℝ) • (T + star T))
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, hT_comm.eq]
    have hATs : Commute A (star T) := by
      show (2⁻¹ : ℝ) • (T + star T) * star T = star T * ((2⁻¹ : ℝ) • (T + star T))
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, hT_comm.eq]
    let Apos : H →L[ℂ] H := A⁺
    let Aneg : H →L[ℂ] H := A⁻
    have hsub : Apos - Aneg = A := CFC.posPart_sub_negPart A hA
    have hpos : Apos.IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)
    have hneg : Aneg.IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)
    have hmul0 : Apos * Aneg = 0 := CFC.posPart_mul_negPart A
    have hApos_T : Commute Apos T := Commute.cfcₙ_real hAT (·⁺ : ℝ → ℝ)
    have hApos_Ts : Commute Apos (star T) := Commute.cfcₙ_real hATs (·⁺ : ℝ → ℝ)
    let K₁ : Submodule ℂ H := LinearMap.ker Apos.toLinearMap
    have hK₁_closed : IsClosed (K₁ : Set H) := isClosed_singleton.preimage Apos.continuous
    have : CompleteSpace K₁ := hK₁_closed.completeSpace_coe
    let P₁ : H →L[ℂ] H := K₁.starProjection
    have hP₁_idem : P₁ * P₁ = P₁ := K₁.isIdempotentElem_starProjection
    have hP₁_sa : star P₁ = P₁ := isSelfAdjoint_starProjection K₁
    have hT_K₁ {x : H} (hx : x ∈ K₁) : T x ∈ K₁ := by
      change Apos (T x) = 0
      change (Apos * T) x = 0
      rw [hApos_T.eq]
      change T (Apos x) = 0
      rw [show Apos x = 0 from hx, map_zero]
    have hTs_K₁ {x : H} (hx : x ∈ K₁) : star T x ∈ K₁ := by
      change Apos (star T x) = 0
      change (Apos * star T) x = 0
      rw [hApos_Ts.eq]
      change star T (Apos x) = 0
      rw [show Apos x = 0 from hx, map_zero]
    have hT_K₁orth {y : H} (hy : y ∈ K₁ᗮ) : T y ∈ K₁ᗮ := by
      rw [K₁.mem_orthogonal]
      intro x hx
      have h1 : ⟪x, T y⟫_ℂ = ⟪star T x, y⟫_ℂ := by
        change ⟪x, T y⟫_ℂ = ⟪ContinuousLinearMap.adjoint T x, y⟫_ℂ
        exact (ContinuousLinearMap.adjoint_inner_left T y x).symm
      rw [h1]
      exact (K₁.mem_orthogonal y).mp hy (star T x) (hTs_K₁ hx)
    have hre_K₁ {x : H} (hx : x ∈ K₁) : (⟪x, T x⟫_ℂ).re ≤ 0 := by
      rw [← hA_re x, ← hsub]
      simp only [sub_apply, show Apos x = 0 from hx, zero_sub, inner_neg_right,
        Complex.neg_re, Left.neg_nonpos_iff]
      simpa only [RCLike.re_to_complex] using hneg.re_inner_nonneg_right x
    have hre_K₁orth {y : H} (hy : y ∈ K₁ᗮ) : 0 ≤ (⟪y, T y⟫_ℂ).re := by
      have hAneg_y : Aneg y = 0 := by
        have hmem : Aneg (Aneg y) ∈ K₁ := by
          change Apos (Aneg (Aneg y)) = 0
          change (Apos * Aneg) (Aneg y) = 0
          rw [hmul0, zero_apply]
        have hinner0 : ⟪Aneg y, Aneg y⟫_ℂ = 0 := by
          have hsa : ContinuousLinearMap.adjoint Aneg = Aneg := hneg.isSelfAdjoint
          calc ⟪Aneg y, Aneg y⟫_ℂ = ⟪y, ContinuousLinearMap.adjoint Aneg (Aneg y)⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_right Aneg y (Aneg y)).symm
            _ = ⟪y, Aneg (Aneg y)⟫_ℂ := by rw [hsa]
            _ = 0 := (K₁.mem_orthogonal' y).mp hy (Aneg (Aneg y)) hmem
        exact inner_self_eq_zero.mp hinner0
      rw [← hA_re y, ← hsub]
      simp only [sub_apply, hAneg_y, sub_zero]
      simpa only [RCLike.re_to_complex] using hpos.re_inner_nonneg_right y
    let Jop : H →L[ℂ] H := 1 - (2 : ℂ) • P₁
    have hJop_sa : star Jop = Jop := by
      simp only [Jop, star_sub, star_one, star_smul, hP₁_sa, star_ofNat]
    have hJop_sq : Jop * Jop = 1 := by
      simp only [Jop, mul_sub, sub_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, hP₁_idem]
      ext z
      simp only [sub_apply, smul_apply, one_apply_eq_self]
      module
    let J : unitary (H →L[ℂ] H) :=
      ⟨Jop, by rw [Unitary.mem_iff, hJop_sa, hJop_sq]; exact ⟨rfl, rfl⟩⟩
    have hJ_sq : J * J = 1 := Subtype.ext hJop_sq
    have hjoin_J : Joined (1 : unitary (H →L[ℂ] H)) J := by
      let γ_op (t : unitInterval) : H →L[ℂ] H :=
        (Complex.exp (Complex.I * Real.pi * (t : ℝ)) - 1) • P₁ + 1
      have hγ_mem (t : unitInterval) : γ_op t ∈ unitary (H →L[ℂ] H) := by
        let c : ℂ := Complex.exp (Complex.I * Real.pi * (t : ℝ))
        have hc : star c * c = 1 := by
          have h1 : Complex.I * Real.pi * (t : ℝ) = ((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [show c = Complex.exp (Complex.I * Real.pi * (t : ℝ)) from rfl, h1]
          rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
            ← Complex.exp_add]
          simp
        have hmul (a b : ℂ) : ((a - 1) • P₁ + 1) * ((b - 1) • P₁ + 1) = (a * b - 1) • P₁ + 1 := by
          simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, hP₁_idem]
          ext z
          simp only [add_apply, smul_apply, one_apply_eq_self]
          module
        have hstar : star (γ_op t) = (star c - 1) • P₁ + 1 := by
          simp only [γ_op, c, star_add, star_smul, star_sub, star_one, hP₁_sa]
        rw [Unitary.mem_iff, hstar]
        refine ⟨?_, ?_⟩
        · change ((star c - 1) • P₁ + 1) * ((c - 1) • P₁ + 1) = 1
          rw [hmul, hc, sub_self, zero_smul, zero_add]
        · change ((c - 1) • P₁ + 1) * ((star c - 1) • P₁ + 1) = 1
          rw [hmul, mul_comm, hc, sub_self, zero_smul, zero_add]
      refine ⟨{
        toFun := fun t ↦ ⟨γ_op t, hγ_mem t⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ hγ_mem
          dsimp only [γ_op]
          fun_prop
        source' := by
          apply Subtype.ext
          simp [γ_op]
        target' := by
          apply Subtype.ext
          change (Complex.exp (Complex.I * Real.pi * ((1 : unitInterval) : ℝ)) - 1) • P₁ + 1 = Jop
          have hexp : Complex.exp (Complex.I * Real.pi * ((1 : ℝ) : ℂ)) = -1 := by
            rw [Complex.ofReal_one, mul_one, mul_comm]
            exact Complex.exp_pi_mul_I
          rw [Set.Icc.coe_one, hexp]
          ext z
          simp only [Jop, add_apply, sub_apply, smul_apply, one_apply_eq_self]
          module }⟩
    have hJv_dist : ‖(((J * v : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1)‖ < 2 := by
      have hle : ‖Jop * T - 1‖ ≤ Real.sqrt 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun z ↦ ?_
        let x : H := P₁ z
        let y : H := z - P₁ z
        have hx : x ∈ K₁ := K₁.starProjection_apply_mem z
        have hy : y ∈ K₁ᗮ := K₁.sub_starProjection_mem_orthogonal z
        have hz : z = x + y := by simp [x, y]
        have hJTz : (Jop * T) z = -T x + T y := by
          have hP1Tx : P₁ (T x) = T x := K₁.starProjection_eq_self_iff.mpr (hT_K₁ hx)
          have hP1Ty : P₁ (T y) = 0 :=
            K₁.eq_starProjection_of_mem_of_inner_eq_zero K₁.zero_mem fun w hw ↦ by
              simpa using (K₁.mem_orthogonal' (T y)).mp (hT_K₁orth hy) w hw
          change (1 - (2 : ℂ) • P₁) (T z) = -T x + T y
          rw [hz, map_add, sub_apply, one_apply_eq_self, smul_apply, map_add, hP1Tx, hP1Ty,
            add_zero]
          module
        have hre_nonneg : 0 ≤ (⟪z, (Jop * T) z⟫_ℂ).re := by
          have h1 : ⟪z, (Jop * T) z⟫_ℂ = -⟪x, T x⟫_ℂ + ⟪y, T y⟫_ℂ := by
            rw [hJTz, hz, inner_add_left, inner_add_right, inner_add_right, inner_neg_right,
              inner_neg_right, (K₁.mem_orthogonal (T y)).mp (hT_K₁orth hy) x hx,
              (K₁.mem_orthogonal' y).mp hy (T x) (hT_K₁ hx)]
            ring
          rw [h1, Complex.add_re, Complex.neg_re]
          linarith [hre_K₁ hx, hre_K₁orth hy]
        have hJT_norm : ‖(Jop * T) z‖ = ‖z‖ := Unitary.norm_map (J * v) z
        have hsq : ‖(Jop * T - 1) z‖ ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
          rw [sub_apply, one_apply_eq_self,
            norm_sub_sq (𝕜 := ℂ), hJT_norm, mul_pow, Real.sq_sqrt (by norm_num),
            inner_re_symm (𝕜 := ℂ) ((Jop * T) z) z, RCLike.re_to_complex]
          linarith
        nlinarith [norm_nonneg ((Jop * T - 1) z),
          mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg z)]
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact hle.trans_lt hsqrt2
    have hjoin_Jv : Joined (1 : unitary (H →L[ℂ] H)) (J * v) :=
      Unitary.joined 1 (J * v) (by simpa using hJv_dist)
    have hmul := hjoin_J.mul hjoin_Jv
    simpa only [one_mul, ← mul_assoc, hJ_sq] using hmul
  have hcont_toU : Continuous (Unitary.linearIsometryEquiv : unitary (H →L[ℂ] H) → U) := by
    rw [continuous_induced_rng]
    exact continuous_pi fun x ↦
      (ContinuousLinearMap.apply ℂ H x).continuous.comp continuous_subtype_val
  have hjoin_one (u : U) : Joined (1 : U) u := by
    have h := (hjoin_unitary (Unitary.linearIsometryEquiv.symm u)).map hcont_toU
    simpa only [map_one, MulEquiv.apply_symm_apply] using h
  exact ⟨⟨1⟩, fun u v ↦ (hjoin_one u).symm.trans (hjoin_one v)⟩

/-- Paper: Remark 7.3.1.6, p. 329. The weak and strong operator topologies
coincide on the unitary group. -/
theorem strongUnitary_topology_eq_weak :
    (inferInstance : TopologicalSpace U) =
      TopologicalSpace.induced (fun (u : U) (x y : H) ↦ ⟪y, u x⟫_ℂ) inferInstance := by
  refine TopologicalSpace.ext_nhds fun u₀ ↦ eq_of_forall_le_iff fun l ↦ ?_
  rw [← tendsto_id', strongUnitary_tendsto_iff]
  have hweak : l ≤ @nhds U
      (TopologicalSpace.induced (fun (u : U) (x y : H) ↦ ⟪y, u x⟫_ℂ) inferInstance) u₀ ↔
      ∀ x y : H, Tendsto (fun u : U ↦ ⟪y, u x⟫_ℂ) l (nhds ⟪y, u₀ x⟫_ℂ) := by
    rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
    simp_rw [tendsto_pi_nhds]
  rw [hweak]
  constructor
  · intro h x y
    exact ((continuous_const.inner continuous_id).tendsto (u₀ x)).comp (h x)
  · intro h x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hre : Tendsto (fun u : U ↦ (⟪u₀ x, u x⟫_ℂ).re) l (nhds (‖x‖ ^ 2)) := by
      have h1 := (Complex.continuous_re.tendsto ⟪u₀ x, u₀ x⟫_ℂ).comp (h x (u₀ x))
      simpa only [Function.comp_def, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map,
        Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using h1
    have hsq : Tendsto (fun u : U ↦ ‖u x - u₀ x‖ ^ 2) l (nhds 0) := by
      have hsub : Tendsto (fun u : U ↦ 2 * ‖x‖ ^ 2 - 2 * (⟪u₀ x, u x⟫_ℂ).re) l (nhds 0) := by
        rw [show (0 : ℝ) = 2 * ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 by ring]
        exact (tendsto_const_nhds (x := 2 * ‖x‖ ^ 2)).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hre)
      refine hsub.congr fun u ↦ ?_
      rw [norm_sub_sq (𝕜 := ℂ), u.norm_map, u₀.norm_map, inner_re_symm (𝕜 := ℂ) (u x) (u₀ x),
        RCLike.re_to_complex]
      ring
    have hnorm : Tendsto (fun u : U ↦ ‖u x - u₀ x‖) l (nhds 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    exact hnorm

/-- Paper: Remark 7.3.1.6, p. 329. Uniform convergence on precompact sets
and pointwise convergence give the same topology on the unitary group. -/
theorem strongUnitary_topology_eq_precompact :
    (inferInstance : TopologicalSpace U) =
      TopologicalSpace.induced (fun u : U ↦ u.toContinuousLinearEquiv.toContinuousLinearMap)
        (inferInstance : TopologicalSpace (PrecompactConvergenceCLM H H)) := by
  let toCLM : U → (H →L[ℂ] H) := fun u ↦ u.toContinuousLinearEquiv.toContinuousLinearMap
  let A : Set (H →L[ℂ] H) := range toCLM
  have heq : EquicontinuousAt (fun f : A ↦ (f.val : H → H)) 0 := by
    rw [equicontinuousAt_zero_iff_mapsTo]
    intro V hV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨Metric.ball (0 : H) r, Metric.ball_mem_nhds 0 hr, ?_⟩
    rintro _ ⟨u, rfl⟩ x hx
    apply hball
    simpa [Metric.mem_ball, dist_zero_right, toCLM] using hx
  have hA := equicontinuous_induced_pointwise_eq_precompact A heq
  let e : U → A := fun u ↦ ⟨toCLM u, ⟨u, rfl⟩⟩
  have h1 : TopologicalSpace.induced toCLM (inferInstance : TopologicalSpace (H →Lₚₜ[ℂ] H)) =
      TopologicalSpace.induced e (TopologicalSpace.induced (Subtype.val : A → H →L[ℂ] H)
        (inferInstance : TopologicalSpace (H →Lₚₜ[ℂ] H))) :=
    (@induced_compose U A (H →L[ℂ] H) (inferInstance : TopologicalSpace (H →Lₚₜ[ℂ] H))
      e Subtype.val).symm
  have h2 : TopologicalSpace.induced e (TopologicalSpace.induced (Subtype.val : A → H →L[ℂ] H)
        (inferInstance : TopologicalSpace (PrecompactConvergenceCLM H H))) =
      TopologicalSpace.induced toCLM
        (inferInstance : TopologicalSpace (PrecompactConvergenceCLM H H)) :=
    @induced_compose U A (H →L[ℂ] H)
      (inferInstance : TopologicalSpace (PrecompactConvergenceCLM H H)) e Subtype.val
  have hpt : (inferInstance : TopologicalSpace U) =
      TopologicalSpace.induced toCLM (inferInstance : TopologicalSpace (H →Lₚₜ[ℂ] H)) := by
    have hcoe := (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) H H).isInducing.eq_induced
    exact (@induced_compose U (H →Lₚₜ[ℂ] H) (H → H) inferInstance toCLM
      (fun f : H →Lₚₜ[ℂ] H ↦ (f : H → H))).symm.trans (congrArg (TopologicalSpace.induced toCLM) hcoe.symm)
  exact hpt.trans (h1.trans ((congrArg (TopologicalSpace.induced e) hA).trans h2))

/-- Paper: Remark 7.3.1.6, p. 329. The operator norm topology is strictly finer
than the strong topology on the infinite-dimensional unitary group. -/
theorem strongUnitary_topology_lt_of_norm (_hinf : ¬ FiniteDimensional ℂ H) :
    TopologicalSpace.induced (fun u : U ↦ u.toContinuousLinearEquiv.toContinuousLinearMap)
      (inferInstance : TopologicalSpace (H →L[ℂ] H)) < (inferInstance : TopologicalSpace U) := by
  let toCLM : U → (H →L[ℂ] H) := fun u ↦ u.toContinuousLinearEquiv.toContinuousLinearMap
  have hle : TopologicalSpace.induced toCLM (inferInstance : TopologicalSpace (H →L[ℂ] H)) ≤
      (inferInstance : TopologicalSpace U) := by
    rw [← continuous_id_iff_le]
    let : TopologicalSpace U :=
      TopologicalSpace.induced toCLM (inferInstance : TopologicalSpace (H →L[ℂ] H))
    rw [continuous_induced_rng]
    exact continuous_pi fun x ↦
      ((ContinuousLinearMap.apply ℂ H x).continuous.comp
        (continuous_induced_dom (f := toCLM)) : Continuous (fun u : U ↦ toCLM u x))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨v, hv⟩ := exists_orthonormal_seq_of_not_finiteDimensional _hinf
  let u (n : ℕ) : U := householderRefl (v n) (hv.1 n)
  have hu_strong : Tendsto u atTop (nhds (1 : U)) := by
    rw [strongUnitary_tendsto_iff]
    intro x
    change Tendsto (fun n ↦ x - (2 : ℂ) • ⟪v n, x⟫_ℂ • v n) atTop (nhds x)
    have hzero : Tendsto (fun n ↦ (2 : ℂ) • ⟪v n, x⟫_ℂ • v n) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_inner_zero_of_orthonormal hv x)).const_mul 2
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      rw [norm_smul, norm_smul, hv.1 n, mul_one]
      norm_num
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hzero
  have hu_norm : Tendsto (fun n ↦ toCLM (u n)) atTop (nhds (toCLM 1)) := by
    have h1 : @Tendsto ℕ U u atTop
        (@nhds U (TopologicalSpace.induced toCLM inferInstance) 1) := by
      rwa [heq]
    rwa [nhds_induced, tendsto_comap_iff] at h1
  have hdist0 : Tendsto (fun n ↦ ‖toCLM (u n) - toCLM 1‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_norm
  have hge2 (n : ℕ) : 2 ≤ ‖toCLM (u n) - toCLM 1‖ := by
    have hval : (toCLM (u n) - toCLM 1) (v n) = (-2 : ℂ) • v n := by
      change v n - (2 : ℂ) • ⟪v n, v n⟫_ℂ • v n - v n = (-2 : ℂ) • v n
      rw [inner_self_eq_norm_sq_to_K, hv.1 n]
      simp only [one_pow, Complex.coe_algebraMap, Complex.ofReal_one, one_smul]
      module
    have hle' := (toCLM (u n) - toCLM 1).le_opNorm (v n)
    rw [hval, norm_smul, hv.1 n, mul_one, mul_one] at hle'
    norm_num at hle'
    exact hle'
  have h20 : (2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist0 (Eventually.of_forall hge2)
  linarith

private theorem strongUnitary_continuous_eval : Continuous (fun p : U × H ↦ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hu : Tendsto (fun p : U × H ↦ p.1 x₀) (nhds (u₀, x₀)) (nhds (u₀ x₀)) :=
    ((strongUnitary_continuous_apply x₀).comp continuous_fst).tendsto (u₀, x₀)
  have hx : Tendsto (fun p : U × H ↦ p.2) (nhds (u₀, x₀)) (nhds x₀) :=
    continuous_snd.tendsto (u₀, x₀)
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hx (ε / 2) (by positivity)] with p hp₁ hp₂
  calc dist (p.1 p.2) (u₀ x₀)
      ≤ dist (p.1 p.2) (p.1 x₀) + dist (p.1 x₀) (u₀ x₀) := dist_triangle _ _ _
    _ = dist p.2 x₀ + dist (p.1 x₀) (u₀ x₀) := by rw [p.1.isometry.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hp₂ hp₁
    _ = ε := add_halves ε

private theorem exists_linearIsometryEquiv_l2_nat [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Infinite ι := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have := Fintype.ofFinite ι
    let coeLin : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] (ι → ℂ) :=
      { toFun := fun x ↦ (x : ι → ℂ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ (lp (fun _ : ι ↦ ℂ) 2) :=
      Module.Finite.of_injective coeLin fun _ _ hxy ↦ lp.ext hxy
    exact hinf (Module.Finite.equiv b.repr.symm.toLinearEquiv)
  have : Countable ι := by
    obtain ⟨s, hs_count, hs_dense⟩ := exists_countable_dense H
    have hex (i : ι) : ∃ x : s, dist (x : H) (b i) < 1 / 2 := by
      obtain ⟨x, hxs, hxball⟩ := hs_dense.exists_mem_open Metric.isOpen_ball
        ⟨b i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
      exact ⟨⟨x, hxs⟩, hxball⟩
    choose f hf using hex
    have hfinj : Injective f := by
      intro i j hij
      by_contra hne
      have hdist : dist (b i) (b j) = Real.sqrt 2 := by
        rw [dist_eq_norm]
        have hsq : ‖b i - b j‖ ^ 2 = 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hlt : dist (b i) (b j) < 1 := by
        calc dist (b i) (b j) ≤ dist (b i) (f i : H) + dist (f i : H) (b j) :=
              dist_triangle _ _ _
          _ = dist (f i : H) (b i) + dist (f j : H) (b j) := by rw [dist_comm (b i), hij]
          _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
          _ = 1 := by norm_num
      rw [hdist] at hlt
      have h12 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      linarith
    have : Countable s := hs_count.to_subtype
    exact hfinj.countable
  obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) := nonempty_equiv_of_countable
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let reidx : lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ x (e.symm n),
        (memℓp_gen_iff hp).2 (((memℓp_gen_iff hp).1 x.2).comp_injective e.symm.injective)⟩
      invFun := fun y ↦ ⟨fun i ↦ y (e i),
        (memℓp_gen_iff hp).2 (((memℓp_gen_iff hp).1 y.2).comp_injective e.injective)⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext n; simp
      norm_map' := fun x ↦ by
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
        congr 1
        exact e.symm.tsum_eq (fun i ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal) }
  exact ⟨b.repr.trans reidx⟩

private theorem strongUnitary_contractible_of_shift
    (V : ∀ s : ℝ, 0 ≤ s → H →ₗ[ℂ] H) (W : ℝ → H →ₗ[ℂ] H)
    (hV_norm : ∀ s hs x, ‖V s hs x‖ = ‖x‖)
    (hW_V : ∀ s hs x, W s (V s hs x) = x)
    (hV_adj : ∀ s hs x y, ⟪V s hs x, y⟫_ℂ = ⟪x, W s y⟫_ℂ)
    (hV_zero : ∀ x, V 0 le_rfl x = x)
    (hW_zero : ∀ x, W 0 x = x)
    (hV_cont : Continuous fun p : Ici (0 : ℝ) × H ↦ V p.1.1 p.1.2 p.2)
    (hW_cont : Continuous fun p : ℝ × H ↦ W p.1 p.2)
    (hW_tendsto : ∀ x, Tendsto (fun s : ℝ ↦ ‖W s x‖) atTop (nhds 0)) :
    ContractibleSpace U := by
  let buildU (s : ℝ) (hs : 0 ≤ s) (u : U) : U :=
    let toF (x : H) : H := V s hs (u (W s x)) + (x - V s hs (W s x))
    let invF (x : H) : H := V s hs (u.symm (W s x)) + (x - V s hs (W s x))
    have hW_toF (x : H) : W s (toF x) = u (W s x) := by
      simp only [toF, map_add, map_sub, hW_V s hs, sub_self, add_zero]
    have hW_invF (x : H) : W s (invF x) = u.symm (W s x) := by
      simp only [invF, map_add, map_sub, hW_V s hs, sub_self, add_zero]
    have horth (y x : H) : ⟪V s hs y, x - V s hs (W s x)⟫_ℂ = 0 := by
      rw [hV_adj s hs, map_sub, hW_V s hs, sub_self, inner_zero_right]
    { toFun := toF
      invFun := invF
      map_add' := fun x y ↦ by
        simp only [toF, map_add]
        abel
      map_smul' := fun c x ↦ by
        simp only [toF, RingHom.id_apply, map_smul, smul_add, smul_sub]
      left_inv := fun x ↦ by
        simp only [invF, hW_toF, LinearIsometryEquiv.symm_apply_apply]
        simp only [toF]
        abel
      right_inv := fun x ↦ by
        simp only [toF, hW_invF, LinearIsometryEquiv.apply_symm_apply]
        simp only [invF]
        abel
      norm_map' := fun x ↦ by
        have hsq1 : ‖toF x‖ ^ 2 = ‖V s hs (u (W s x))‖ ^ 2 + ‖x - V s hs (W s x)‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), horth (u (W s x)) x]
          simp
        have hsq2 : ‖x‖ ^ 2 = ‖V s hs (W s x)‖ ^ 2 + ‖x - V s hs (W s x)‖ ^ 2 := by
          have hx : x = V s hs (W s x) + (x - V s hs (W s x)) := by abel
          conv_lhs => rw [hx]
          rw [norm_add_sq (𝕜 := ℂ), horth (W s x) x]
          simp
        have hsq : ‖toF x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [hsq1, hsq2, hV_norm s hs, u.norm_map, hV_norm s hs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let F : unitInterval × U → U := fun p ↦
    if ht : (p.1 : ℝ) < 1 then
      buildU ((p.1 : ℝ) / (1 - (p.1 : ℝ)))
        (div_nonneg p.1.2.1 (sub_nonneg.mpr p.1.2.2)) p.2
    else 1
  have hF_cont : Continuous F := by
    rw [continuous_induced_rng]
    refine continuous_pi fun x ↦ continuous_iff_continuousAt.mpr fun ⟨t₀, u₀⟩ ↦ ?_
    by_cases ht₀ : (t₀ : ℝ) < 1
    · let sfun (p : unitInterval × U) : Ici (0 : ℝ) :=
        ⟨(p.1 : ℝ) / (1 - (p.1 : ℝ)), div_nonneg p.1.2.1 (sub_nonneg.mpr p.1.2.2)⟩
      have hs_cont : ContinuousAt sfun (t₀, u₀) := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have hden : (1 : ℝ) - (t₀ : ℝ) ≠ 0 := by linarith
        have ht_cont : ContinuousAt (fun p : unitInterval × U ↦ (p.1 : ℝ)) (t₀, u₀) :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        exact ht_cont.div (continuousAt_const.sub ht_cont) hden
      let g (p : unitInterval × U) : H :=
        V (sfun p).1 (sfun p).2 (p.2 (W (sfun p).1 x)) +
          (x - V (sfun p).1 (sfun p).2 (W (sfun p).1 x))
      have hg_cont : ContinuousAt g (t₀, u₀) := by
        have hW1 : ContinuousAt (fun p : unitInterval × U ↦ W (sfun p).1 x) (t₀, u₀) :=
          (hW_cont.tendsto ((sfun (t₀, u₀)).1, x)).comp
            ((continuous_subtype_val.continuousAt.comp hs_cont).prodMk continuousAt_const)
        have huW : ContinuousAt (fun p : unitInterval × U ↦ p.2 (W (sfun p).1 x)) (t₀, u₀) :=
          (strongUnitary_continuous_eval.tendsto (u₀, W (sfun (t₀, u₀)).1 x)).comp
            (continuous_snd.continuousAt.prodMk hW1)
        have hV1 : ContinuousAt (fun p : unitInterval × U ↦
            V (sfun p).1 (sfun p).2 (p.2 (W (sfun p).1 x))) (t₀, u₀) :=
          (hV_cont.tendsto (sfun (t₀, u₀), u₀ (W (sfun (t₀, u₀)).1 x))).comp (hs_cont.prodMk huW)
        have hV2 : ContinuousAt (fun p : unitInterval × U ↦
            V (sfun p).1 (sfun p).2 (W (sfun p).1 x)) (t₀, u₀) :=
          (hV_cont.tendsto (sfun (t₀, u₀), W (sfun (t₀, u₀)).1 x)).comp (hs_cont.prodMk hW1)
        exact hV1.add (continuousAt_const.sub hV2)
      refine hg_cont.congr ?_
      have hopen : IsOpen {p : unitInterval × U | (p.1 : ℝ) < 1} :=
        isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds ht₀] with p hp
      change g p = F p x
      simp only [F, hp, ↓reduceDIte, g, sfun, buildU]
      rfl
    · have ht₀_eq : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (not_lt.mp ht₀)
      have hF_t0 : F (t₀, u₀) x = x := by
        simp only [F, ht₀, ↓reduceDIte]
        rfl
      change Tendsto (fun p : unitInterval × U ↦ F p x) (nhds (t₀, u₀)) (nhds (F (t₀, u₀) x))
      rw [hF_t0, Metric.tendsto_nhds]
      intro ε hε
      have hWε := Metric.tendsto_nhds.mp (hW_tendsto x) (ε / 2) (by positivity)
      rw [Filter.eventually_atTop] at hWε
      obtain ⟨M, hM⟩ := hWε
      let M' : ℝ := max M 0
      have hM'_nonneg : 0 ≤ M' := le_max_right M 0
      let t₁ : ℝ := M' / (M' + 1)
      have ht₁_lt : t₁ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hopen : IsOpen {p : unitInterval × U | t₁ < (p.1 : ℝ)} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
      have hmem : (t₀, u₀) ∈ {p : unitInterval × U | t₁ < (p.1 : ℝ)} := by
        change t₁ < (t₀ : ℝ)
        rw [ht₀_eq]
        exact ht₁_lt
      filter_upwards [hopen.mem_nhds hmem] with p hp
      by_cases hpt : (p.1 : ℝ) < 1
      · let s : ℝ := (p.1 : ℝ) / (1 - (p.1 : ℝ))
        have hs : 0 ≤ s := div_nonneg p.1.2.1 (sub_nonneg.mpr p.1.2.2)
        have hs_ge : M ≤ s := by
          have h1 : M' < s := by
            have hlt : M' / (M' + 1) < (p.1 : ℝ) := hp
            have hmul : M' < (p.1 : ℝ) * (M' + 1) :=
              (div_lt_iff₀ (by positivity : (0 : ℝ) < M' + 1)).mp hlt
            have hsub : M' * (1 - (p.1 : ℝ)) < (p.1 : ℝ) := by linarith
            exact (lt_div_iff₀ (sub_pos.mpr hpt)).mpr hsub
          exact (le_max_left M 0).trans h1.le
        have hW_lt : ‖W s x‖ < ε / 2 := by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hM s hs_ge
        have hFx : F p x - x = V s hs (p.2 (W s x)) - V s hs (W s x) := by
          have : F p x = V s hs (p.2 (W s x)) + (x - V s hs (W s x)) := by
            simp only [F, hpt, ↓reduceDIte, buildU, s]
            rfl
          rw [this]
          abel
        rw [dist_eq_norm, hFx]
        calc ‖V s hs (p.2 (W s x)) - V s hs (W s x)‖
            ≤ ‖V s hs (p.2 (W s x))‖ + ‖V s hs (W s x)‖ := norm_sub_le _ _
          _ = ‖W s x‖ + ‖W s x‖ := by rw [hV_norm s hs, p.2.norm_map, hV_norm s hs]
          _ < ε / 2 + ε / 2 := add_lt_add hW_lt hW_lt
          _ = ε := add_halves ε
      · have : F p x = x := by
          simp only [F, hpt, ↓reduceDIte]
          rfl
        rw [this, dist_self]
        exact hε
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨1, ⟨{
    toFun := F
    continuous_toFun := hF_cont
    map_zero_left := fun u ↦ by
      apply LinearIsometryEquiv.ext
      intro x
      have h0lt : ((0 : unitInterval) : ℝ) < 1 := by simp
      have hF0 : F (0, u) = buildU (((0 : unitInterval) : ℝ) / (1 - ((0 : unitInterval) : ℝ)))
          (div_nonneg (0 : unitInterval).2.1 (sub_nonneg.mpr (0 : unitInterval).2.2)) u := by
        simp only [F, h0lt, ↓reduceDIte]
      rw [hF0]
      have hs0 : ((0 : unitInterval) : ℝ) / (1 - ((0 : unitInterval) : ℝ)) = 0 := by simp
      change V _ _ (u (W _ x)) + (x - V _ _ (W _ x)) = u x
      simp only [hs0, hV_zero, hW_zero, sub_self, add_zero]
    map_one_left := fun u ↦ by
      have h1 : ¬ ((1 : unitInterval) : ℝ) < 1 := by simp
      simp only [F, h1, ↓reduceDIte]
      rfl }⟩⟩

private theorem exists_separable_infDim_contractible_unitary :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      SeparableSpace K ∧ ¬ FiniteDimensional ℂ K ∧
      @ContractibleSpace (K ≃ₗᵢ[ℂ] K) instUnitaryStrongTopologySec3a := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let E : Type := Lp ℂ 2 (volume : Measure ℝ)
  have hIoi_null : NullMeasurableSet (Ioi (0 : ℝ)) volume := measurableSet_Ioi.nullMeasurableSet
  let P₀_fun (f : E) : E := (MemLp.indicator hIoi_null (Lp.memLp f)).toLp _
  have hP₀_ae_fun (f : E) : (P₀_fun f : ℝ → ℂ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) :=
    (MemLp.indicator hIoi_null (Lp.memLp f)).coeFn_toLp
  let P₀_lin : E →ₗ[ℂ] E :=
    { toFun := P₀_fun
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [hP₀_ae_fun (f + g), Lp.coeFn_add (P₀_fun f) (P₀_fun g),
          hP₀_ae_fun f, hP₀_ae_fun g, Lp.coeFn_add f g] with x hfg hsum hf hg hadd
        rw [hfg, hsum, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx, hadd]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [hP₀_ae_fun (c • f), Lp.coeFn_smul c (P₀_fun f),
          hP₀_ae_fun f, Lp.coeFn_smul c f] with x hcf hsmul hf hc
        rw [hcf, hsmul, Pi.smul_apply, hf]
        by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx, hc] }
  let P₀ : E →L[ℂ] E := P₀_lin.mkContinuous 1 fun f ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
    change eLpNorm (P₀_fun f) 2 volume ≤ eLpNorm f 2 volume
    rw [eLpNorm_congr_ae (hP₀_ae_fun f)]
    exact eLpNorm_indicator_le (f : ℝ → ℂ) hIoi_null
  have hP₀_ae (f : E) : (P₀ f : ℝ → ℂ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) :=
    hP₀_ae_fun f
  have hP₀_idem (f : E) : P₀ (P₀ f) = P₀ f := by
    apply Lp.ext
    filter_upwards [hP₀_ae (P₀ f), hP₀_ae f] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [hx]
    · simp [hx, h2]
  have hP₀_sa (f g : E) : ⟪P₀ f, g⟫_ℂ = ⟪f, P₀ g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hP₀_ae f, hP₀_ae g] with x hf hg
    rw [hf, hg]
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
  let K : Submodule ℂ E := LinearMap.ker (ContinuousLinearMap.id ℂ E - P₀).toLinearMap
  have hmemK (f : E) : f ∈ K ↔ P₀ f = f := by
    change f - P₀ f = 0 ↔ P₀ f = f
    rw [sub_eq_zero, eq_comm]
  have hK_closed : IsClosed (K : Set E) :=
    isClosed_singleton.preimage (ContinuousLinearMap.id ℂ E - P₀).continuous
  have hK_comp : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_sep : SeparableSpace K := inferInstance
  have hK_inf : ¬ FiniteDimensional ℂ K := by
    intro hfin
    let s (n : ℕ) : Set ℝ := Ioo (n : ℝ) ((n : ℝ) + 1)
    have hs_meas (n : ℕ) : MeasurableSet (s n) := measurableSet_Ioo
    have hs_vol (n : ℕ) : volume (s n) = 1 := by simp [s, Real.volume_Ioo]
    let eE (n : ℕ) : E :=
      indicatorConstLp 2 (hs_meas n) (by rw [hs_vol n]; exact ENNReal.one_ne_top) (1 : ℂ)
    have heK_mem (n : ℕ) : eE n ∈ K := by
      rw [hmemK]
      apply Lp.ext
      filter_upwards [hP₀_ae (eE n), indicatorConstLp_coeFn (μ := volume) (p := 2)
        (hs := hs_meas n) (hμs := by rw [hs_vol n]; exact ENNReal.one_ne_top) (c := (1 : ℂ))]
        with x h1 h2
      rw [h1]
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · simp [hx]
      · rw [indicator_of_notMem hx, h2]
        have hnot : x ∉ s n := by
          simp only [s, mem_Ioo, mem_Ioi, not_lt, not_and] at hx ⊢
          intro hlt
          linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [indicator_of_notMem hnot]
    let eK (n : ℕ) : K := ⟨eE n, heK_mem n⟩
    have heK_ortho : Orthonormal ℂ eK := by
      constructor
      · intro n
        change ‖eE n‖ = 1
        rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp [measureReal_def, hs_vol n]
      · intro m n hmn
        change ⟪eE m, eE n⟫_ℂ = 0
        rw [L2.inner_def]
        have hdisj : Disjoint (s m) (s n) := by
          rw [Set.disjoint_left]
          intro x hxm hxn
          simp only [s, mem_Ioo] at hxm hxn
          rcases lt_or_gt_of_ne hmn with hlt | hgt
          · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
            linarith
          · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
            linarith
        have hae : (fun x ↦ ⟪eE m x, eE n x⟫_ℂ) =ᵐ[volume] fun _ ↦ 0 := by
          filter_upwards [indicatorConstLp_coeFn (μ := volume) (p := 2) (hs := hs_meas m)
              (hμs := by rw [hs_vol m]; exact ENNReal.one_ne_top) (c := (1 : ℂ)),
            indicatorConstLp_coeFn (μ := volume) (p := 2) (hs := hs_meas n)
              (hμs := by rw [hs_vol n]; exact ENNReal.one_ne_top) (c := (1 : ℂ))] with x hm hn
          rw [hm, hn]
          by_cases hxm : x ∈ s m
          · have hxn : x ∉ s n := Set.disjoint_left.mp hdisj hxm
            simp [hxn]
          · simp [hxm]
        rw [integral_congr_ae hae, integral_zero]
    let N := Module.finrank ℂ K + 1
    have hli : LinearIndependent ℂ (fun i : Fin N ↦ eK i.val) :=
      (Orthonormal.linearIndependent
        ⟨fun i ↦ heK_ortho.1 i.val, fun i j hij ↦ heK_ortho.2 (Fin.val_injective.ne hij)⟩)
    have hle := hli.fintype_card_le_finrank
    simp [N] at hle
  let T (s : ℝ) (f : E) : E := DomAddAct.mk (-s) +ᵥ f
  have hT_ae (s : ℝ) (f : E) : (T s f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (-s + x) :=
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-s)) f
  have hT_cont : Continuous (fun p : ℝ × E ↦ T p.1 p.2) :=
    (DomAddAct.continuous_mk.comp (continuous_neg.comp continuous_fst)).vadd continuous_snd
  have hT_norm (s : ℝ) (f : E) : ‖T s f‖ = ‖f‖ := DomAddAct.norm_vadd_Lp _ f
  have hT_add (s : ℝ) (f g : E) : T s (f + g) = T s f + T s g := DomAddAct.vadd_Lp_add _ f g
  have hT_smul (s : ℝ) (c : ℂ) (f : E) : T s (c • f) = c • T s f := by
    apply Lp.ext
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (-s)
    filter_upwards [hT_ae s (c • f), Lp.coeFn_smul c (T s f), hT_ae s f,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3]
    exact h4
  have hT_inv (s : ℝ) (f : E) : T (-s) (T s f) = f := by
    apply Lp.ext
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (- -s)
    filter_upwards [hT_ae (-s) (T s f),
      hmp.quasiMeasurePreserving.ae_eq_comp (hT_ae s f)] with x h1 h2
    rw [h1]
    have h2' : (T s f : ℝ → ℂ) (- -s + x) = f (-s + (- -s + x)) := h2
    rw [h2']
    congr 1
    ring
  have hT_inner (s : ℝ) (f g : E) : ⟪T s f, g⟫_ℂ = ⟪f, T (-s) g⟫_ℂ := by
    have h1 : ⟪T s f, T s (T (-s) g)⟫_ℂ = ⟪f, T (-s) g⟫_ℂ :=
      (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left volume (-s))).inner_map_map f _
    have hinv2 : T s (T (-s) g) = g := by
      simpa only [neg_neg] using hT_inv (-s) g
    rwa [hinv2] at h1
  have hT_memK {s : ℝ} (hs : 0 ≤ s) {f : E} (hf : f ∈ K) : T s f ∈ K := by
    rw [hmemK] at hf ⊢
    apply Lp.ext
    have hf_ae : (f : ℝ → ℂ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) := by
      have h := hP₀_ae f
      rwa [hf] at h
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (-s)
    filter_upwards [hP₀_ae (T s f), hT_ae s f,
      hmp.quasiMeasurePreserving.ae_eq_comp hf_ae] with x h1 h2 h3
    rw [h1]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [hx]
    · rw [indicator_of_notMem hx, h2]
      have h3' : f (-s + x) = (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) (-s + x) := h3
      rw [h3']
      have hle : -s + x ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt] at hx ⊢
        linarith
      rw [indicator_of_notMem hle]
  let V (s : ℝ) (hs : 0 ≤ s) : K →ₗ[ℂ] K :=
    { toFun := fun f ↦ ⟨T s f.1, hT_memK hs f.2⟩
      map_add' := fun f g ↦ Subtype.ext (hT_add s f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (hT_smul s c f.1) }
  let W (s : ℝ) : K →ₗ[ℂ] K :=
    { toFun := fun f ↦ ⟨P₀ (T (-s) f.1), (hmemK _).mpr (hP₀_idem _)⟩
      map_add' := fun f g ↦ Subtype.ext (by simp [hT_add])
      map_smul' := fun c f ↦ Subtype.ext (by simp [hT_smul]) }
  have hW_tendsto (f : K) : Tendsto (fun s : ℝ ↦ ‖W s f‖) atTop (nhds 0) := by
    have hsq_eq (s : ℝ) :
        ‖W s f‖ ^ 2 = ∫ x, (Ioi s).indicator (fun y ↦ ‖(f.1 : ℝ → ℂ) y‖ ^ 2) x ∂volume := by
      have h1 : ‖W s f‖ ^ 2 = ∫ x, ‖(P₀ (T (-s) f.1) : ℝ → ℂ) x‖ ^ 2 ∂volume := by
        change ‖P₀ (T (-s) f.1)‖ ^ 2 = _
        simpa only [Lp.toLp_coeFn] using norm_sq_toLp_two (Lp.memLp (P₀ (T (-s) f.1)))
      rw [h1]
      have h2 : ∫ x, ‖(P₀ (T (-s) f.1) : ℝ → ℂ) x‖ ^ 2 ∂volume =
          ∫ x, (Ioi (0 : ℝ)).indicator (fun y ↦ ‖(f.1 : ℝ → ℂ) (s + y)‖ ^ 2) x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hP₀_ae (T (-s) f.1), hT_ae (-s) f.1] with x hp ht
        rw [hp]
        by_cases hx : x ∈ Ioi (0 : ℝ)
        · simp only [indicator_of_mem hx, ht, neg_neg]
        · simp [hx]
      rw [h2]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun y : ℝ ↦ (Ioi s).indicator (fun z ↦ ‖(f.1 : ℝ → ℂ) z‖ ^ 2) y) s
      rw [← hshift]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · have hxs : s + x ∈ Ioi s := by simp only [mem_Ioi] at hx ⊢; linarith
        simp [hx, hxs]
      · have hxs : s + x ∉ Ioi s := by simp only [mem_Ioi, not_lt] at hx ⊢; linarith
        simp [hx, hxs]
    have hsq_lim : Tendsto (fun s : ℝ ↦ ‖W s f‖ ^ 2) atTop (nhds 0) := by
      simp_rw [hsq_eq]
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂volume by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x : ℝ ↦ ‖(f.1 : ℝ → ℂ) x‖ ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun s ↦
          ((Lp.aestronglyMeasurable f.1).norm.pow 2).indicator measurableSet_Ioi
      · exact Eventually.of_forall fun s ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Ioi s <;> simp [hx]
      · exact (Lp.memLp f.1).norm.integrable_sq
      · exact ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_ge_atTop x] with s hs
          have hnot : x ∉ Ioi s := by simp only [mem_Ioi, not_lt]; exact hs
          simp [hnot]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_lim.sqrt
  have hK_cont : @ContractibleSpace (K ≃ₗᵢ[ℂ] K) instUnitaryStrongTopologySec3a := by
    refine strongUnitary_contractible_of_shift V W
      (fun s _ f ↦ hT_norm s f.1)
      (fun s _ f ↦ Subtype.ext (by change P₀ (T (-s) (T s f.1)) = f.1; rw [hT_inv, (hmemK f.1).mp f.2]))
      (fun s _ f g ↦ by
        change ⟪T s f.1, g.1⟫_ℂ = ⟪f.1, P₀ (T (-s) g.1)⟫_ℂ
        rw [hT_inner, ← hP₀_sa, (hmemK f.1).mp f.2])
      (fun f ↦ Subtype.ext (by change DomAddAct.mk (-(0 : ℝ)) +ᵥ f.1 = f.1; simp))
      (fun f ↦ Subtype.ext (by
        change P₀ (DomAddAct.mk (- -(0 : ℝ)) +ᵥ f.1) = f.1
        simp [(hmemK f.1).mp f.2]))
      (Continuous.subtype_mk
        (hT_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _)
      (Continuous.subtype_mk
        (P₀.continuous.comp (hT_cont.comp ((continuous_neg.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))) _)
      hW_tendsto
  exact ⟨K, inferInstance, inferInstance, hK_comp, hK_sep, hK_inf, hK_cont⟩

private theorem strongUnitary_contractible [SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ContractibleSpace U := by
  obtain ⟨K, _, _, _, _, hK_inf, hK_contractible⟩ := exists_separable_infDim_contractible_unitary
  obtain ⟨eH⟩ := exists_linearIsometryEquiv_l2_nat (H := H) hinf
  obtain ⟨eK⟩ := exists_linearIsometryEquiv_l2_nat (H := K) hK_inf
  let e : H ≃ₗᵢ[ℂ] K := eH.trans eK.symm
  let conj : U ≃ₜ (K ≃ₗᵢ[ℂ] K) :=
    { toFun := fun u ↦ (e.symm.trans u).trans e
      invFun := fun v ↦ (e.trans v).trans e.symm
      left_inv := fun u ↦ by ext x; simp
      right_inv := fun v ↦ by ext x; simp
      continuous_toFun := by
        rw [continuous_induced_rng]
        refine continuous_pi fun x ↦ ?_
        change Continuous (fun u : U ↦ e (u (e.symm x)))
        exact e.continuous.comp (strongUnitary_continuous_apply (e.symm x))
      continuous_invFun := by
        rw [continuous_induced_rng]
        refine continuous_pi fun x ↦ ?_
        change Continuous (fun v : K ≃ₗᵢ[ℂ] K ↦ e.symm (v (e x)))
        exact e.symm.continuous.comp (strongUnitary_continuous_apply (e x)) }
  exact conj.contractibleSpace

include hν in
/-- Paper: Remark 7.3.1.6, p. 329. The strong unitary group of the regular
Hilbert space of a group with surjective module is contractible. -/
theorem regularL2_strongUnitary_contractible (m : G →ₜ* ℝ≥0ˣ) (_hm : IsModulation m)
    (_hsurj : Surjective m) : ContractibleSpace (RegularL2 ν ≃ₗᵢ[ℂ] RegularL2 ν) := by
  have : SeparableSpace (RegularL2 ν) := regularL2_separable ν
  exact strongUnitary_contractible (regularL2_infiniteDimensional ν m _hm _hsurj)

end Unitary

end Regular

section Transform

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
  (ν : Measure G) [hν : ν.IsHaarMeasure]
  (ν₁ : Measure m.toMonoidHom.ker) [hν₁ : ν₁.IsHaarMeasure]

include hm hν hν₁

local notation "K" => m.toMonoidHom.ker

omit [T2Space G] in
/-- Left translation by the kernel variable preserves square integrability on the product. -/
private theorem regularTranslate_memLp_prod (f : RegularL2 ν) :
    MemLp (fun p : K × G ↦ f ((p.1 : G)⁻¹ * p.2)) 2 (ν₁.prod ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have hshift : MeasurePreserving (fun p : K × G ↦ (p.1, (p.1 : G)⁻¹ * p.2))
      (ν₁.prod ν) (ν₁.prod ν) :=
    (MeasurePreserving.id ν₁).skew_product (g := fun k x ↦ (k : G)⁻¹ * x)
      (by unfold uncurry; fun_prop)
      (ae_of_all _ fun k ↦ (measurePreserving_mul_left ν (k : G)⁻¹).map_eq)
  exact ((Lp.memLp f).comp_snd ν₁).comp_measurePreserving hshift

/-- Paper: (7.3.2.1), p. 331. The character-weighted translate of an L²
representative is integrable on almost every norm-one fiber. -/
theorem regularIsotypic_ae_integrable (ω : PontryaginDual K) (f : RegularL2 ν) :
    ∀ᵐ x ∂ν, Integrable (fun k : K ↦ star (ω k : ℂ) * f ((k : G)⁻¹ * x)) ν₁ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have hsq := (regularTranslate_memLp_prod m hm ν ν₁ f).norm.integrable_sq
  filter_upwards [hsq.prod_left_ae] with x hx
  have hmeas : StronglyMeasurable (fun k : K ↦ f ((k : G)⁻¹ * x)) :=
    (Lp.stronglyMeasurable f).comp_measurable (by fun_prop)
  have h₂ := (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hx
  exact (h₂.integrable (by norm_num)).bdd_mul (c := 1)
    (by fun_prop) (ae_of_all _ fun k ↦ by simp)

/-- The Hilbert-space integral of weighted translates agrees almost everywhere
with the scalar fiber integral. -/
private theorem regularIsotypic_integral_ae (ω : PontryaginDual K) (f : RegularL2 ν)
    (hint : Integrable (fun k : K ↦ star (ω k : ℂ) • regularTranslate ν (k : G) f) ν₁) :
    ((∫ k : K, star (ω k : ℂ) • regularTranslate ν (k : G) f ∂ν₁ : RegularL2 ν) : G → ℂ)
      =ᵐ[ν] fun x ↦ ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * x) ∂ν₁ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  let U (k : K) (f : RegularL2 ν) := star (ω k : ℂ) • regularTranslate ν (k : G) f
  let F (k : K) (x : G) := star (ω k : ℂ) * f ((k : G)⁻¹ * x)
  -- On a set of finite measure the translated L² integrand is also in L¹.
  have hFin (s : Set G) (hμs : ν s < ∞) :
      Integrable (uncurry F) (ν₁.prod (ν.restrict s)) := by
    have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
    have h₂ := (regularTranslate_memLp_prod m hm ν ν₁ f).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := s)))
    exact (h₂.integrable (by norm_num)).bdd_mul (c := 1)
      (show Continuous (fun p : K × G ↦ star (ω p.1 : ℂ)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simp)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top (∫ k : K, U k f ∂ν₁) (by norm_num) hs.ne
  · exact fun s _ hs ↦ (hFin s hs).integral_prod_right
  · intro s hs hμs
    -- Pairing with the indicator of s computes the set integral of an L² class.
    let e := indicatorConstLp (μ := ν) 2 hs hμs.ne (1 : ℂ)
    have he (u : RegularL2 ν) : ⟪e, u⟫_ℂ = ∫ x in s, u x ∂ν := by
      simpa [e] using L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs hμs.ne (1 : ℂ) u
    rw [← he]
    change ⟪e, ∫ k : K, U k f ∂ν₁⟫_ℂ = ∫ x in s, ∫ k : K, F k x ∂ν₁ ∂ν
    rw [← integral_inner hint e, ← integral_integral_swap (hFin s hμs)]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    change ⟪e, U k f⟫_ℂ = ∫ x in s, F k x ∂ν
    rw [he]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [Lp.coeFn_smul (star (ω k : ℂ)) (regularTranslate ν (k : G) f),
      regularTranslate_ae_eq ν (k : G) f] with x h₁ h₂
    exact h₁.trans (congrArg (star (ω k : ℂ) * ·) h₂)

/-- Paper: (7.3.2.1), p. 331. Fiber averaging defines a continuous linear
operator on Haar L² with its stated almost-everywhere formula. -/
theorem existsUnique_regularIsotypicIntegral (ω : PontryaginDual K) :
    ∃! P : RegularL2 ν →L[ℂ] RegularL2 ν, ∀ f : RegularL2 ν,
      (P f : G → ℂ) =ᵐ[ν] fun x ↦ ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * x) ∂ν₁ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let U (k : K) (f : RegularL2 ν) := star (ω k : ℂ) • regularTranslate ν (k : G) f
  have hi (f : RegularL2 ν) : Integrable (fun k ↦ U k f) ν₁ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (show Continuous (fun k : K ↦ star (ω k : ℂ)) by fun_prop).smul
      ((DomMulAct.continuous_mk.comp continuous_subtype_val.inv).smul continuous_const)
  let A : RegularL2 ν →ₗ[ℂ] RegularL2 ν :=
    { toFun := fun f ↦ ∫ k : K, U k f ∂ν₁
      map_add' := fun f g ↦ by
        simpa only [U, regularTranslate, smul_add] using integral_add (hi f) (hi g)
      map_smul' := fun c f ↦ by
        change (∫ k : K, U k (c • f) ∂ν₁) = c • ∫ k : K, U k f ∂ν₁
        rw [← integral_smul]
        apply integral_congr_ae
        exact ae_of_all _ fun k ↦ by
          simp only [U, regularTranslate, smul_comm (DomMulAct.mk _) c, smul_comm (star _) c] }
  let P := A.mkContinuous (ν₁.real univ) fun f ↦ by
    change ‖∫ k : K, U k f ∂ν₁‖ ≤ ν₁.real univ * ‖f‖
    rw [mul_comm]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun k ↦ by simp [U, regularTranslate, norm_smul]
  have hP (f : RegularL2 ν) :
      (P f : G → ℂ) =ᵐ[ν] fun x ↦ ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * x) ∂ν₁ :=
    regularIsotypic_integral_ae m hm ν ν₁ ω f (hi f)
  refine ⟨P, hP, fun Q hQ ↦ ?_⟩
  ext f : 1
  exact Lp.ext ((hQ f).trans (hP f).symm)

/-- Paper: (7.3.2.1), p. 331. The unnormalized L² isotypic operator is
the continuous linear map given almost everywhere by integration over the kernel. -/
def regularIsotypicIntegral (ω : PontryaginDual K) : RegularL2 ν →L[ℂ] RegularL2 ν :=
  Classical.choose (existsUnique_regularIsotypicIntegral m hm ν ν₁ ω).exists

/-- The Bochner integral of the twisted orbit represents the isotypic average. -/
theorem regularIsotypicIntegral_eq_bochner (ω : PontryaginDual K) (f : RegularL2 ν)
    (hi : Integrable (fun k : K ↦ star (ω k : ℂ) • regularTranslate ν (k : G) f) ν₁) :
    regularIsotypicIntegral m hm ν ν₁ ω f =
      ∫ k : K, star (ω k : ℂ) • regularTranslate ν (k : G) f ∂ν₁ := by
  exact Lp.ext (((existsUnique_regularIsotypicIntegral m hm ν ν₁ ω).exists.choose_spec f).trans
    (regularIsotypic_integral_ae m hm ν ν₁ ω f hi).symm)

/-- Paper: (7.3.2.1), p. 331. The L² average agrees almost everywhere with
the integral using positive translation and the unconjugated character. -/
theorem regularIsotypicIntegral_ae_eq (ω : PontryaginDual K) (f : RegularL2 ν) :
    (regularIsotypicIntegral m hm ν ν₁ ω f : G → ℂ) =ᵐ[ν]
      fun x ↦ ∫ k : K, (ω k : ℂ) * f ((k : G) * x) ∂ν₁ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  refine ((existsUnique_regularIsotypicIntegral m hm ν ν₁ ω).exists.choose_spec f).trans ?_
  apply ae_of_all
  intro x
  symm
  simpa [← Circle.coe_inv_eq_conj] using (integral_inv_eq_self
    (fun k : K ↦ star (ω k : ℂ) * f ((k : G)⁻¹ * x)) ν₁)

variable (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)

include hτ

omit hm hν hν₁ hτ in
/-- Paper: Text following (7.3.2.1), p. 331. The exponential pushforward of
Lebesgue measure is a multiplicative Haar measure on the positive reals. This justifies the
canonical Haar measure convention dt/t used there. -/
theorem positiveRealHaar_isHaarMeasure : positiveRealHaar.IsHaarMeasure := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let μ : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have : μ.IsHaarMeasure := by
    have : IsFiniteMeasureOnCompacts μ :=
      inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
    have : Measure.IsOpenPosMeasure μ :=
      inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure ℝ))
    have : μ.IsMulLeftInvariant :=
      ⟨fun t ↦ (measurePreserving_add_left (volume : Measure ℝ) t.toAdd).map_eq⟩
    constructor
  let h := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let e : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ :=
    { h with
      map_mul' := fun x y ↦ by
        apply Units.ext
        apply NNReal.eq
        change Real.exp (x.toAdd + y.toAdd) = Real.exp x.toAdd * Real.exp y.toAdd
        exact Real.exp_add _ _ }
  have he (x : ℝ) :
      e (Multiplicative.ofAdd x) = Units.mk0 (Real.exp x).toNNReal (by positivity) := by
    apply Units.ext
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (Real.exp_pos x).le).symm
  convert e.isHaarMeasure_map μ using 1
  unfold positiveRealHaar
  congr 1
  funext x
  exact (he x).symm

omit hν hν₁ [MeasurableSpace G] [BorelSpace G] in
/-- Use the section as a coordinate and invert the kernel variable to match the fiber integral. -/
private theorem exists_regularIsotypic_sectionEquiv :
    ∃ j : (K × ℝ≥0ˣ) ≃ₜ* G, ∀ p, j p = (p.1 : G)⁻¹ * τ p.2 := by
  let r : ℝ≥0ˣ ≃ₜ m.toMonoidHom.range :=
    { toFun := fun t ↦ ⟨t, τ t, hτ t⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  let h : (K × ℝ≥0ˣ) ≃ₜ* (K × m.toMonoidHom.range) :=
    { (Homeomorph.inv K).prodCongr r with
      map_mul' := fun a b ↦ Prod.ext (by simp [mul_comm]) rfl }
  let i : m.toMonoidHom.range →ₜ* ℝ≥0ˣ := ⟨m.toMonoidHom.range.subtype, continuous_subtype_val⟩
  let τr := τ.comp i
  obtain ⟨e, he⟩ := hm.exists_prod_equiv τr (fun t ↦ hτ t)
  exact ⟨h.trans e, fun p ↦ he p.1⁻¹ (r p.2)⟩

/-- The unscaled fibre integral belongs to radial L². -/
theorem rawIsotypicComponent_memLp (ω : PontryaginDual K) (f : RegularL2 ν) :
    (∀ᵐ t ∂positiveRealHaar,
      Integrable (fun k : K ↦ star (ω k : ℂ) * f ((k : G)⁻¹ * τ t)) ν₁) ∧
    MemLp (fun t ↦ ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * τ t) ∂ν₁)
      2 positiveRealHaar := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  obtain ⟨j, hj⟩ := exists_regularIsotypic_sectionEquiv m hm τ hτ
  let η := ν₁.prod positiveRealHaar
  have : (η.map j).IsHaarMeasure := j.isHaarMeasure_map η
  -- Both Haar measures on G differ by a finite positive scalar.
  have hmem : MemLp (f : G → ℂ) 2 (η.map j) := by
    rw [Measure.isMulLeftInvariant_eq_smul (η.map j) ν]
    exact (Lp.memLp f).smul_measure_nnreal
  have hcomp := hmem.comp_of_map j.continuous.measurable.aemeasurable
  have hweighted : MemLp (fun p : K × ℝ≥0ˣ ↦ star (ω p.1 : ℂ) * f (j p)) 2 η := by
    apply hcomp.of_le
    · have hc : Continuous (fun p : K × ℝ≥0ˣ ↦ star (ω p.1 : ℂ)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hcomp.aestronglyMeasurable
    · exact ae_of_all _ fun p ↦ by simp
  constructor
  · simpa only [hj] using
      (memLp_two_prod_left_ae hweighted).mono fun t ht ↦ ht.integrable (by norm_num)
  · simpa only [hj] using memLp_two_integral_prod_left hweighted

/-- The radial L² class of the fibre integral against the given kernel measure. -/
def rawIsotypicComponent (ω : PontryaginDual K) (f : RegularL2 ν) :
    RegularL2 positiveRealHaar :=
  (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω f).2.toLp
    (fun t ↦ ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * τ t) ∂ν₁)

/-- Almost-everywhere equality on the group pulls back to almost-everywhere equality
on almost every section fiber. -/
private theorem regularIsotypic_section_ae {u v : G → ℂ} (huv : u =ᵐ[ν] v) :
    ∀ᵐ t ∂positiveRealHaar, ∀ᵐ a : K ∂ν₁, u ((a : G)⁻¹ * τ t) = v ((a : G)⁻¹ * τ t) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  obtain ⟨j, hj⟩ := exists_regularIsotypic_sectionEquiv m hm τ hτ
  let η := ν₁.prod positiveRealHaar
  have : (η.map j).IsHaarMeasure := j.isHaarMeasure_map η
  have hmap : QuasiMeasurePreserving j η ν :=
    ⟨j.continuous.measurable.aemeasurable, Measure.absolutelyContinuous_isHaarMeasure _ _⟩
  have hp : ∀ᵐ t ∂positiveRealHaar, ∀ᵐ a : K ∂ν₁, u (j (a, t)) = v (j (a, t)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (hmap.ae_eq_comp huv))
  simpa only [hj] using hp

/-- One constant bounds all the finite sums of squared coordinate norms.
It records the total mass of the kernel and the change of Haar normalization. -/
private theorem exists_regularIsotypicComponent_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : RegularL2 ν) (s : Finset (PontryaginDual K)),
      ∑ ω ∈ s, ‖rawIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  obtain ⟨j, hj⟩ := exists_regularIsotypic_sectionEquiv m hm τ hτ
  let η := ν₁.prod positiveRealHaar
  have : (η.map j).IsHaarMeasure := j.isHaarMeasure_map η
  let c := Measure.haarScalarFactor (η.map j) ν
  have hμ : η.map j = c • ν := Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨ν₁.real univ * (c : ℝ), mul_nonneg measureReal_nonneg c.coe_nonneg, fun f s ↦ ?_⟩
  have hmem : MemLp (f : G → ℂ) 2 (η.map j) := hμ ▸ (Lp.memLp f).smul_measure_nnreal
  have hcomp := hmem.comp_of_map j.continuous.measurable.aemeasurable
  have hb := sum_sq_character_integral_prod_le ν₁ hcomp
    (fun ω ↦ rawIsotypicComponent m hm ν ν₁ τ hτ ω f) (fun ω ↦ by
      simpa only [rawIsotypicComponent, Function.comp_apply, hj] using (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω f).2.coeFn_toLp) s
  have hn : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
    simpa only [Lp.toLp_coeFn] using norm_sq_toLp_two (Lp.memLp f)
  have heq : ∫ x, ‖f x‖ ^ 2 ∂η.map j = ∫ p, ‖f (j p)‖ ^ 2 ∂η :=
    integral_map j.continuous.measurable.aemeasurable (hmem.aestronglyMeasurable.norm.pow 2)
  calc
    _ ≤ ν₁.real univ * ∫ p, ‖f (j p)‖ ^ 2 ∂η := hb
    _ = _ := by
      rw [← heq, hμ, integral_smul_nnreal_measure, hn, mul_assoc]
      rfl

/-- The unscaled fibre integrals form a square-summable family. -/
theorem rawIsotypicTransform_memℓp (f : RegularL2 ν) :
    Memℓp (fun ω : PontryaginDual K ↦ rawIsotypicComponent m hm ν ν₁ τ hτ ω f) 2 := by
  obtain ⟨C, _, hC⟩ := exists_regularIsotypicComponent_bound m hm ν ν₁ τ hτ
  apply memℓp_gen' (C := C * ‖f‖ ^ 2)
  intro s
  simpa using hC f s

/-- Lift each prescribed coefficient along the section and multiply by its character.
The lifts are orthogonal, have a common squared-norm scale, and have the expected
character integrals. -/
private theorem exists_regularIsotypic_synthesisFamily
    (y : lp (fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2) :
    ∃ (B : ℝ) (v : PontryaginDual K → RegularL2 ν),
      (∀ ω, ‖v ω‖ ^ 2 = B * ‖y ω‖ ^ 2) ∧
      (Pairwise fun χ ψ ↦ ⟪v χ, v ψ⟫_ℂ = 0) ∧
      ∀ χ ω, rawIsotypicComponent m hm ν ν₁ τ hτ χ (v ω) =
        (∫ a, star (χ a : ℂ) * (ω a : ℂ) ∂ν₁) • y ω := by
  classical
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hm.1.isCompact_preimage (isCompact_singleton (x := 1)))
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  obtain ⟨j, hj⟩ := exists_regularIsotypic_sectionEquiv m hm τ hτ
  have : SecondCountableTopology (K × ℝ≥0ˣ) := j.toHomeomorph.isEmbedding.secondCountableTopology
  let η := ν₁.prod positiveRealHaar
  have : (ν.map j.symm).IsHaarMeasure := j.symm.isHaarMeasure_map ν
  let c := Measure.haarScalarFactor (ν.map j.symm) η
  have hμ : ν.map j.symm = c • η := Measure.isMulLeftInvariant_eq_smul _ _
  have hint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : K × ℝ≥0ˣ → E) :
      ∫ x, F (j.symm x) ∂ν = c • ∫ p, F p ∂η := by
    have he := integral_map_equiv (μ := ν) j.symm.toHomeomorph.toMeasurableEquiv F
    change ∫ p, F p ∂ν.map j.symm = ∫ x, F (j.symm x) ∂ν at he
    rw [← he, hμ, integral_smul_nnreal_measure]
  let A (ω : PontryaginDual K) (p : K × ℝ≥0ˣ) : ℂ := (ω p.1 : ℂ) * y ω p.2
  have hA (ω : PontryaginDual K) : MemLp (A ω) 2 η := by
    have hy := (Lp.memLp (y ω)).comp_snd ν₁
    apply hy.of_le
    · have hc : Continuous (fun p : K × ℝ≥0ˣ ↦ (ω p.1 : ℂ)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hy.aestronglyMeasurable
    · exact ae_of_all _ fun p ↦ by simp [A]
  have hv (ω : PontryaginDual K) : MemLp (A ω ∘ j.symm) 2 ν :=
    (show MemLp (A ω) 2 (ν.map j.symm) from hμ ▸ (hA ω).smul_measure_nnreal).comp_of_map
      j.symm.continuous.measurable.aemeasurable
  let v (ω : PontryaginDual K) := (hv ω).toLp (A ω ∘ j.symm)
  refine ⟨(c : ℝ) * ν₁.real univ, v, fun ω ↦ ?_, fun χ ψ hχψ ↦ ?_, fun χ ω ↦ ?_⟩
  · have hy : ‖y ω‖ ^ 2 = ∫ t, ‖y ω t‖ ^ 2 ∂positiveRealHaar := by
      simpa only [Lp.toLp_coeFn] using norm_sq_toLp_two (Lp.memLp (y ω))
    rw [norm_sq_toLp_two (hv ω), hy]
    have he := hint (fun p ↦ ‖A ω p‖ ^ 2)
    change ∫ x, ‖A ω (j.symm x)‖ ^ 2 ∂ν = _ at he ⊢
    rw [he]
    have he' := integral_fun_snd (μ := ν₁) (ν := positiveRealHaar) (fun t ↦ ‖y ω t‖ ^ 2)
    simp only [A, norm_mul, Circle.norm_coe, one_mul]
    rw [he', mul_assoc]
    rfl
  · change ⟪v χ, v ψ⟫_ℂ = 0
    rw [L2.inner_def]
    let F (p : K × ℝ≥0ˣ) := (star (χ p.1 : ℂ) * (ψ p.1 : ℂ)) *
      (star (y χ p.2) * y ψ p.2)
    calc
      _ = ∫ x, F (j.symm x) ∂ν := by
        apply integral_congr_ae
        filter_upwards [(hv χ).coeFn_toLp, (hv ψ).coeFn_toLp] with x hx hy
        change ⟪v χ x, v ψ x⟫_ℂ = _
        rw [show v χ x = _ from hx, show v ψ x = _ from hy]
        simp only [RCLike.inner_apply, Function.comp_apply, F, A, starRingEnd_apply, star_mul']
        ring
      _ = 0 := by
        rw [hint, show (∫ p, F p ∂η) = _ from integral_prod_mul
          (fun a ↦ star (χ a : ℂ) * (ψ a : ℂ)) (fun t ↦ star (y χ t) * y ψ t)]
        rw [integral_character_pair ν₁ χ ψ]
        simp [hχψ]
  · let d := ∫ a, star (χ a : ℂ) * (ω a : ℂ) ∂ν₁
    apply Lp.ext
    have hC := (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ χ (v ω)).2.coeFn_toLp
    have ha := regularIsotypic_section_ae m hm ν ν₁ τ hτ (hv ω).coeFn_toLp
    filter_upwards [hC, Lp.coeFn_smul d (y ω), ha] with t ht hs hrep
    change rawIsotypicComponent m hm ν ν₁ τ hτ χ (v ω) t = (d • y ω) t
    rw [show rawIsotypicComponent m hm ν ν₁ τ hτ χ (v ω) t = _ from ht, hs]
    change _ = d * y ω t
    rw [show d * y ω t = _ from (integral_mul_const (y ω t) _).symm]
    apply integral_congr_ae
    filter_upwards [hrep] with a ha
    rw [show v ω ((a : G)⁻¹ * τ t) = _ from ha]
    simp only [Function.comp_apply, ← hj (a, t), j.symm_apply_apply, A, mul_assoc]

/-- Paper: Text following (7.3.2.1), p. 331. The ambient Haar measure has density
`c` relative to probability Haar on the kernel times `dt/t`. -/
def regularIsotypicHaarFactor : ℝ≥0 :=
  letI : (canonicalModulatedHaar m hm).IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  Measure.haarScalarFactor ν (canonicalModulatedHaar m hm)

/-- Paper: Text following (7.3.2.1), p. 331. The positive density is characterized
by the product decomposition along every section, using probability Haar on the kernel. -/
theorem regularIsotypicHaarFactor_spec :
    0 < regularIsotypicHaarFactor m hm ν ∧
      ν = regularIsotypicHaarFactor m hm ν •
        ((((ν₁ univ)⁻¹ • ν₁).prod positiveRealHaar).map
          (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : (canonicalModulatedHaar m hm).IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hν1_ne0 : ν₁ univ ≠ 0 := (isOpen_univ.measure_pos ν₁ univ_nonempty).ne'
  have hν1_top : ν₁ univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  let μ₁ : Measure K := (ν₁ univ)⁻¹ • ν₁
  have : μ₁.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul ν₁ (ENNReal.inv_ne_zero.mpr hν1_top) (ENNReal.inv_ne_top.mpr hν1_ne0)
  have hμ₁_univ : μ₁ univ = 1 := by
    simp only [μ₁, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hν1_ne0 hν1_top
  have hcan := canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁_univ
  refine ⟨?_, ?_⟩
  · change 0 < Measure.haarScalarFactor ν (canonicalModulatedHaar m hm)
    exact Measure.haarScalarFactor_pos_of_isHaarMeasure ν (canonicalModulatedHaar m hm)
  · rw [← hcan]
    change ν = Measure.haarScalarFactor ν (canonicalModulatedHaar m hm) •
      canonicalModulatedHaar m hm
    exact Measure.isMulLeftInvariant_eq_smul ν (canonicalModulatedHaar m hm)

omit hm hν₁ hτ in
/-- Rescaling a Haar measure by an extended nonnegative scalar fixes the measure only for 1. -/
private theorem haar_eq_of_smul_eq_self {a : ℝ≥0∞} (ha : a • ν = ν) : a = 1 := by
  obtain ⟨s, hs_comp, hs_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hpos : ν s ≠ 0 :=
    ((isOpen_interior.measure_pos ν ⟨1, mem_interior_iff_mem_nhds.mpr hs_nhds⟩).trans_le
      (measure_mono interior_subset)).ne'
  have htop : ν s ≠ ∞ := hs_comp.measure_lt_top.ne
  have h := congrArg (fun μ : Measure G ↦ μ s) ha
  simp only [smul_apply, smul_eq_mul] at h
  exact (ENNReal.mul_left_inj hpos htop).mp (by simpa using h)

omit hν₁ hτ in
/-- Paper: Situation 7.3.0.1, p. 326. The companion Haar measure on the kernel
is uniquely determined by the product formula, independently of the section. -/
theorem existsUnique_regularL2_companionHaar (_hsurj : Surjective m) :
    ∃! κ : Measure K, κ.IsHaarMeasure ∧ ∀ σ : ℝ≥0ˣ →ₜ* G, RightInverse σ m →
      (κ.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2) = ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : SecondCountableTopology K := Subtype.secondCountableTopology (K : Set G)
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  let μ₀ : Measure K := Measure.haar
  have hμ₀_ne0 : μ₀ univ ≠ 0 := (isOpen_univ.measure_pos μ₀ univ_nonempty).ne'
  have hμ₀_top : μ₀ univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  let μ₁ : Measure K := (μ₀ univ)⁻¹ • μ₀
  have : μ₁.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul μ₀ (ENNReal.inv_ne_zero.mpr hμ₀_top) (ENNReal.inv_ne_top.mpr hμ₀_ne0)
  have hμ₁_univ : μ₁ univ = 1 := by
    simp only [μ₁, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ₀_ne0 hμ₀_top
  have : (canonicalModulatedHaar m hm).IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  let c : ℝ≥0 := regularIsotypicHaarFactor m hm ν
  have hc_pos : 0 < c :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure ν (canonicalModulatedHaar m hm)
  have hν_eq : ν = c • canonicalModulatedHaar m hm :=
    Measure.isMulLeftInvariant_eq_smul ν (canonicalModulatedHaar m hm)
  let κ : Measure K := (c : ℝ≥0∞) • μ₁
  have hκ_haar : κ.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul μ₁ (by exact_mod_cast hc_pos.ne') ENNReal.coe_ne_top
  have hκ_prod (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m) :
      (κ.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2) = ν := by
    have hq : Measurable (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2) :=
      Continuous.measurable (by fun_prop)
    have hcan := canonicalModulatedHaar_eq_map_prod m hm σ hσ μ₁ hμ₁_univ
    rw [hν_eq, hcan]
    simp only [κ, Measure.prod_smul_left]
    rw [Measure.map_smul _ hq.aemeasurable]
    rfl
  refine ⟨κ, ⟨hκ_haar, hκ_prod⟩, ?_⟩
  rintro κ' ⟨hκ'_haar, hκ'_prod⟩
  obtain ⟨τr, hτr⟩ := hm.exists_section
  let r : ℝ≥0ˣ →ₜ* m.toMonoidHom.range :=
    ⟨(MonoidHom.id ℝ≥0ˣ).codRestrict m.toMonoidHom.range (fun t ↦ _hsurj t),
      continuous_id.subtype_mk _⟩
  let σ : ℝ≥0ˣ →ₜ* G := τr.comp r
  have hσ : RightInverse σ m := fun t ↦ hτr (r t)
  have hq : Measurable (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2) :=
    Continuous.measurable (by fun_prop)
  let d : ℝ≥0 := Measure.haarScalarFactor κ' κ
  have hd : κ' = d • κ := Measure.isMulLeftInvariant_eq_smul κ' κ
  have hsmul : ((d : ℝ≥0∞)) • ν = ν := by
    calc
      (d : ℝ≥0∞) • ν = (d : ℝ≥0∞) • ((κ.prod positiveRealHaar).map
            (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2)) := by rw [hκ_prod σ hσ]
      _ = (((d : ℝ≥0∞) • κ).prod positiveRealHaar).map
            (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2) := by
          conv_rhs => rw [Measure.prod_smul_left, Measure.map_smul _ hq.aemeasurable]
      _ = (κ'.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * σ z.2) := by
          rw [hd]; rfl
      _ = ν := hκ'_prod σ hσ
  have hd1 : (d : ℝ≥0∞) = 1 := haar_eq_of_smul_eq_self ν hsmul
  have hd1' : d = 1 := by exact_mod_cast hd1
  rw [hd, hd1', one_smul]

/-- Paper: Text following (7.3.2.1), p. 331. For companion measures the ambient
density relative to probability Haar equals the mass of the kernel. -/
theorem regularIsotypicHaarFactor_of_companion
    (hprod : (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) = ν) :
    (regularIsotypicHaarFactor m hm ν : ℝ) = ν₁.real univ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  have hν₁_ne0 : ν₁ univ ≠ 0 := (isOpen_univ.measure_pos ν₁ univ_nonempty).ne'
  have hν₁_top : ν₁ univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  have hq : Measurable (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) :=
    Continuous.measurable (by fun_prop)
  have hspec := (regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ).2
  have hsmul : ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹) • ν = ν := by
    calc
      ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹) • ν
          = (regularIsotypicHaarFactor m hm ν : ℝ≥0∞) • ((ν₁ univ)⁻¹ • ν) := mul_smul _ _ _
      _ = regularIsotypicHaarFactor m hm ν •
            ((((ν₁ univ)⁻¹ • ν₁).prod positiveRealHaar).map
              (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2)) := by
          rw [Measure.prod_smul_left, Measure.map_smul _ hq.aemeasurable, hprod]
          rfl
      _ = ν := hspec.symm
  have h1 : (regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹ = 1 :=
    haar_eq_of_smul_eq_self ν hsmul
  have heq : (regularIsotypicHaarFactor m hm ν : ℝ≥0∞) = ν₁ univ := by
    calc
      (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)
          = (regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹ * ν₁ univ := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hν₁_ne0 hν₁_top, mul_one]
      _ = ν₁ univ := by rw [h1, one_mul]
  simpa [measureReal_def] using congrArg ENNReal.toReal heq

section RadialAction
omit hm hν hν₁

/-- Paper: Text before (7.3.2.2), p. 331. The compact component of a group element
is the quotient of that element by the section evaluated at its module. -/
def regularIsotypicCompactComponent : G →ₜ* K :=
  let q := ContinuousMonoidHom.id G / τ.comp m
  ⟨q.toMonoidHom.codRestrict K (fun g ↦ m.toMonoidHom.div_mem_ker_iff.mpr (hτ (m g)).symm),
    q.continuous.subtype_mk _⟩

/-- Paper: Text before (7.3.2.2), p. 331. In section coordinates the compact
component recovers the kernel coordinate. -/
theorem regularIsotypicCompactComponent_mul_section (k : K) (t : ℝ≥0ˣ) :
    regularIsotypicCompactComponent m τ hτ ((k : G) * τ t) = k := by
  apply Subtype.ext
  change ((k : G) * τ t) / τ (m ((k : G) * τ t)) = (k : G)
  rw [map_mul, show m (k : G) = 1 from k.property, one_mul, hτ t, mul_div_cancel_right]

/-- Paper: Text before (7.3.2.2), p. 331. Composition with the compact component
extends a character of the kernel to a continuous character of the whole group. -/
def regularIsotypicSectionCharacter (ω : PontryaginDual K) : PontryaginDual G :=
  ω.comp (regularIsotypicCompactComponent m τ hτ)

/-- Paper: Text before (7.3.2.2), p. 331. The extended character takes the value
of the original character at the kernel coordinate, independently of the radial coordinate. -/
theorem regularIsotypicSectionCharacter_mul_section (ω : PontryaginDual K) (k : K) (t : ℝ≥0ˣ) :
    regularIsotypicSectionCharacter m τ hτ ω ((k : G) * τ t) = ω k :=
  congrArg ω (regularIsotypicCompactComponent_mul_section m τ hτ k t)

local instance instBorelPositiveRealSec3a : BorelSpace ℝ≥0ˣ :=
  borelSpace_units_of_continuousInv₀ ℝ≥0
local instance instPositiveRealHaarSec3a : positiveRealHaar.IsHaarMeasure :=
  positiveRealHaar_isHaarMeasure
local instance instSecondCountablePositiveRealSec3a : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
local instance instLocallyCompactPositiveRealSec3a : LocallyCompactSpace ℝ≥0ˣ :=
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  logHomeo.isOpenEmbedding.locallyCompactSpace

/-- Paper: Equation (7.3.2.2), p. 331. On radial L² the group acts by the extended
character times the regular representation of the positive reals. -/
def regularIsotypicRadialAction (ω : PontryaginDual K) :
    G →* (RegularL2 positiveRealHaar →L[ℂ] RegularL2 positiveRealHaar) :=
  let χ := Circle.coeHom.comp (regularIsotypicSectionCharacter m τ hτ ω).toMonoidHom
  let ρ := (regularL2Action positiveRealHaar).comp m.toMonoidHom
  smulMonoidHom.comp (χ.prod ρ)

/-- Paper: Equation (7.3.2.3), p. 331. On any radial L² vector the action multiplies
the inverse radial translate by the character of the compact component. -/
theorem regularIsotypicRadialAction_ae_eq (ω : PontryaginDual K) (g : G)
    (v : RegularL2 positiveRealHaar) :
    (regularIsotypicRadialAction m τ hτ ω g v : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar]
      fun t ↦ (ω (regularIsotypicCompactComponent m τ hτ g) : ℂ) * v ((m g)⁻¹ * t) := by
  change (((ω (regularIsotypicCompactComponent m τ hτ g) : ℂ) •
    regularL2Action positiveRealHaar (m g) v : RegularL2 positiveRealHaar) : ℝ≥0ˣ → ℂ) =ᵐ[_] _
  rw [regularL2Action_apply]
  filter_upwards [Lp.coeFn_smul (ω (regularIsotypicCompactComponent m τ hτ g) : ℂ)
      (regularTranslate positiveRealHaar (m g) v),
    regularTranslate_ae_eq positiveRealHaar (m g) v] with t ht₁ ht₂
  exact ht₁.trans (congrArg ((ω (regularIsotypicCompactComponent m τ hτ g) : ℂ) * ·) ht₂)

/-- Paper: Equation (7.3.2.2), p. 331. The orbit of every radial L² vector is continuous. -/
theorem regularIsotypicRadialAction_continuous (ω : PontryaginDual K)
    (v : RegularL2 positiveRealHaar) :
    Continuous fun g ↦ regularIsotypicRadialAction m τ hτ ω g v := by
  have hχ : Continuous fun g ↦ (ω (regularIsotypicCompactComponent m τ hτ g) : ℂ) :=
    continuous_subtype_val.comp (ω.continuous.comp (regularIsotypicCompactComponent m τ hτ).continuous)
  have hρ : Continuous fun g ↦ regularL2Action positiveRealHaar (m g) v :=
    ((existsUnique_regularL2_action positiveRealHaar).exists.choose_spec.1 v).comp m.continuous
  exact hχ.smul hρ

/-- Paper: Equation (7.3.2.2), p. 331. Each group element preserves the radial inner
product. The representation law supplies its inverse at the inverse group element. -/
theorem regularIsotypicRadialAction_inner (ω : PontryaginDual K) (g : G)
    (v w : RegularL2 positiveRealHaar) :
    ⟪regularIsotypicRadialAction m τ hτ ω g v, regularIsotypicRadialAction m τ hτ ω g w⟫_ℂ =
      ⟪v, w⟫_ℂ := by
  let z : Circle := ω (regularIsotypicCompactComponent m τ hτ g)
  change ⟪(z : ℂ) • regularL2Action positiveRealHaar (m g) v,
    (z : ℂ) • regularL2Action positiveRealHaar (m g) w⟫_ℂ = ⟪v, w⟫_ℂ
  rw [inner_smul_left, inner_smul_right, regularL2Action_inner, ← mul_assoc,
    ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
    Circle.coe_one, one_mul]

end RadialAction

/-- Pushforward of the product Haar measure along section coordinates equals a positive multiple
of the ambient Haar measure determined by the kernel mass and ambient density factor. -/
private theorem regularIsotypic_map_mul_section :
    (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) =
      (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) • ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  have hν₁_ne0 : ν₁ univ ≠ 0 := (isOpen_univ.measure_pos ν₁ univ_nonempty).ne'
  have hν₁_top : ν₁ univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  obtain ⟨hc_pos, hspec⟩ := regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ
  have hc_ne0 : (regularIsotypicHaarFactor m hm ν : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hq : Measurable (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) :=
    Continuous.measurable (by fun_prop)
  have hspec' : ν = ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹) •
      (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) := by
    calc
      ν = regularIsotypicHaarFactor m hm ν •
            ((((ν₁ univ)⁻¹ • ν₁).prod positiveRealHaar).map
              (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2)) := hspec
      _ = (regularIsotypicHaarFactor m hm ν : ℝ≥0∞) •
            ((ν₁ univ)⁻¹ • (ν₁.prod positiveRealHaar).map
              (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2)) := by
          rw [Measure.prod_smul_left, Measure.map_smul _ hq.aemeasurable]
          rfl
      _ = _ := (mul_smul _ _ _).symm
  have hmul : (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) *
      ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹) = 1 := by
    calc
      (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) *
          ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹)
          = (ν₁ univ * (ν₁ univ)⁻¹) *
              ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹ *
                (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)) := by ring
      _ = 1 * 1 := by
          rw [ENNReal.mul_inv_cancel hν₁_ne0 hν₁_top,
            ENNReal.inv_mul_cancel hc_ne0 ENNReal.coe_ne_top]
      _ = 1 := one_mul 1
  calc
    (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2)
        = (1 : ℝ≥0∞) • (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) :=
          (one_smul _ _).symm
    _ = ((ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) *
          ((regularIsotypicHaarFactor m hm ν : ℝ≥0∞) * (ν₁ univ)⁻¹)) •
          (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) := by
          rw [hmul]
    _ = (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) • ν := by
          rw [mul_smul, ← hspec']

/-- Pushforward of the product Haar measure along inverted section coordinates agrees with
the uninverted section pushforward. -/
private theorem regularIsotypic_map_inv_section :
    (ν₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ (z.1 : G)⁻¹ * τ z.2) =
      (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) • ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  let q (z : K × ℝ≥0ˣ) : G := (z.1 : G) * τ z.2
  have hq : Measurable q := Continuous.measurable (by fun_prop)
  have hinv : MeasurePreserving (Prod.map (Inv.inv : K → K) id)
      (ν₁.prod positiveRealHaar) (ν₁.prod positiveRealHaar) :=
    (Measure.measurePreserving_inv ν₁).prod (MeasurePreserving.id positiveRealHaar)
  have hcomp : (fun z : K × ℝ≥0ˣ ↦ (z.1 : G)⁻¹ * τ z.2) = q ∘ Prod.map Inv.inv id := rfl
  rw [hcomp, ← Measure.map_map hq hinv.measurable, hinv.map_eq]
  exact regularIsotypic_map_mul_section m hm ν ν₁ τ hτ

local notation "coeffScale" =>
  ((Real.sqrt (regularIsotypicHaarFactor m hm ν) / ν₁.real univ : ℝ) : ℂ)

/-- Paper: Equation (7.3.2.4), p. 331. The raw integrand is integrable on almost
every fibre, and the normalized coefficient is square-integrable for `dt/t`. -/
theorem regularIsotypicComponent_memLp (ω : PontryaginDual K) (f : RegularL2 ν) :
    (∀ᵐ t ∂positiveRealHaar,
      Integrable (fun k : K ↦ star (ω k : ℂ) * f ((k : G)⁻¹ * τ t)) ν₁) ∧
    MemLp (fun t ↦ coeffScale * ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * τ t) ∂ν₁)
      2 positiveRealHaar := by
  obtain ⟨hi, h₂⟩ := rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω f
  exact ⟨hi, h₂.const_mul _⟩

/-- Paper: Equation (7.3.2.4), p. 331. The radial L² coefficient is the fibre
integral against the given kernel measure multiplied by `√c / ν₁(K)`. -/
def regularIsotypicComponent (ω : PontryaginDual K) (f : RegularL2 ν) :
    RegularL2 positiveRealHaar :=
  coeffScale • rawIsotypicComponent m hm ν ν₁ τ hτ ω f

/-- Paper: Equation (7.3.2.4), p. 331. Any representative of the input class
gives the same radial coefficient almost everywhere, in the section coordinates of the paper. -/
theorem regularIsotypicComponent_ae_eq_of_rep (ω : PontryaginDual K) (f : RegularL2 ν)
    (φ : G → ℂ) (hφ : φ =ᵐ[ν] f) :
    (regularIsotypicComponent m hm ν ν₁ τ hτ ω f : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar]
      fun t ↦ coeffScale * ∫ k : K, (ω k : ℂ) * φ ((k : G) * τ t) ∂ν₁ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have hraw : (rawIsotypicComponent m hm ν ν₁ τ hτ ω f : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar]
      fun t ↦ ∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * τ t) ∂ν₁ :=
    (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω f).2.coeFn_toLp
  have ha := regularIsotypic_section_ae m hm ν ν₁ τ hτ hφ
  filter_upwards [Lp.coeFn_smul coeffScale (rawIsotypicComponent m hm ν ν₁ τ hτ ω f),
    hraw, ha] with t hsmul ht hrep
  change (coeffScale • rawIsotypicComponent m hm ν ν₁ τ hτ ω f : RegularL2 positiveRealHaar) t = _
  rw [hsmul, Pi.smul_apply, smul_eq_mul, ht]
  congr 1
  have heq : (∫ k : K, star (ω k : ℂ) * f ((k : G)⁻¹ * τ t) ∂ν₁) =
      ∫ k : K, star (ω k : ℂ) * φ ((k : G)⁻¹ * τ t) ∂ν₁ := by
    apply integral_congr_ae
    filter_upwards [hrep] with k hk
    rw [hk]
  rw [heq]
  symm
  simpa [← Circle.coe_inv_eq_conj] using
    (integral_inv_eq_self (fun k : K ↦ star (ω k : ℂ) * φ ((k : G)⁻¹ * τ t)) ν₁)

/-- Paper: Display after (7.3.2.1), p. 331. In product coordinates the orthogonal
projection is the normalized radial coefficient times the conjugate kernel character
and the inverse square root of the ambient Haar density. -/
theorem regularIsotypicIntegral_projection_ae_eq (ω : PontryaginDual K) (f : RegularL2 ν) :
    let p := (ν₁.real univ)⁻¹ • regularIsotypicIntegral m hm ν ν₁ ω f
    ∀ᵐ z : K × ℝ≥0ˣ ∂ν₁.prod positiveRealHaar,
      p ((z.1 : G) * τ z.2) = (Real.sqrt (regularIsotypicHaarFactor m hm ν) : ℂ)⁻¹ *
        star (ω z.1 : ℂ) * regularIsotypicComponent m hm ν ν₁ τ hτ ω f z.2 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  let p := (ν₁.real univ)⁻¹ • regularIsotypicIntegral m hm ν ν₁ ω f
  let q (z : K × ℝ≥0ˣ) : G := (z.1 : G) * τ z.2
  have hq_meas : Measurable q := Continuous.measurable (by fun_prop)
  have hq_qmp : QuasiMeasurePreserving q (ν₁.prod positiveRealHaar) ν :=
    ⟨hq_meas.aemeasurable, by
      rw [regularIsotypic_map_mul_section m hm ν ν₁ τ hτ]
      exact Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by simp [h0]⟩
  have hp_ae : (p : G → ℂ) =ᵐ[ν]
      fun x ↦ ((ν₁.real univ : ℂ)⁻¹) * ∫ h : K, (ω h : ℂ) * f ((h : G) * x) ∂ν₁ := by
    filter_upwards [Lp.coeFn_smul (ν₁.real univ)⁻¹ (regularIsotypicIntegral m hm ν ν₁ ω f),
      regularIsotypicIntegral_ae_eq m hm ν ν₁ ω f] with x hx₁ hx₂
    rw [hx₁, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, hx₂]
  have hp_prod := hq_qmp.ae_eq_comp hp_ae
  have hc_prod := (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := positiveRealHaar)).ae_eq_comp
    (regularIsotypicComponent_ae_eq_of_rep m hm ν ν₁ τ hτ ω f f EventuallyEq.rfl)
  have hc_pos : 0 < (regularIsotypicHaarFactor m hm ν : ℝ) := by
    exact_mod_cast (regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ).1
  have hsqrt_ne : (Real.sqrt (regularIsotypicHaarFactor m hm ν) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
  filter_upwards [hp_prod, hc_prod] with ⟨k, t⟩ hp_kt hc_kt
  dsimp only [Function.comp_apply, q] at hp_kt hc_kt
  change p ((k : G) * τ t) = _
  have hint : (∫ h : K, (ω h : ℂ) * f ((h : G) * ((k : G) * τ t)) ∂ν₁) =
      star (ω k : ℂ) * ∫ h : K, (ω h : ℂ) * f ((h : G) * τ t) ∂ν₁ := by
    rw [← integral_const_mul, ← integral_mul_right_eq_self (μ := ν₁)
      (fun h : K ↦ (ω h : ℂ) * f ((h : G) * ((k : G) * τ t))) k⁻¹]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    dsimp only
    have hmul : ((h * k⁻¹ : K) : G) * ((k : G) * τ t) = (h : G) * τ t := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
    rw [hmul, map_mul, Circle.coe_mul, map_inv, Circle.coe_inv_eq_conj, ← RCLike.star_def]
    ring
  rw [hp_kt, hc_kt, hint]
  simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  calc
    ((ν₁.real univ : ℂ)⁻¹) * (star (ω k : ℂ) * ∫ h : K, (ω h : ℂ) * f ((h : G) * τ t) ∂ν₁)
        = ((Real.sqrt (regularIsotypicHaarFactor m hm ν) : ℂ)⁻¹ *
            (Real.sqrt (regularIsotypicHaarFactor m hm ν) : ℂ)) *
          ((ν₁.real univ : ℂ)⁻¹ * (star (ω k : ℂ) *
            ∫ h : K, (ω h : ℂ) * f ((h : G) * τ t) ∂ν₁)) := by
          rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
    _ = _ := by ring

/-- Paper: Lemma 7.3.2.2, p. 333. The normalized coefficient intertwines the regular
representation of the full group with its character action on radial L². -/
theorem regularIsotypicComponent_equivariant (ω : PontryaginDual K) (g : G) (f : RegularL2 ν) :
    regularIsotypicComponent m hm ν ν₁ τ hτ ω (regularL2Action ν g f) =
      regularIsotypicRadialAction m τ hτ ω g (regularIsotypicComponent m hm ν ν₁ τ hτ ω f) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  have hact : (fun x ↦ f (g⁻¹ * x)) =ᵐ[ν] (regularL2Action ν g f : G → ℂ) := by
    rw [regularL2Action_apply]
    exact (regularTranslate_ae_eq ν g f).symm
  have hlhs := regularIsotypicComponent_ae_eq_of_rep m hm ν ν₁ τ hτ ω (regularL2Action ν g f)
    (fun x ↦ f (g⁻¹ * x)) hact
  have hrhs₁ := regularIsotypicRadialAction_ae_eq m τ hτ ω g
    (regularIsotypicComponent m hm ν ν₁ τ hτ ω f)
  have hmp := measurePreserving_mul_left positiveRealHaar (m g)⁻¹
  have hrhs₂ := hmp.quasiMeasurePreserving.ae_eq_comp
    (regularIsotypicComponent_ae_eq_of_rep m hm ν ν₁ τ hτ ω f f EventuallyEq.rfl)
  let kg : K := regularIsotypicCompactComponent m τ hτ g
  have hdecomp : (kg : G) * τ (m g) = g := by
    change (g / τ (m g)) * τ (m g) = g
    exact div_mul_cancel g (τ (m g))
  apply Lp.ext
  filter_upwards [hlhs, hrhs₁, hrhs₂] with t ht₁ ht₂ ht₃
  dsimp only [Function.comp_apply] at ht₃
  rw [ht₁, ht₂, ht₃]
  have hint : (∫ k : K, (ω k : ℂ) * f (g⁻¹ * ((k : G) * τ t)) ∂ν₁) =
      (ω kg : ℂ) * ∫ k : K, (ω k : ℂ) * f ((k : G) * τ ((m g)⁻¹ * t)) ∂ν₁ := by
    rw [← integral_const_mul, ← integral_mul_left_eq_self (μ := ν₁)
      (fun k : K ↦ (ω k : ℂ) * f (g⁻¹ * ((k : G) * τ t))) kg]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    have harg : g⁻¹ * (((kg * k : K) : G) * τ t) = (k : G) * τ ((m g)⁻¹ * t) := by
      conv_lhs => rw [← hdecomp]
      rw [mul_inv_rev, Subgroup.coe_mul, map_mul, map_inv]
      group
      rw [mul_comm (τ (m g) ^ (-1 : ℤ)) (k : G)]
    rw [harg, map_mul, Circle.coe_mul, mul_assoc]
  rw [hint]
  ring

/-- Paper: Equation (7.3.2.5), p. 331. Each coefficient is a contraction on all of L². -/
theorem regularIsotypicComponent_norm_le (ω : PontryaginDual K) (f : RegularL2 ν) :
    ‖regularIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ≤ ‖f‖ := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  obtain ⟨j, hj⟩ := exists_regularIsotypic_sectionEquiv m hm τ hτ
  let η := ν₁.prod positiveRealHaar
  have : (η.map j).IsHaarMeasure := j.isHaarMeasure_map η
  have hmap : η.map j = (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) • ν := by
    have hfun : (j : K × ℝ≥0ˣ → G) = fun z ↦ (z.1 : G)⁻¹ * τ z.2 := funext hj
    rw [hfun]
    exact regularIsotypic_map_inv_section m hm ν ν₁ τ hτ
  have hmem : MemLp (f : G → ℂ) 2 (η.map j) := by
    rw [Measure.isMulLeftInvariant_eq_smul (η.map j) ν]
    exact (Lp.memLp f).smul_measure_nnreal
  have hcomp := hmem.comp_of_map j.continuous.measurable.aemeasurable
  have hb := sum_sq_character_integral_prod_le ν₁ hcomp
    (fun χ ↦ rawIsotypicComponent m hm ν ν₁ τ hτ χ f) (fun χ ↦ by
      simpa only [rawIsotypicComponent, Function.comp_apply, hj] using
        (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ χ f).2.coeFn_toLp) {ω}
  simp only [Finset.sum_singleton] at hb
  have hn : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
    simpa only [Lp.toLp_coeFn] using norm_sq_toLp_two (Lp.memLp f)
  have heq : ∫ x, ‖f x‖ ^ 2 ∂η.map j = ∫ p, ‖f (j p)‖ ^ 2 ∂η :=
    integral_map j.continuous.measurable.aemeasurable (hmem.aestronglyMeasurable.norm.pow 2)
  have hc_pos : 0 < (regularIsotypicHaarFactor m hm ν : ℝ) := by
    exact_mod_cast (regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ).1
  have hν₁_pos : 0 < ν₁.real univ := measureReal_univ_pos
  have hscale_sq : ‖coeffScale‖ ^ 2 = (regularIsotypicHaarFactor m hm ν : ℝ) / (ν₁.real univ) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hc_pos.le]
  have hratio : (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹).toReal =
      ν₁.real univ / (regularIsotypicHaarFactor m hm ν : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, div_eq_mul_inv, measureReal_def]
  have hsq : ‖regularIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    change ‖coeffScale • rawIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ^ 2 ≤ ‖f‖ ^ 2
    rw [norm_smul, mul_pow, hscale_sq]
    have hraw : ‖rawIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ^ 2 ≤
        ν₁.real univ * (ν₁.real univ / (regularIsotypicHaarFactor m hm ν : ℝ)) * ‖f‖ ^ 2 := by
      calc
        ‖rawIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ^ 2
            ≤ ν₁.real univ * ∫ p, ‖f (j p)‖ ^ 2 ∂η := hb
        _ = ν₁.real univ * ∫ x, ‖f x‖ ^ 2 ∂η.map j := by rw [heq]
        _ = ν₁.real univ *
              ((ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹).toReal * ‖f‖ ^ 2) := by
            rw [hmap, integral_smul_measure, smul_eq_mul, hn]
        _ = ν₁.real univ * (ν₁.real univ / (regularIsotypicHaarFactor m hm ν : ℝ)) * ‖f‖ ^ 2 := by
            rw [hratio, mul_assoc]
    calc
      ((regularIsotypicHaarFactor m hm ν : ℝ) / (ν₁.real univ) ^ 2) *
          ‖rawIsotypicComponent m hm ν ν₁ τ hτ ω f‖ ^ 2
          ≤ ((regularIsotypicHaarFactor m hm ν : ℝ) / (ν₁.real univ) ^ 2) *
              (ν₁.real univ * (ν₁.real univ / (regularIsotypicHaarFactor m hm ν : ℝ)) * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = ‖f‖ ^ 2 := by
          field_simp [hc_pos.ne', hν₁_pos.ne']
  nlinarith [norm_nonneg (regularIsotypicComponent m hm ν ν₁ τ hτ ω f), norm_nonneg f]

/-- Paper: Equation (7.3.2.7), p. 332. The normalized coefficients form a
square-summable family in the radial L² spaces by fibrewise Bessel, or by
Parseval and Tonelli in the alternative proof of Lemma 7.3.2.2 on p. 333. -/
theorem regularIsotypicTransform_memℓp (f : RegularL2 ν) :
    Memℓp (fun ω : PontryaginDual K ↦ regularIsotypicComponent m hm ν ν₁ τ hτ ω f) 2 :=
  (rawIsotypicTransform_memℓp m hm ν ν₁ τ hτ f).const_smul coeffScale

/-- Paper: Equation (7.3.2.7), p. 332. In the Hilbert direct sum over the dual of the
kernel, each coordinate is the fibre integral against `ν₁` scaled by `√c / ν₁(K)`. -/
def regularIsotypicTransform (f : RegularL2 ν) :
    lp (fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 :=
  ⟨fun ω ↦ regularIsotypicComponent m hm ν ν₁ τ hτ ω f,
    regularIsotypicTransform_memℓp m hm ν ν₁ τ hτ f⟩

/-- Paper: Equation (7.3.2.7), p. 332. Almost everywhere the character
coordinate is the fibre integral multiplied by the Haar normalization factor. -/
theorem regularIsotypicTransform_ae_eq (ω : PontryaginDual K) (f : RegularL2 ν) :
    (regularIsotypicTransform m hm ν ν₁ τ hτ f ω : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar]
      fun t ↦ coeffScale * ∫ k : K, (ω k : ℂ) * f ((k : G) * τ t) ∂ν₁ :=
  regularIsotypicComponent_ae_eq_of_rep m hm ν ν₁ τ hτ ω f f EventuallyEq.rfl

/-- Paper: Equation (7.3.2.7), p. 332. The transform is continuous and complex
linear for the Hilbert direct sum topology. -/
theorem regularIsotypicTransform_continuousLinear :
    ∃ T : RegularL2 ν →L[ℂ] lp (fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2,
      ∀ f : RegularL2 ν, T f = regularIsotypicTransform m hm ν ν₁ τ hτ f := by
  let C := rawIsotypicComponent m hm ν ν₁ τ hτ
  have hC (ω : PontryaginDual K) (f : RegularL2 ν) : (C ω f : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar]
      fun t ↦ ∫ a : K, star (ω a : ℂ) * f ((a : G)⁻¹ * τ t) ∂ν₁ :=
    (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω f).2.coeFn_toLp
  let L : RegularL2 ν →ₗ[ℂ] lp (fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 :=
    { toFun := fun f ↦ ⟨fun ω ↦ C ω f, rawIsotypicTransform_memℓp m hm ν ν₁ τ hτ f⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext ω
        change C ω (f + g) = C ω f + C ω g
        apply Lp.ext
        have ha := regularIsotypic_section_ae m hm ν ν₁ τ hτ (Lp.coeFn_add f g)
        filter_upwards [hC ω (f + g), hC ω f, hC ω g, Lp.coeFn_add (C ω f) (C ω g),
          (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω f).1,
          (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ ω g).1, ha]
          with t hfg hf hg hs hi hj ht
        rw [hfg, hs, Pi.add_apply, hf, hg, ← integral_add hi hj]
        apply integral_congr_ae
        filter_upwards [ht] with a ha
        simp only [ha, Pi.add_apply, mul_add]
      map_smul' := by
        intro z f
        apply lp.ext
        funext ω
        change C ω (z • f) = z • C ω f
        apply Lp.ext
        have ha := regularIsotypic_section_ae m hm ν ν₁ τ hτ (Lp.coeFn_smul z f)
        filter_upwards [hC ω (z • f), hC ω f, Lp.coeFn_smul z (C ω f), ha]
          with t hzf hf hs ht
        rw [hzf, hs, Pi.smul_apply, smul_eq_mul, hf, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ht] with a ha
        simp only [ha, Pi.smul_apply, smul_eq_mul, mul_left_comm z] }
  obtain ⟨B, hB, hbound⟩ := exists_regularIsotypicComponent_bound m hm ν ν₁ τ hτ
  refine ⟨coeffScale • L.mkContinuous (Real.sqrt B) (fun f ↦ ?_), fun _ ↦ rfl⟩
  apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  intro s
  simpa [L, C, mul_pow, Real.sq_sqrt hB] using hbound f s

section
local notation "Hsum" => lp (fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2
local notation "prodTopology" => TopologicalSpace.induced
  (fun x : Hsum ↦ (x : PontryaginDual K → RegularL2 positiveRealHaar)) inferInstance

omit hν hν₁ hτ in
/-- Paper: Remark 7.3.2.1, p. 332. The Hilbert sum topology is at least as fine as
coordinatewise convergence, with equality precisely for finitely many summands. -/
theorem regularIsotypicSum_topology :
    (inferInstance : TopologicalSpace Hsum) ≤ prodTopology ∧
      ((inferInstance : TopologicalSpace Hsum) = prodTopology ↔ Finite (PontryaginDual K)) := by
  classical
  have hle : (inferInstance : TopologicalSpace Hsum) ≤ prodTopology :=
    continuous_iff_le_induced.mp (continuous_pi fun ω ↦
      (LipschitzWith.of_dist_le_mul fun x y ↦ show dist (x ω) (y ω) ≤ (1 : ℝ≥0) * dist x y by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact lp.norm_apply_le_norm (by simp) (x - y) ω).continuous)
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
    have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
    let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
    have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
    obtain ⟨s, hs_comp, hs_nhds⟩ := exists_compact_mem_nhds (1 : ℝ≥0ˣ)
    have hs_meas : MeasurableSet s := hs_comp.isClosed.measurableSet
    have hs_fin : positiveRealHaar s ≠ ∞ := hs_comp.measure_lt_top.ne
    have hs_pos : 0 < positiveRealHaar s :=
      (isOpen_interior.measure_pos positiveRealHaar
        ⟨1, mem_interior_iff_mem_nhds.mpr hs_nhds⟩).trans_le (measure_mono interior_subset)
    let u : RegularL2 positiveRealHaar := indicatorConstLp 2 hs_meas hs_fin (1 : ℂ)
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hnorm : ‖u‖ = positiveRealHaar.real s ^ ((1 : ℝ) / 2) := by
        simpa [u] using norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (μ := positiveRealHaar)
          (hs := hs_meas) (hμs := hs_fin) (c := (1 : ℂ))
      rw [hu0, norm_zero] at hnorm
      have hpos_real : 0 < positiveRealHaar.real s := ENNReal.toReal_pos hs_pos.ne' hs_fin
      exact (Real.rpow_pos_of_pos hpos_real _).ne hnorm
    let v₀ : RegularL2 positiveRealHaar := (‖u‖⁻¹ : ℝ) • u
    have hv₀ : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    let e : ℕ ↪ PontryaginDual K := Infinite.natEmbedding (PontryaginDual K)
    let x : ℕ → Hsum := fun n ↦
      lp.single (E := fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 (e n) v₀
    have hx_prod : Tendsto x atTop (@nhds Hsum prodTopology 0) := by
      rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
      intro ω
      refine tendsto_const_nhds.congr' ?_
      by_cases hω : ∃ n : ℕ, e n = ω
      · obtain ⟨N, hN⟩ := hω
        filter_upwards [eventually_gt_atTop N] with n hn
        have hne : ω ≠ e n := fun h ↦ hn.ne' (e.injective (h.symm.trans hN.symm))
        change (0 : RegularL2 positiveRealHaar) =
          lp.single (E := fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 (e n) v₀ ω
        rw [lp.single_apply_ne (E := fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 (e n) v₀ hne]
      · push Not at hω
        filter_upwards with n
        change (0 : RegularL2 positiveRealHaar) =
          lp.single (E := fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 (e n) v₀ ω
        rw [lp.single_apply_ne (E := fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 (e n) v₀ (Ne.symm (hω n))]
    have hx_norm : Tendsto (fun n ↦ ‖x n‖) atTop (nhds 0) := by
      have hx0 : Tendsto x atTop (@nhds Hsum inferInstance 0) := by
        rw [heq]
        exact hx_prod
      exact tendsto_zero_iff_norm_tendsto_zero.mp hx0
    have hx_one : ∀ n : ℕ, ‖x n‖ = 1 := fun n ↦ by
      change ‖lp.single (E := fun _ : PontryaginDual K ↦ RegularL2 positiveRealHaar) 2 (e n) v₀‖ = 1
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), hv₀]
    have h10 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hx_one n).symm) hx_norm
    norm_num at h10
  · intro hfin
    have : Fintype (PontryaginDual K) := Fintype.ofFinite (PontryaginDual K)
    refine TopologicalSpace.ext_nhds fun x₀ ↦ le_antisymm (nhds_mono hle) ?_
    rw [← tendsto_id']
    change Tendsto (id : Hsum → Hsum) (@nhds Hsum prodTopology x₀) (nhds x₀)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcoord (ω : PontryaginDual K) :
        Tendsto (fun x : Hsum ↦ x ω) (@nhds Hsum prodTopology x₀) (nhds (x₀ ω)) := by
      have hpi : Tendsto (fun x : Hsum ↦ (x : PontryaginDual K → RegularL2 positiveRealHaar))
          (@nhds Hsum prodTopology x₀)
          (nhds (x₀ : PontryaginDual K → RegularL2 positiveRealHaar)) := by
        rw [nhds_induced]
        exact tendsto_comap
      exact tendsto_pi_nhds.mp hpi ω
    have hsq : Tendsto (fun x : Hsum ↦ ‖x - x₀‖ ^ 2) (@nhds Hsum prodTopology x₀) (nhds 0) := by
      have hcont_sum : Continuous (fun f : PontryaginDual K → ℝ ↦ ∑ ω, f ω) := by fun_prop
      have hsum : Tendsto (fun x : Hsum ↦ ∑ ω : PontryaginDual K, ‖x ω - x₀ ω‖ ^ 2)
          (@nhds Hsum prodTopology x₀) (nhds 0) := by
        have h1 := (hcont_sum.tendsto 0).comp (tendsto_pi_nhds.mpr fun ω ↦ by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hcoord ω)).pow 2)
        simpa [Function.comp_def] using h1
      refine hsum.congr fun x ↦ ?_
      have h : HasSum (fun ω ↦ ‖(x - x₀) ω‖ ^ 2) (‖x - x₀‖ ^ 2) := by
        simpa using lp.hasSum_norm (by norm_num) (x - x₀)
      simpa only [lp.coeFn_sub, Pi.sub_apply] using (hasSum_fintype _).unique h
    have hsqrt : Tendsto (fun x : Hsum ↦ ‖x - x₀‖) (@nhds Hsum prodTopology x₀) (nhds 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    exact hsqrt

omit hν hν₁ hτ in
/-- Paper: Remark 7.3.2.1, p. 332. The compact kernel has countable discrete dual.
The arithmetic argument on p. 332 uses `lcaDualQuotient_equiv_subgroupDual` for restriction
and `lcaQuotientDual_equiv_annihilator` for pullback from the quotient. -/
theorem regularIsotypicDual_countable_discrete :
    Countable (PontryaginDual K) ∧ DiscreteTopology (PontryaginDual K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : LocallyCompactSpace K := hm.isCompact_ker.isClosed.locallyCompactSpace
  have : SecondCountableTopology K := Subtype.secondCountableTopology (K : Set G)
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  have : SecondCountableTopology (PontryaginDual K) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle).secondCountableTopology
  exact ⟨countable_of_Lindelof_of_discrete, inferInstance⟩
end

/-- Paper: Lemma 7.3.2.2, p. 332. The normalized transform preserves the squared norm
for every choice of Haar measures. -/
theorem regularIsotypicTransform_norm_sq (f : RegularL2 ν) :
    ‖regularIsotypicTransform m hm ν ν₁ τ hτ f‖ ^ 2 = ‖f‖ ^ 2 := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : SecondCountableTopology K := Subtype.secondCountableTopology (K : Set G)
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  obtain ⟨j, hj⟩ := exists_regularIsotypic_sectionEquiv m hm τ hτ
  let η := ν₁.prod positiveRealHaar
  have : (η.map j).IsHaarMeasure := j.isHaarMeasure_map η
  have hmem : MemLp (f : G → ℂ) 2 (η.map j) := by
    rw [Measure.isMulLeftInvariant_eq_smul (η.map j) ν]
    exact (Lp.memLp f).smul_measure_nnreal
  have hcomp := hmem.comp_of_map j.continuous.measurable.aemeasurable
  have hmap : η.map j = (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹) • ν := by
    have hfun : (j : K × ℝ≥0ˣ → G) = fun z ↦ (z.1 : G)⁻¹ * τ z.2 := funext hj
    rw [hfun]
    exact regularIsotypic_map_inv_section m hm ν ν₁ τ hτ
  let y := regularIsotypicTransform m hm ν ν₁ τ hτ f
  have hy : HasSum (fun χ ↦ ‖y χ‖ ^ 2) (‖y‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num) y
  have hn : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
    simpa only [Lp.toLp_coeFn] using norm_sq_toLp_two (Lp.memLp f)
  have hc_pos : 0 < (regularIsotypicHaarFactor m hm ν : ℝ) := by
    exact_mod_cast (regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ).1
  have hν₁_pos : 0 < ν₁.real univ := measureReal_univ_pos
  have hscale_sq : ‖coeffScale‖ ^ 2 = (regularIsotypicHaarFactor m hm ν : ℝ) / (ν₁.real univ) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hc_pos.le]
  have hratio : (ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹).toReal =
      ν₁.real univ / (regularIsotypicHaarFactor m hm ν : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, div_eq_mul_inv, measureReal_def]
  have hy_raw (χ : PontryaginDual K) :
      ‖y χ‖ ^ 2 = ‖coeffScale‖ ^ 2 * ‖rawIsotypicComponent m hm ν ν₁ τ hτ χ f‖ ^ 2 := by
    change ‖coeffScale • rawIsotypicComponent m hm ν ν₁ τ hτ χ f‖ ^ 2 = _
    rw [norm_smul, mul_pow]
  calc
    ‖y‖ ^ 2 = ∑' χ, ‖y χ‖ ^ 2 := hy.tsum_eq.symm
    _ = ‖coeffScale‖ ^ 2 * ∑' χ, ‖rawIsotypicComponent m hm ν ν₁ τ hτ χ f‖ ^ 2 := by
        simp_rw [hy_raw, tsum_mul_left]
    _ = ‖coeffScale‖ ^ 2 * (ν₁.real univ * ∫ p, ‖f (j p)‖ ^ 2 ∂η) := by
        congr 1
        refine tsum_sq_character_integral_prod ν₁ hcomp
          (fun χ ↦ rawIsotypicComponent m hm ν ν₁ τ hτ χ f) (fun χ ↦ ?_)
        simpa only [rawIsotypicComponent, Function.comp_apply, hj] using
          (rawIsotypicComponent_memLp m hm ν ν₁ τ hτ χ f).2.coeFn_toLp
    _ = ‖coeffScale‖ ^ 2 *
          (ν₁.real univ *
            ((ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹).toReal * ‖f‖ ^ 2)) := by
        have heq : ∫ x, ‖f x‖ ^ 2 ∂η.map j = ∫ p, ‖f (j p)‖ ^ 2 ∂η :=
          integral_map j.continuous.measurable.aemeasurable (hmem.aestronglyMeasurable.norm.pow 2)
        rw [← heq, hmap, integral_smul_measure, smul_eq_mul, hn]
    _ = ‖f‖ ^ 2 := by
        rw [hscale_sq, hratio]
        field_simp [hc_pos.ne', hν₁_pos.ne']

/-- Paper: Lemma 7.3.2.2, p. 332. The normalized transform is an isometry
for the Hilbert sum metric. -/
theorem regularIsotypicTransform_isometry :
    Isometry (regularIsotypicTransform m hm ν ν₁ τ hτ) := by
  obtain ⟨T, hT⟩ := regularIsotypicTransform_continuousLinear m hm ν ν₁ τ hτ
  have hfun : regularIsotypicTransform m hm ν ν₁ τ hτ = T := (funext hT).symm
  rw [hfun]
  refine AddMonoidHomClass.isometry_of_norm T fun f ↦ ?_
  have hsq : ‖T f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [hT]
    exact regularIsotypicTransform_norm_sq m hm ν ν₁ τ hτ f
  nlinarith [norm_nonneg (T f), norm_nonneg f]

/-- Paper: Lemma 7.3.2.2, p. 332. Every square-summable family occurs as
the family of normalized coefficients of an L² class. -/
theorem regularIsotypicTransform_surjective :
    Surjective (regularIsotypicTransform m hm ν ν₁ τ hτ) := by
  classical
  intro y
  obtain ⟨T, hT⟩ := regularIsotypicTransform_continuousLinear m hm ν ν₁ τ hτ
  obtain ⟨B, v, hn, ho, hcoord⟩ := exists_regularIsotypic_synthesisFamily m hm ν ν₁ τ hτ y
  have hy : Summable (fun ω ↦ ‖y ω‖ ^ 2) := by
    simpa using (lp.memℓp y).summable (by norm_num)
  have hs : Summable v := (summable_iff_summable_sq_norm_of_orthogonal ho).2
    (by simpa only [hn] using hy.mul_left B)
  let d : ℂ := coeffScale * (ν₁.real univ : ℂ)
  have hd : d ≠ 0 := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
    have hc := (regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ).1
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hc)) measureReal_univ_pos).ne')
    exact_mod_cast (measureReal_univ_pos (μ := ν₁)).ne'
  have hsingle (ω : PontryaginDual K) : T (v ω) = d • lp.single 2 ω (y ω) := by
    apply lp.ext
    funext χ
    rw [hT]
    change coeffScale • rawIsotypicComponent m hm ν ν₁ τ hτ χ (v ω) = _
    rw [hcoord, integral_character_pair, lp.coeFn_smul, Pi.smul_apply]
    by_cases h : χ = ω
    · subst χ
      rw [ite_eq_left rfl, lp.single_apply_self, smul_smul]
    · simp [h]
  have hsum : HasSum (fun ω ↦ d • lp.single 2 ω (y ω)) (T (∑' ω, v ω)) :=
    (hs.hasSum.map T T.continuous).congr_fun fun ω ↦ (hsingle ω).symm
  have he := hsum.unique ((lp.hasSum_single (by simp) y).const_smul d)
  refine ⟨d⁻¹ • ∑' ω, v ω, ?_⟩
  rw [← hT, map_smul, he, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Paper: Lemma 7.3.2.2, p. 332. The normalized coefficients determine the
original L² class. -/
theorem regularIsotypicTransform_injective :
    Injective (regularIsotypicTransform m hm ν ν₁ τ hτ) :=
  (regularIsotypicTransform_isometry m hm ν ν₁ τ hτ).injective

/-- Paper: Terminology 7.3.2.1, p. 333. The kernel of the coefficient is the
closed linear span of the differences between vectors and their character-twisted translates. -/
theorem regularIsotypicComponent_eq_zero_iff (ω : PontryaginDual K) (f : RegularL2 ν) :
    regularIsotypicComponent m hm ν ν₁ τ hτ ω f = 0 ↔
      f ∈ (Submodule.span ℂ {v | ∃ (u : RegularL2 ν) (k : K),
        v = u - star (ω k : ℂ) • regularTranslate ν (k : G) u}).topologicalClosure := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let logHomeo := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.toHomeomorph.symm
  have : LocallyCompactSpace ℝ≥0ˣ := logHomeo.isOpenEmbedding.locallyCompactSpace
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let P : RegularL2 ν →L[ℂ] RegularL2 ν := (ν₁.real univ)⁻¹ • regularIsotypicIntegral m hm ν ν₁ ω
  let S : Set (RegularL2 ν) :=
    {v | ∃ (u : RegularL2 ν) (k : K), v = u - star (ω k : ℂ) • regularTranslate ν (k : G) u}
  let W : Submodule ℂ (RegularL2 ν) := (Submodule.span ℂ S).topologicalClosure
  let q (z : K × ℝ≥0ˣ) : G := (z.1 : G) * τ z.2
  have hq_meas : Measurable q := Continuous.measurable (by fun_prop)
  have hmap := regularIsotypic_map_mul_section m hm ν ν₁ τ hτ
  have hν₁_ne0 : ν₁ univ ≠ 0 := (isOpen_univ.measure_pos ν₁ univ_nonempty).ne'
  have hν₁_pos : 0 < ν₁.real univ := measureReal_univ_pos
  have hc_pos : 0 < (regularIsotypicHaarFactor m hm ν : ℝ) := by
    exact_mod_cast (regularIsotypicHaarFactor_spec m hm ν ν₁ τ hτ).1
  have hsqrt_ne : (Real.sqrt (regularIsotypicHaarFactor m hm ν) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
  have ha_ne0 : ν₁ univ * (regularIsotypicHaarFactor m hm ν : ℝ≥0∞)⁻¹ ≠ 0 :=
    mul_ne_zero hν₁_ne0 (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  have hq_qmp : QuasiMeasurePreserving q (ν₁.prod positiveRealHaar) ν :=
    ⟨hq_meas.aemeasurable, by
      rw [hmap]
      exact Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by simp [h0]⟩
  have hCP : regularIsotypicComponent m hm ν ν₁ τ hτ ω f = 0 ↔ P f = 0 := by
    have hproj := regularIsotypicIntegral_projection_ae_eq m hm ν ν₁ τ hτ ω f
    constructor
    · intro hC
      have hC0 : (regularIsotypicComponent m hm ν ν₁ τ hτ ω f : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar] 0 :=
        hC ▸ Lp.coeFn_zero ℂ 2 positiveRealHaar
      have hC_prod := (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := positiveRealHaar)).ae_eq_comp hC0
      have hPq_zero : ∀ᵐ z ∂ν₁.prod positiveRealHaar, P f (q z) = 0 := by
        filter_upwards [hproj, hC_prod] with z hz₁ hz₂
        dsimp only [Function.comp_apply, Pi.zero_apply] at hz₂
        change P f (q z) = _ at hz₁
        rw [hz₁, hz₂, mul_zero]
      have hmeas : MeasurableSet {x : G | P f x = 0} :=
        measurableSet_eq_fun (Lp.stronglyMeasurable (P f)).measurable measurable_const
      have hmap_zero : ∀ᵐ x ∂((ν₁.prod positiveRealHaar).map q), P f x = 0 :=
        (ae_map_iff hq_meas.aemeasurable hmeas).2 hPq_zero
      have hν_ac : ν ≪ (ν₁.prod positiveRealHaar).map q :=
        Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
          rw [hmap, smul_apply, smul_eq_mul] at hs
          exact (mul_eq_zero.mp hs).resolve_left ha_ne0
      have hν_zero : (P f : G → ℂ) =ᵐ[ν] 0 := hν_ac.ae_le hmap_zero
      exact Lp.ext (hν_zero.trans (Lp.coeFn_zero ℂ 2 ν).symm)
    · intro hP
      have hP0 : (P f : G → ℂ) =ᵐ[ν] 0 := hP ▸ Lp.coeFn_zero ℂ 2 ν
      have hP_prod := hq_qmp.ae_eq_comp hP0
      have hC_prod : ∀ᵐ z : K × ℝ≥0ˣ ∂ν₁.prod positiveRealHaar,
          regularIsotypicComponent m hm ν ν₁ τ hτ ω f z.2 = 0 := by
        filter_upwards [hproj, hP_prod] with z hz₁ hz₂
        dsimp only [Function.comp_apply, Pi.zero_apply] at hz₂
        change P f (q z) = _ at hz₁
        rw [hz₂] at hz₁
        have hcoeff_ne : (Real.sqrt (regularIsotypicHaarFactor m hm ν) : ℂ)⁻¹ *
            star (ω z.1 : ℂ) ≠ 0 :=
          mul_ne_zero (inv_ne_zero hsqrt_ne) (star_ne_zero.mpr (Circle.coe_ne_zero _))
        exact (mul_eq_zero.mp hz₁.symm).resolve_left hcoeff_ne
      obtain ⟨k, hk⟩ := (Measure.ae_ae_of_ae_prod hC_prod).exists
      have hk0 : (regularIsotypicComponent m hm ν ν₁ τ hτ ω f : ℝ≥0ˣ → ℂ) =ᵐ[positiveRealHaar] 0 := hk
      exact Lp.ext (hk0.trans (Lp.coeFn_zero ℂ 2 positiveRealHaar).symm)
  rw [hCP]
  have hi (u : RegularL2 ν) :
      Integrable (fun k : K ↦ star (ω k : ℂ) • regularTranslate ν (k : G) u) ν₁ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (show Continuous (fun k : K ↦ star (ω k : ℂ)) by fun_prop).smul
      ((DomMulAct.continuous_mk.comp continuous_subtype_val.inv).smul continuous_const)
  constructor
  · intro hP
    have hW_closed : IsClosed (W : Set (RegularL2 ν)) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace W := hW_closed.completeSpace_coe
    change f ∈ W
    rw [← W.orthogonal_orthogonal]
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hPf : P f = (ν₁.real univ)⁻¹ •
        ∫ k : K, star (ω k : ℂ) • regularTranslate ν (k : G) f ∂ν₁ := by
      change (ν₁.real univ)⁻¹ • regularIsotypicIntegral m hm ν ν₁ ω f = _
      rw [regularIsotypicIntegral_eq_bochner m hm ν ν₁ ω f (hi f)]
    have hf_const : f = (ν₁.real univ)⁻¹ • ∫ _ : K, f ∂ν₁ := by
      rw [integral_const, smul_smul, inv_mul_cancel₀ hν₁_pos.ne', one_smul]
    have hf_diff : f = (ν₁.real univ)⁻¹ •
        ∫ k : K, (f - star (ω k : ℂ) • regularTranslate ν (k : G) f) ∂ν₁ := by
      calc
        f = f - P f := by rw [hP, sub_zero]
        _ = (ν₁.real univ)⁻¹ • (∫ _ : K, f ∂ν₁) -
              (ν₁.real univ)⁻¹ • ∫ k : K, star (ω k : ℂ) • regularTranslate ν (k : G) f ∂ν₁ := by
            rw [hPf]
            congr 1
        _ = (ν₁.real univ)⁻¹ •
              ((∫ _ : K, f ∂ν₁) - ∫ k : K, star (ω k : ℂ) • regularTranslate ν (k : G) f ∂ν₁) :=
            (smul_sub _ _ _).symm
        _ = (ν₁.real univ)⁻¹ •
              ∫ k : K, (f - star (ω k : ℂ) • regularTranslate ν (k : G) f) ∂ν₁ := by
            rw [integral_sub (integrable_const f) (hi f)]
    have hsub_int : Integrable (fun k : K ↦ f - star (ω k : ℂ) • regularTranslate ν (k : G) f) ν₁ :=
      (integrable_const f).sub (hi f)
    rw [hf_diff, ← algebraMap_smul ℂ (ν₁.real univ)⁻¹, inner_smul_right,
      ← integral_inner hsub_int y]
    have hzero : (fun k : K ↦ ⟪y, f - star (ω k : ℂ) • regularTranslate ν (k : G) f⟫_ℂ) =
        fun _ ↦ 0 := by
      funext k
      have hmem : f - star (ω k : ℂ) • regularTranslate ν (k : G) f ∈ W :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, k, rfl⟩)
      exact (W.mem_orthogonal' y).mp hy _ hmem
    rw [hzero, integral_zero, mul_zero]
  · intro hfW
    have hker : W ≤ P.ker := by
      refine (Submodule.span ℂ S).topologicalClosure_minimal (Submodule.span_le.mpr ?_) P.isClosed_ker
      rintro _ ⟨u, k, rfl⟩
      change P (u - star (ω k : ℂ) • regularTranslate ν (k : G) u) = 0
      suffices h : regularIsotypicIntegral m hm ν ν₁ ω
          (star (ω k : ℂ) • regularTranslate ν (k : G) u) =
          regularIsotypicIntegral m hm ν ν₁ ω u by
        change (ν₁.real univ)⁻¹ • regularIsotypicIntegral m hm ν ν₁ ω
          (u - star (ω k : ℂ) • regularTranslate ν (k : G) u) = 0
        rw [map_sub, h, sub_self, smul_zero]
      rw [regularIsotypicIntegral_eq_bochner m hm ν ν₁ ω _ (hi _),
        regularIsotypicIntegral_eq_bochner m hm ν ν₁ ω u (hi u)]
      rw [← integral_mul_right_eq_self (μ := ν₁)
        (fun h : K ↦ star (ω h : ℂ) • regularTranslate ν (h : G) u) k]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      rw [← regularL2Action_apply ν (h : G), ← regularL2Action_apply ν (k : G), map_smul]
      change star (ω h : ℂ) • star (ω k : ℂ) •
        (regularL2Action ν (h : G) * regularL2Action ν (k : G)) u = _
      rw [← map_mul, regularL2Action_apply, smul_smul, map_mul, Circle.coe_mul, star_mul']
      rfl
    exact hker hfW

end Transform

end RiemannMasullo
