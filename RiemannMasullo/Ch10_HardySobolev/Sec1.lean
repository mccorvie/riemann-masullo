module

public import RiemannMasullo.AppD_SchwartzBruhat.Sec1c
public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec3a
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import RiemannMasullo.AppD_SchwartzBruhat.Sec3b
import RiemannMasullo.ForMathlib.MeasureTheory.Function.ContinuousMapDense
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-!
# Sobolev spaces on locally compact abelian groups

Masullo, §10.1, pp. 547–555.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal ZeroAtInfty

namespace RiemannMasullo

local instance sobolevDualMeasurableSpace {A : Type*} [CommGroup A] [TopologicalSpace A] :
    MeasurableSpace (PontryaginDual A) := borel _

section Weighted

variable {A : Type*}

/-- Paper: Definition 10.1.1.1, p. 548. On the group where the weight is evaluated,
a Sobolev weight is nonnegative, continuous, and subadditive up to one positive constant.
Deviation: The argument group is explicit. For the paper's weight on G it is the dual of G. -/
def IsSobolevWeight [Mul A] [TopologicalSpace A] (w : A → ℝ≥0) : Prop :=
  Continuous w ∧ ∃ C : ℝ≥0, 0 < C ∧ ∀ x y, w (x * y) ≤ C * (w x + w y)

/-- Paper: Definition 10.1.1.1, p. 548. Every constant nonnegative weight is a Sobolev weight.
Deviation: Sanity check on the weight condition. -/
theorem isSobolevWeight_const [Mul A] [TopologicalSpace A] (c : ℝ≥0) :
    IsSobolevWeight (fun _ : A ↦ c) :=
  ⟨continuous_const, 1, one_pos, fun _ _ ↦ by rw [one_mul]; exact le_self_add⟩

/-- Paper: Definition 10.1.1.1, p. 548. The measure for degree s has density
`(1 + w²)^(s/2)` with respect to the measure on the group carrying the weight. -/
def sobolevMeasure [MeasurableSpace A] (ν : Measure A) (w : A → ℝ≥0) (s : ℝ) : Measure A :=
  ν.withDensity fun x ↦ ENNReal.ofReal ((1 + (w x : ℝ) ^ 2) ^ (s / 2))

/-- Paper: Definition 10.1.1.1, p. 548. At degree zero, the weighted measure is the original
measure.
Deviation: Sanity check on the normalization in (10.1.1.3). -/
theorem sobolevMeasure_zero [MeasurableSpace A] (ν : Measure A) (w : A → ℝ≥0) :
    sobolevMeasure ν w 0 = ν := by
  simp [sobolevMeasure]

/-- Paper: Definition 10.1.1.1, p. 548. The Sobolev space consists of square-integrable
classes for the weighted measure. For H^s_w(G), the Fourier isometry of Lemma 10.1.1.2
identifies the completion of the inverse transforms of C_c(Ĝ) with this space on Ĝ. -/
def WeightedSobolev [MeasurableSpace A] (ν : Measure A) (w : A → ℝ≥0) (s : ℝ) : Type _ :=
  Lp ℂ 2 (sobolevMeasure ν w s)

namespace WeightedSobolev

variable [MeasurableSpace A] (ν : Measure A) (w : A → ℝ≥0) (s : ℝ)

instance instCoeFun : CoeFun (WeightedSobolev ν w s) (fun _ ↦ A → ℂ) :=
  inferInstanceAs (CoeFun (Lp ℂ 2 (sobolevMeasure ν w s)) _)

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSobolev ν w s) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℂ 2 (sobolevMeasure ν w s)))

instance instInnerProductSpace (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 ℂ] :
    InnerProductSpace 𝕜 (WeightedSobolev ν w s) :=
  inferInstanceAs (InnerProductSpace 𝕜 (Lp ℂ 2 (sobolevMeasure ν w s)))

instance instIsScalarTower : IsScalarTower ℝ ℂ (WeightedSobolev ν w s) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (Lp ℂ 2 (sobolevMeasure ν w s)))

instance instCompleteSpace : CompleteSpace (WeightedSobolev ν w s) :=
  inferInstanceAs (CompleteSpace (Lp ℂ 2 (sobolevMeasure ν w s)))

instance instSecondCountableTopology [SecondCountableTopology (Lp ℂ 2 (sobolevMeasure ν w s))] :
    SecondCountableTopology (WeightedSobolev ν w s) :=
  inferInstanceAs (SecondCountableTopology (Lp ℂ 2 (sobolevMeasure ν w s)))

variable {ν : Measure A} {w : A → ℝ≥0} {s : ℝ}

/-- The representative of a Sobolev class is square-integrable for the weighted measure. -/
theorem memLp (f : WeightedSobolev ν w s) : MemLp (f : A → ℂ) 2 (sobolevMeasure ν w s) :=
  Lp.memLp f

/-- The distance between Sobolev classes is the weighted L² distance of their representatives. -/
theorem edist_def (f g : WeightedSobolev ν w s) :
    edist f g = eLpNorm ((f : A → ℂ) - (g : A → ℂ)) 2 (sobolevMeasure ν w s) :=
  Lp.edist_def f g

/-- Taking representatives commutes with addition almost everywhere. -/
theorem coeFn_add (f g : WeightedSobolev ν w s) :
    ⇑(f + g) =ᵐ[sobolevMeasure ν w s] (f : A → ℂ) + (g : A → ℂ) :=
  Lp.coeFn_add f g

/-- Taking representatives commutes with complex scalar multiplication almost everywhere. -/
theorem coeFn_smul (c : ℂ) (f : WeightedSobolev ν w s) :
    ⇑(c • f) =ᵐ[sobolevMeasure ν w s] c • (f : A → ℂ) :=
  Lp.coeFn_smul c f

end WeightedSobolev

/-- Weighted Sobolev classes are equal if their representatives agree almost everywhere
for the weighted measure. -/
theorem WeightedSobolev.ext_ae [MeasurableSpace A] {ν : Measure A} {w : A → ℝ≥0} {s : ℝ}
    {f g : WeightedSobolev ν w s} (h : (f : A → ℂ) =ᵐ[sobolevMeasure ν w s] (g : A → ℂ)) :
    f = g :=
  Lp.ext h

/-- Paper: Definition 10.1.1.1, p. 548. In the weighted L² model the norm is the square root
of the integral of the squared modulus of the Fourier-side representative times the density. -/
theorem weightedSobolev_norm [MeasurableSpace A] [TopologicalSpace A] [BorelSpace A]
    (ν : Measure A) {w : A → ℝ≥0} (hw : Continuous w) (s : ℝ)
    (f : WeightedSobolev ν w s) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * (1 + (w x : ℝ) ^ 2) ^ (s / 2)) ν ∧
    ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 * (1 + (w x : ℝ) ^ 2) ^ (s / 2) ∂ν) := by
  let μ : Measure A := sobolevMeasure ν w s
  let ρ : A → ℝ := fun x ↦ (1 + (w x : ℝ) ^ 2) ^ (s / 2)
  have hρ_cont : Continuous ρ := by
    refine Continuous.rpow_const (continuous_const.add
      ((NNReal.continuous_coe.comp hw).pow 2)) ?_
    intro x
    refine Or.inl (ne_of_gt ?_)
    exact lt_of_lt_of_le one_pos (le_add_of_nonneg_right (sq_nonneg _))
  have hρ_nonneg (x : A) : 0 ≤ ρ x := by
    dsimp only [ρ]
    exact Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
    (ENNReal.continuous_ofReal.comp hρ_cont).measurable
  have hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl
  have hflt : ∀ᵐ x ∂ν, ENNReal.ofReal (ρ x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun x ↦ ‖(f : A → ℂ) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2 * ρ x) ν := by
    rw [hμ] at hint_sq
    refine ((integrable_withDensity_iff hdens hflt).1 hint_sq).congr ?_
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hρ_nonneg x)]
  refine ⟨hint, ?_⟩
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := f)]
  refine congrArg Real.sqrt ?_
  have hinner : Integrable (fun x ↦ inner ℂ (f x) (f x)) μ := L2.integrable_inner f f
  rw [show inner ℂ f f = ∫ x, inner ℂ (f x) (f x) ∂μ from L2.inner_def f f,
    ← integral_re hinner]
  simp_rw [inner_self_eq_norm_sq]
  calc
    ∫ x, ‖(f : A → ℂ) x‖ ^ 2 ∂sobolevMeasure ν w s
        = ∫ x, ‖(f : A → ℂ) x‖ ^ 2 ∂ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl
    _ = ∫ x, (ENNReal.ofReal (ρ x)).toReal • ‖(f : A → ℂ) x‖ ^ 2 ∂ν :=
      integral_withDensity_eq_integral_toReal_smul hdens hflt _
    _ = ∫ x, ‖f x‖ ^ 2 * (1 + (w x : ℝ) ^ 2) ^ (s / 2) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp
      rw [ENNReal.toReal_ofReal (hρ_nonneg x), mul_comm]

end Weighted

section LCA

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  (ν : Measure (PontryaginDual G)) {w : PontryaginDual G → ℝ≥0} {s : ℝ}

/-- Paper: Definition 10.1.1.1, p. 548. Continuous compactly supported functions embed as a
dense complex-linear subspace of the Fourier-side Sobolev space, the image of the test core. -/
theorem weightedSobolev_compactSupport_dense (_hν : IsLCAPlancherelMeasure μ ν)
    (_hw : IsSobolevWeight w) :
    ∃ J : (PontryaginDual G →C_c ℂ) →ₗ[ℂ] WeightedSobolev ν w s,
      DenseRange J ∧ Function.Injective J ∧
        ∀ f, (J f : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : ν.IsHaarMeasure := _hν.1
  let : ν.Regular := _hν.2.1
  let ρ (χ : PontryaginDual G) : ℝ := (1 + (w χ : ℝ) ^ 2) ^ (s / 2)
  have hρpos (χ : PontryaginDual G) : 0 < ρ χ := Real.rpow_pos_of_pos (by positivity) _
  have hbase : Continuous (fun χ ↦ 1 + (w χ : ℝ) ^ 2) :=
    continuous_const.add ((NNReal.continuous_coe.comp _hw.1).pow 2)
  have hρ : Continuous ρ := hbase.rpow_const fun χ ↦ Or.inl (by positivity)
  let νw := sobolevMeasure ν w s
  let : IsLocallyFiniteMeasure νw := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  have hννw : ν ≪ νw :=
    withDensity_absolutelyContinuous' hρ.measurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun χ ↦ (ENNReal.ofReal_pos.mpr (hρpos χ)).ne')
  have mem (f : PontryaginDual G →C_c ℂ) : MemLp (f : PontryaginDual G → ℂ) 2 νw :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  let J : (PontryaginDual G →C_c ℂ) →ₗ[ℂ] WeightedSobolev ν w s :=
    { toFun := fun f ↦ (mem f).toLp f
      map_add' := fun f g ↦ MemLp.toLp_add (mem f) (mem g)
      map_smul' := fun c f ↦ MemLp.toLp_const_smul c (mem f) }
  have hJ (f : PontryaginDual G →C_c ℂ) :
      (J f : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ) :=
    hννw.ae_eq (mem f).coeFn_toLp
  have hJinj : Function.Injective J := by
    intro f g hfg
    apply DFunLike.coe_injective
    exact Measure.eq_of_ae_eq ((hJ f).symm.trans (hfg ▸ hJ g)) f.continuous g.continuous
  refine ⟨J, ?_, hJinj, hJ⟩
  -- Multiplying by the square root of the density transfers the weighted L² seminorm.
  let m (χ : PontryaginDual G) : ℂ := Real.sqrt (ρ χ)
  have hm : Continuous m := Complex.continuous_ofReal.comp hρ.sqrt
  have hmne (χ : PontryaginDual G) : m χ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρpos χ)).ne'
  have hnorm (u : PontryaginDual G → ℂ) (hu : AEStronglyMeasurable u νw) :
      eLpNorm u 2 νw = eLpNorm (fun χ ↦ m χ * u χ) 2 ν := by
    have huν := hu.mono_ac hννw
    change eLpNorm u 2 νw = eLpNorm (m * u) 2 ν
    rw [eLpNorm_eq_eLpNorm' (p := 2) (by simp) ENNReal.ofNat_ne_top hu,
      eLpNorm_eq_eLpNorm' (p := 2) (by simp) ENNReal.ofNat_ne_top (hm.aestronglyMeasurable.mul huν)]
    simp only [eLpNorm', ENNReal.toReal_ofNat, ENNReal.rpow_two]
    congr 1
    change (∫⁻ χ, ‖u χ‖ₑ ^ 2 ∂ν.withDensity (fun χ ↦ ENNReal.ofReal (ρ χ))) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ.measurable.aemeasurable.ennreal_ofReal
      (huν.eNorm.pow_const 2)]
    apply lintegral_congr
    intro χ
    have hmSq : ‖m χ‖ₑ ^ 2 = ENNReal.ofReal (ρ χ) := by
      rw [← ofReal_norm, show ‖m χ‖ = Real.sqrt (ρ χ) by simp [m],
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hρpos χ).le]
    simp only [Pi.mul_apply, eNorm_mul, mul_pow, hmSq]
  intro f
  refine EMetric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hf := WeightedSobolev.memLp f
  have hmf : MemLp (fun χ ↦ m χ * f χ) 2 ν := by
    change eLpNorm (fun χ ↦ m χ * f χ) 2 ν < ∞
    rw [← hnorm _ hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨g, hgDist, hgCont, hgSupp⟩ :=
    exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hmf hδ.ne'
  let a : PontryaginDual G →C_c ℂ :=
    ⟨⟨fun χ ↦ (m χ)⁻¹ * g χ, (hm.inv₀ hmne).mul hgCont⟩, hgSupp.mul_left⟩
  refine ⟨J a, ⟨a, rfl⟩, ?_⟩
  have hfa : ((f : PontryaginDual G → ℂ) - (J a : PontryaginDual G → ℂ)) =ᵐ[νw]
      (f : PontryaginDual G → ℂ) - (a : PontryaginDual G → ℂ) :=
    Filter.EventuallyEq.rfl.sub (mem a).coeFn_toLp
  change edist f (J a) < ε
  rw [WeightedSobolev.edist_def, eLpNorm_congr_ae hfa,
    hnorm _ (hf.aestronglyMeasurable.sub (mem a).aestronglyMeasurable)]
  have hdiff : (fun χ ↦ m χ * (f χ - a χ)) = (fun χ ↦ m χ * f χ) - g := by
    funext χ
    simp [a, mul_sub, hmne χ]
  change eLpNorm (fun χ ↦ m χ * (f χ - a χ)) 2 ν < ε
  rw [hdiff]
  exact hgDist.trans_lt hδε

/-- Paper: Lemma 10.1.1.2, p. 548. The weighted L² space is complete with its
Mathlib L² inner product. -/
theorem weightedSobolev_complete (_hν : IsLCAPlancherelMeasure μ ν) (_hw : IsSobolevWeight w) :
    CompleteSpace (WeightedSobolev ν w s) := by
  infer_instance

omit [μ.Regular] in
/-- Paper: Lemma 10.1.1.2, p. 548. For a second-countable group, the Sobolev Hilbert
space is separable. -/
theorem weightedSobolev_separable [SecondCountableTopology G]
    (_hν : IsLCAPlancherelMeasure μ ν) (_hw : IsSobolevWeight w) :
    SeparableSpace (WeightedSobolev ν w s) := by
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual G) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G Circle).secondCountableTopology
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : ν.IsHaarMeasure := _hν.1
  let : SigmaFinite (sobolevMeasure ν w s) := SigmaFinite.withDensity_ofReal _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Paper: Proposition 10.1.1.3(1), p. 549. In nonnegative degree the Sobolev space
includes continuously and contractively into Haar L² via inverse Plancherel. -/
theorem weightedSobolev_toL2 (hν : IsLCAPlancherelMeasure μ ν)
    (_hw : IsSobolevWeight w) (_hs : 0 ≤ s) :
    let U := Classical.choose (lcaFourier_unitary μ ν hν).exists
    ∃ J : WeightedSobolev ν w s →L[ℂ] Lp ℂ 2 μ,
      Function.Injective J ∧ ‖J‖ ≤ 1 ∧
        ∀ f, (U (J f) : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ) := by
  intro U
  let νw := sobolevMeasure ν w s
  have hle : ν ≤ νw := calc
    ν = ν.withDensity 1 := withDensity_one.symm
    _ ≤ νw := by
      apply withDensity_mono
      refine ae_of_all _ fun χ ↦ ?_
      simpa only [Pi.one_apply, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg (w χ : ℝ)))
          (div_nonneg _hs (by norm_num)))
  have hνw : νw ≪ ν := withDensity_absolutelyContinuous _ _
  have mem (f : WeightedSobolev ν w s) : MemLp (f : PontryaginDual G → ℂ) 2 ν :=
    (Lp.memLp f).mono_measure hle
  let I : WeightedSobolev ν w s →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f ↦ (mem f).toLp f
      map_add' f g :=
        (MemLp.toLp_congr (mem (f + g)) ((mem f).add (mem g))
          (ae_mono hle (Lp.coeFn_add f g))).trans (MemLp.toLp_add (mem f) (mem g))
      map_smul' c f :=
        (MemLp.toLp_congr (mem (c • f)) ((mem f).const_smul c)
          (ae_mono hle (Lp.coeFn_smul c f))).trans (MemLp.toLp_const_smul c (mem f)) }
  let K := U.symm.toLinearEquiv.toLinearMap.comp I
  have hK (f : WeightedSobolev ν w s) : ‖K f‖ ≤ 1 * ‖f‖ := by
    change ‖U.symm (I f)‖ ≤ _
    rw [U.symm.norm_map, one_mul]
    change ‖(mem f).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_toLp]
    change (eLpNorm (f : PontryaginDual G → ℂ) 2 ν).toReal ≤
      (eLpNorm (f : PontryaginDual G → ℂ) 2 νw).toReal
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hle)
  let J := K.mkContinuous 1 hK
  have hJ (f : WeightedSobolev ν w s) :
      (U (J f) : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ) := by
    change (U (U.symm (I f)) : PontryaginDual G → ℂ) =ᵐ[ν] _
    rw [U.apply_symm_apply]
    exact (mem f).coeFn_toLp
  refine ⟨J, ?_, K.mkContinuous_norm_le zero_le_one hK, hJ⟩
  intro f g hfg
  exact Lp.ext (hνw.ae_eq ((hJ f).symm.trans (hfg ▸ hJ g)))

/-- Paper: Proposition 10.1.1.3(2), p. 549. For s' > s ≥ 0, the inclusion from
degree s' to degree s is contractive and preserves the Fourier-side representative. -/
theorem weightedSobolev_ofHigherDegree (_hν : IsLCAPlancherelMeasure μ ν)
    (_hw : IsSobolevWeight w) (_hs : 0 ≤ s) {s' : ℝ} (_hss' : s < s') :
    ∃ J : WeightedSobolev ν w s' →L[ℂ] WeightedSobolev ν w s,
      Function.Injective J ∧ ‖J‖ ≤ 1 ∧
        ∀ f, (J f : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ) := by
  have hmono {a b : ℝ} (hab : a ≤ b) : sobolevMeasure ν w a ≤ sobolevMeasure ν w b := by
    apply withDensity_mono
    refine ae_of_all _ fun χ ↦ ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
      (div_le_div_of_nonneg_right hab (by norm_num))
  have hle := hmono _hss'.le
  have hνle : ν ≤ sobolevMeasure ν w s := calc
    ν = sobolevMeasure ν w 0 := (sobolevMeasure_zero ν w).symm
    _ ≤ sobolevMeasure ν w s := hmono _hs
  have h_ac : sobolevMeasure ν w s' ≪ ν := withDensity_absolutelyContinuous _ _
  have hle' : sobolevMeasure ν w s ≤ (1 : ℝ≥0∞) • sobolevMeasure ν w s' := by
    simpa only [one_smul] using hle
  have hone : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
  let I : WeightedSobolev ν w s' →L[ℝ] WeightedSobolev ν w s :=
    Lp.LpToLpOfMeasureLeSMul hone hle'
  have hI (f : WeightedSobolev ν w s') :
      (I f : PontryaginDual G → ℂ) =ᵐ[sobolevMeasure ν w s] (f : PontryaginDual G → ℂ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hone hle' f
  let J : WeightedSobolev ν w s' →L[ℂ] WeightedSobolev ν w s :=
    { toFun := I
      map_add' := I.map_add
      map_smul' := fun c f ↦ Lp.ext <|
        (hI (c • f)).trans <| Filter.EventuallyEq.trans (ae_mono hle (Lp.coeFn_smul c f)) <|
          ((hI f).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c (I f)).symm
      cont := I.continuous }
  have hJ (f : WeightedSobolev ν w s') :
      (J f : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ) :=
    ae_mono hνle (hI f)
  refine ⟨J, ?_, ?_, hJ⟩
  · intro f g hfg
    exact Lp.ext (h_ac.ae_eq ((hJ f).symm.trans (hfg ▸ hJ g)))
  · rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) J]
    change ‖Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hone hle'‖ ≤ 1
    simpa only [ENNReal.toReal_one, Real.one_rpow] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) hone hle'

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Paper: Proposition 10.1.1.3(3), p. 549. Cauchy–Schwarz with the density and its
reciprocal controls the unweighted integral of the norm of a Fourier-side Sobolev element. -/
private theorem weightedSobolev_integrable
    (hw : IsSobolevWeight w)
    (h : Integrable (fun χ ↦ (1 + (w χ : ℝ) ^ 2) ^ (-s / 2)) ν)
    (f : WeightedSobolev ν w s) :
    Integrable (f : PontryaginDual G → ℂ) ν ∧
      (∫ χ, ‖f χ‖ ∂ν) ≤ ‖f‖ * Real.sqrt (∫ χ, (1 + (w χ : ℝ) ^ 2) ^ (-s / 2) ∂ν) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let ρ (χ : PontryaginDual G) : ℝ := (1 + (w χ : ℝ) ^ 2) ^ (s / 2)
  have hρ (χ : PontryaginDual G) : 0 < ρ χ := Real.rpow_pos_of_pos (by positivity) _
  have hrecip (χ : PontryaginDual G) : (1 + (w χ : ℝ) ^ 2) ^ (-s / 2) = (ρ χ)⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  have hρc : Continuous ρ := by
    have hbase : Continuous (fun χ ↦ 1 + (w χ : ℝ) ^ 2) :=
      continuous_const.add ((NNReal.continuous_coe.comp hw.1).pow 2)
    exact hbase.rpow_const fun χ ↦ Or.inl (by positivity)
  have hAC : ν ≪ sobolevMeasure ν w s :=
    withDensity_absolutelyContinuous' hρc.measurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun χ ↦ (ENNReal.ofReal_pos.mpr (hρ χ)).ne')
  have hf := weightedSobolev_norm ν hw.1 s f
  let a (χ : PontryaginDual G) := ‖f χ‖ * Real.sqrt (ρ χ)
  let b (χ : PontryaginDual G) := Real.sqrt (ρ χ)⁻¹
  have ha (χ : PontryaginDual G) : 0 ≤ a χ := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hb (χ : PontryaginDual G) : 0 ≤ b χ := Real.sqrt_nonneg _
  have ha_sq (χ : PontryaginDual G) : a χ ^ 2 = ‖f χ‖ ^ 2 * ρ χ := by
    change (‖f χ‖ * Real.sqrt (ρ χ)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (hρ χ).le]
  have hb_sq (χ : PontryaginDual G) : b χ ^ 2 = (1 + (w χ : ℝ) ^ 2) ^ (-s / 2) := by
    change (Real.sqrt (ρ χ)⁻¹) ^ 2 = _
    rw [Real.sq_sqrt (inv_nonneg.mpr (hρ χ).le), hrecip]
  have haLp : MemLp a 2 ν := by
    have haM : AEStronglyMeasurable a ν :=
      ((Lp.aestronglyMeasurable f).mono_ac hAC).norm.mul hρc.sqrt.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm haM).2
    simpa only [Real.norm_of_nonneg (ha _), ha_sq] using hf.1
  have hbLp : MemLp b 2 ν := by
    have hbM : AEStronglyMeasurable b ν :=
      (hρc.inv₀ fun χ ↦ (hρ χ).ne').sqrt.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hbM).2
    simpa only [Real.norm_of_nonneg (hb _), hb_sq] using h
  have hab (χ : PontryaginDual G) : a χ * b χ = ‖f χ‖ := by
    dsimp only [a, b]
    rw [mul_assoc, ← Real.sqrt_mul (hρ χ).le,
      mul_inv_cancel₀ (hρ χ).ne', Real.sqrt_one, mul_one]
  have hint : Integrable (fun χ ↦ ‖f χ‖) ν := by
    have hm : MemLp (a * b) 1 ν := haLp.mul hbLp
    simpa only [Pi.mul_def, hab] using memLp_one_iff_integrable.mp hm
  refine ⟨⟨(Lp.aestronglyMeasurable f).mono_ac hAC,
    (hasFiniteIntegral_norm_iff _).mp hint.hasFiniteIntegral⟩, ?_⟩
  have hbound := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp a (ENNReal.ofReal 2) ν by simpa using haLp)
    (show MemLp b (ENNReal.ofReal 2) ν by simpa using hbLp)
  rw [hf.2]
  simpa only [Real.norm_of_nonneg (ha _), Real.norm_of_nonneg (hb _), hab, Real.rpow_two,
    ha_sq, hb_sq, ← Real.sqrt_eq_rpow] using hbound

omit [μ.IsHaarMeasure] in
/-- The inverse Fourier integral and the forward transform are adjoint on integrable
test functions. Compactly supported approximations provide a product-measurable kernel
even when the product topology and product σ-algebra have different Borel sets. -/
private theorem lcaInverseFourier_integral_pairing
    {u : PontryaginDual G → ℂ} {q : G → ℂ} (hu : Integrable u ν) (hq : Integrable q μ)
    [ν.Regular] :
    (∫ x, (∫ χ, u χ * (χ x : ℂ) ∂ν) * star (q x) ∂μ) =
      ∫ χ, u χ * star (lcaFourier μ q χ) ∂ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨S, -, hqZero, hSσ⟩ := hq.aefinStronglyMeasurable.exists_set_sigmaFinite
  obtain ⟨T, -, huZero, hTσ⟩ := hu.aefinStronglyMeasurable.exists_set_sigmaFinite
  let := hSσ
  let := hTσ
  have hqZero := ae_imp_of_ae_restrict hqZero
  have huZero := ae_imp_of_ae_restrict huZero
  obtain ⟨Q, hQc, hQ, htQ⟩ := exists_tendsto_ae_compactSupport hq
  obtain ⟨U, hUc, hU, htU⟩ := exists_tendsto_ae_compactSupport hu
  let K (x : G) (χ : PontryaginDual G) := (u χ * (χ x : ℂ)) * star (q x)
  let A (n : ℕ) (p : G × PontryaginDual G) := (U n p.2 * (p.2 p.1 : ℂ)) * star (Q n p.1)
  have hEval : Continuous (fun p : G × PontryaginDual G ↦ (p.2 p.1 : ℂ)) :=
    continuous_subtype_val.comp ((continuous_eval (F := C(G, Circle))).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_snd).prodMk continuous_fst))
  have hA (n : ℕ) : StronglyMeasurable (A n) := by
    apply HasCompactSupport.stronglyMeasurable_of_prod
      ((((hU n).comp continuous_snd).mul hEval).mul ((hQ n).comp continuous_fst).star)
    refine HasCompactSupport.intro ((hQc n).prod (hUc n)) ?_
    intro p hp
    by_cases hq : p.1 ∈ tsupport (Q n)
    · have hu : U n p.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hu ↦ hp ⟨hq, hu⟩)
      simp [hu]
    · simp [image_eq_zero_of_notMem_tsupport hq]
  let k (p : G × PontryaginDual G) := limUnder atTop (fun n ↦ A n p)
  have hk : StronglyMeasurable k := StronglyMeasurable.limUnder hA
  have hLimit : ∀ᵐ x ∂μ, ∀ᵐ χ ∂ν, k (x, χ) = K x χ := by
    filter_upwards [htQ] with x hx
    filter_upwards [htU] with χ hχ
    exact ((hχ.mul tendsto_const_nhds).mul hx.star).limUnder_eq
  have hLimit' : ∀ᵐ χ ∂ν, ∀ᵐ x ∂μ, k (x, χ) = K x χ := by
    filter_upwards [htU] with χ hχ
    filter_upwards [htQ] with x hx
    exact ((hχ.mul tendsto_const_nhds).mul hx.star).limUnder_eq
  have hChar (x : G) : AEStronglyMeasurable (fun χ : PontryaginDual G ↦ (χ x : ℂ)) ν :=
    (hEval.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hRow (x : G) : Integrable (K x) ν :=
    (hu.mul_bdd (c := 1) (hChar x) (.of_forall fun χ ↦ (Circle.norm_coe (χ x)).le)).mul_const _
  have hInt : Integrable k ((μ.restrict S).prod (ν.restrict T)) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).2
    have hLim : ∀ᵐ x ∂μ.restrict S, (fun χ ↦ k (x, χ)) =ᵐ[ν.restrict T] K x :=
      ae_restrict_of_ae (hLimit.mono fun _ hx ↦ ae_restrict_of_ae hx)
    refine ⟨hLim.mono fun x hx ↦ (hRow x).restrict.congr hx.symm, ?_⟩
    refine (hq.norm.mul_const (∫ χ in T, ‖u χ‖ ∂ν)).restrict.congr ?_
    filter_upwards [hLim] with x hx
    symm
    calc
      _ = ∫ χ in T, ‖K x χ‖ ∂ν := integral_congr_ae (hx.mono fun χ hχ ↦ congrArg norm hχ)
      _ = _ := by simp [K, integral_mul_const, mul_comm]
  have hrowEq : ∀ᵐ x ∂μ, (∫ χ in T, k (x, χ) ∂ν) = ∫ χ, K x χ ∂ν := by
    filter_upwards [hLimit] with x hx
    rw [integral_congr_ae (ae_restrict_of_ae hx)]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact huZero.mono fun χ hχ hmem ↦ by simp [K, hχ hmem]
  have hcolEq : ∀ᵐ χ ∂ν, (∫ x in S, k (x, χ) ∂μ) = ∫ x, K x χ ∂μ := by
    filter_upwards [hLimit'] with χ hχ
    rw [integral_congr_ae (ae_restrict_of_ae hχ)]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact hqZero.mono fun x hx hmem ↦ by simp [K, hx hmem]
  calc
    _ = ∫ x, ∫ χ, K x χ ∂ν ∂μ := by simp_rw [K, integral_mul_const]
    _ = ∫ x in S, ∫ χ, K x χ ∂ν ∂μ := by
      symm
      exact setIntegral_eq_integral_of_ae_compl_eq_zero
        (hqZero.mono fun x hx hmem ↦ by simp [K, hx hmem])
    _ = ∫ x in S, ∫ χ in T, k (x, χ) ∂ν ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (hrowEq.mono fun _ hx ↦ hx.symm))
    _ = ∫ χ in T, ∫ x in S, k (x, χ) ∂μ ∂ν := integral_integral_swap hInt
    _ = ∫ χ in T, ∫ x, K x χ ∂μ ∂ν := integral_congr_ae (ae_restrict_of_ae hcolEq)
    _ = ∫ χ, ∫ x, K x χ ∂μ ∂ν := setIntegral_eq_integral_of_ae_compl_eq_zero
      (huZero.mono fun χ hχ hmem ↦ by simp [K, hχ hmem])
    _ = _ := by
      congr with χ
      simp only [K, mul_assoc, integral_const_mul, lcaFourier, Complex.star_def,
        ← integral_conj, map_mul, starRingEnd_self_apply]
      congr 1
      apply integral_congr_ae
      exact .of_forall fun x ↦ mul_comm _ _

/-- Paper: Proposition 10.1.1.3(3), p. 549. For an L² element whose Plancherel transform is
integrable, the inverse Fourier integral represents that element and vanishes at infinity. -/
private theorem lcaInverseFourier_zeroAtInfty (hν : IsLCAPlancherelMeasure μ ν)
    (v : Lp ℂ 2 μ) (u : PontryaginDual G → ℂ) (hu : Integrable u ν)
    (hv : ((lcaFourier_unitary μ ν hν).exists.choose v : PontryaginDual G → ℂ) =ᵐ[ν] u) :
    ∃ F : C₀(G, ℂ), (F : G → ℂ) =ᵐ[μ] (v : G → ℂ) ∧
      ∀ x, F x = ∫ χ, u χ * (χ x : ℂ) ∂ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  obtain ⟨H, hH⟩ := lcaFourier_zeroAtInfty ν hu
  let e : CocompactMap G (PontryaginDual (PontryaginDual G)) :=
    ⟨⟨pontryaginDual_eval, pontryaginDual_eval.continuous⟩,
      isClosedEmbedding_pontryaginDual_eval.tendsto_cocompact⟩
  let F : C₀(G, ℂ) := (H.comp e).comp
    ⟨⟨Inv.inv, continuous_inv⟩, (Homeomorph.inv G).isClosedEmbedding.tendsto_cocompact⟩
  have hF (x : G) : F x = ∫ χ, u χ * (χ x : ℂ) ∂ν := by
    change H (pontryaginDual_eval x⁻¹) = _
    rw [hH]
    unfold lcaFourier
    apply integral_congr_ae
    exact .of_forall fun χ ↦ by
      change u χ * star (χ x⁻¹ : ℂ) = _
      rw [map_inv, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
  refine ⟨F, ?_, hF⟩
  -- The nonzero set of a function in C₀ lies in a countable union of compact sets.
  let K (n : ℕ) : Set G := {x | 1 / ((n : ℝ) + 1) ≤ ‖F x‖}
  have hK (n : ℕ) : IsCompact (K n) := by
    have hc : IsClosed (K n) := isClosed_le continuous_const F.continuous.norm
    obtain ⟨L, hL, hsub⟩ := mem_cocompact.mp
      ((Metric.tendsto_nhds.mp F.zero_at_infty') _ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact hL.of_isClosed_subset hc fun x hx ↦ by
      by_contra hxL
      change 1 / ((n : ℝ) + 1) ≤ ‖F x‖ at hx
      have hlt : dist (F x) 0 < 1 / ((n : ℝ) + 1) := hsub hxL
      exact not_lt_of_ge hx (dist_zero_right (F x) ▸ hlt)
  let S := ⋃ n, K n
  have hS : MeasurableSet S := MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  have hFS : ∀ x ∈ Sᶜ, F x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    exact hx (mem_iUnion.mpr ⟨n, hn.le⟩)
  have hσ : SigmaFinite (μ.restrict S) := by
    refine ⟨⟨⟨fun n ↦ K n ∪ Sᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply ((hK n).isClosed.measurableSet.union hS.compl),
        union_inter_distrib_right, compl_inter_self, union_empty]
      exact (measure_mono inter_subset_left).trans_lt (hK n).measure_lt_top
    · rw [← iUnion_union]
      exact union_compl_self S
  have hFin : AEFinStronglyMeasurable (F : G → ℂ) μ :=
    (F.continuous.stronglyMeasurable.finStronglyMeasurable_of_set_sigmaFinite
      hS hFS hσ).aefinStronglyMeasurable
  apply AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq _ _ _
    hFin ((Lp.memLp v).aefinStronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top)
  · intro A _ hA
    let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hA.ne
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F.toBCF‖
      (.of_forall F.toBCF.norm_coe_le_norm)
  · exact fun A _ hA ↦ integrableOn_Lp_of_measure_ne_top v (by norm_num) hA.ne
  · intro A hA hAμ
    let q : G → ℂ := A.indicator fun _ ↦ 1
    have hq : Integrable q μ := memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 hA.nullMeasurableSet 1 (.inr hAμ.ne))
    have hq₂ : MemLp q 2 μ := memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr hAμ.ne)
    let U := (lcaFourier_unitary μ ν hν).exists.choose
    have hU := (lcaFourier_unitary μ ν hν).exists.choose_spec q hq hq₂
    have hIndic (g : G → ℂ) : (∫ x, g x * star (q x) ∂μ) = ∫ x in A, g x ∂μ := by
      rw [← integral_indicator hA]
      congr with x
      by_cases hx : x ∈ A <;> simp [q, hx]
    calc
      _ = ∫ x, (∫ χ, u χ * (χ x : ℂ) ∂ν) * star (q x) ∂μ := by
        simp_rw [← hF]
        exact (hIndic F).symm
      _ = ∫ χ, u χ * star (lcaFourier μ q χ) ∂ν :=
        lcaInverseFourier_integral_pairing μ ν hu hq
      _ = inner ℂ (U (hq₂.toLp q)) (U v) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv, hU] with χ hχ hχ'
        rw [RCLike.inner_apply, starRingEnd_apply, hχ, hχ']
      _ = inner ℂ (hq₂.toLp q) v := U.inner_map_map _ _
      _ = _ := by
        rw [← hIndic v, L2.inner_def]
        exact integral_congr_ae (hq₂.coeFn_toLp.mono fun x hx ↦ by
          change inner ℂ ((hq₂.toLp q) x) (v x) = v x * star (q x)
          rw [RCLike.inner_apply, starRingEnd_apply, hx])

/-- Paper: Proposition 10.1.1.3(3), p. 549. When the reciprocal density is integrable,
the inverse Plancherel class of each Sobolev element has a unique representative
vanishing at infinity. The representative map is a bounded linear injection. -/
theorem weightedSobolev_toZeroAtInfty (hν : IsLCAPlancherelMeasure μ ν)
    (_hw : IsSobolevWeight w) (_hs : 0 ≤ s)
    (_h : Integrable (fun χ ↦ (1 + (w χ : ℝ) ^ 2) ^ (-s / 2)) ν) :
    let U := Classical.choose (lcaFourier_unitary μ ν hν).exists
    ∃ (J : WeightedSobolev ν w s →L[ℂ] Lp ℂ 2 μ)
      (E : WeightedSobolev ν w s →L[ℂ] C₀(G, ℂ)) (C : ℝ),
      (∀ f, (U (J f) : PontryaginDual G → ℂ) =ᵐ[ν] (f : PontryaginDual G → ℂ)) ∧
      Function.Injective E ∧ 0 < C ∧ ‖E‖ ≤ C ∧
      ∀ f g, g = E f ↔ (g : G → ℂ) =ᵐ[μ] (J f : G → ℂ) := by
  intro U
  obtain ⟨J, hJinj, -, hJ⟩ := weightedSobolev_toL2 μ ν hν _hw _hs
  have hL1 (f : WeightedSobolev ν w s) := weightedSobolev_integrable ν _hw _h f
  choose F hF hFormula using fun f ↦
    lcaInverseFourier_zeroAtInfty μ ν hν (J f) f (hL1 f).1 (hJ f)
  have unique (f : WeightedSobolev ν w s) (g : C₀(G, ℂ))
      (hg : (g : G → ℂ) =ᵐ[μ] (J f : G → ℂ)) : g = F f :=
    DFunLike.coe_injective (Measure.eq_of_ae_eq (hg.trans (hF f).symm)
      g.continuous (F f).continuous)
  let L : WeightedSobolev ν w s →ₗ[ℂ] C₀(G, ℂ) :=
    { toFun := F
      map_add' := fun f g ↦ (unique (f + g) (F f + F g) (by
        rw [J.map_add]
        exact ((hF f).add (hF g)).trans (Lp.coeFn_add (J f) (J g)).symm)).symm
      map_smul' := fun c f ↦ (unique (c • f) (c • F f) (by
        rw [J.map_smul]
        exact ((hF f).fun_comp (c • ·)).trans (Lp.coeFn_smul c (J f)).symm)).symm }
  let C := Real.sqrt (∫ χ, (1 + (w χ : ℝ) ^ 2) ^ (-s / 2) ∂ν) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have hBound (f : WeightedSobolev ν w s) : ‖L f‖ ≤ C * ‖f‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hC.le (norm_nonneg _))).mpr
    intro x
    change ‖F f x‖ ≤ C * ‖f‖
    rw [hFormula]
    calc
      _ ≤ ∫ χ, ‖f χ‖ ∂ν := by
        simpa only [norm_mul, Circle.norm_coe, mul_one] using
          norm_integral_le_integral_norm (μ := ν) (fun χ ↦ f χ * (χ x : ℂ))
      _ ≤ C * ‖f‖ := ((hL1 f).2).trans (by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  let E := L.mkContinuous C hBound
  refine ⟨J, E, C, hJ, ?_, hC, L.mkContinuous_norm_le hC.le hBound, ?_⟩
  · intro f g hfg
    change F f = F g at hfg
    apply hJinj
    exact Lp.ext ((hF f).symm.trans (hfg ▸ hF g))
  · intro f g
    change g = F f ↔ _
    exact ⟨fun h ↦ h ▸ hF f, unique f g⟩

/-- The unweighted product pairing identifies the strong dual of a weighted L² space with the
weighted L² space of opposite degree, for any continuous weight on a Borel space. -/
private theorem weightedSobolev_dual_of_continuous {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] (ν : Measure X) {w : X → ℝ≥0} (hw : Continuous w)
    (s : ℝ) :
    ∃! T : StrongDual ℂ (WeightedSobolev ν w s) ≃ₗᵢ[ℂ] WeightedSobolev ν w (-s),
      ∀ Λ f, Integrable (fun χ ↦ f χ * T Λ χ) ν ∧ Λ f = ∫ χ, f χ * T Λ χ ∂ν := by
  let ρ (t : ℝ) (χ : X) := (1 + (w χ : ℝ) ^ 2) ^ (t / 2)
  have hρpos (t : ℝ) (χ : X) : 0 < ρ t χ :=
    Real.rpow_pos_of_pos (by positivity) _
  have hρ (t : ℝ) : Continuous (ρ t) := by
    have hcont : Continuous (fun χ ↦ 1 + (w χ : ℝ) ^ 2) :=
      continuous_const.add ((NNReal.continuous_coe.comp hw).pow 2)
    exact hcont.rpow_const fun χ ↦ Or.inl (by positivity)
  have hrecip (t : ℝ) (χ : X) : ρ t χ * ρ (-t) χ = 1 := by
    dsimp only [ρ]
    rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
  have hdens (t : ℝ) : Measurable (fun χ ↦ ENNReal.ofReal (ρ t χ)) :=
    (hρ t).measurable.ennreal_ofReal
  have hfinite (t : ℝ) : ∀ᵐ χ ∂ν, ENNReal.ofReal (ρ t χ) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hbase (t : ℝ) : ν ≪ sobolevMeasure ν w t :=
    withDensity_absolutelyContinuous' (hdens t).aemeasurable
      (ae_of_all _ fun χ ↦ (ENNReal.ofReal_pos.mpr (hρpos t χ)).ne')
  have hweighted (t : ℝ) : sobolevMeasure ν w t ≪ ν := withDensity_absolutelyContinuous _ _
  -- Conjugation times the density interchanges the two weighted L² spaces.
  let u (t : ℝ) (f : WeightedSobolev ν w t) (χ : X) : ℂ :=
    (ρ t χ : ℂ) * star (f χ)
  have hsq (t : ℝ) (f : WeightedSobolev ν w t) (χ : X) :
      ‖u t f χ‖ ^ 2 * ρ (-t) χ = ‖f χ‖ ^ 2 * ρ t χ := by
    calc
      _ = ‖f χ‖ ^ 2 * (ρ t χ * (ρ t χ * ρ (-t) χ)) := by
        dsimp only [u]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρpos t χ), norm_star]
        ring
      _ = _ := by rw [hrecip, mul_one]
  have hmem (t : ℝ) (f : WeightedSobolev ν w t) :
      MemLp (u t f) 2 (sobolevMeasure ν w (-t)) := by
    have hmeas : AEStronglyMeasurable (u t f) (sobolevMeasure ν w (-t)) :=
      (Complex.continuous_ofReal.comp (hρ t)).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable f).mono_ac (hbase t)).mono_ac (hweighted (-t))).star
    apply (memLp_two_iff_integrable_sq_norm hmeas).2
    change Integrable (fun χ ↦ ‖u t f χ‖ ^ 2) (ν.withDensity fun χ ↦ ENNReal.ofReal (ρ (-t) χ))
    apply (integrable_withDensity_iff (hdens (-t)) (hfinite (-t))).2
    refine (weightedSobolev_norm ν hw t f).1.congr (ae_of_all _ fun χ ↦ ?_)
    change ‖f χ‖ ^ 2 * ρ t χ = ‖u t f χ‖ ^ 2 * (ENNReal.ofReal (ρ (-t) χ)).toReal
    rw [ENNReal.toReal_ofReal (hρpos (-t) χ).le, hsq]
  let S (t : ℝ) (f : WeightedSobolev ν w t) : WeightedSobolev ν w (-t) :=
    (hmem t f).toLp (u t f)
  have hS (t : ℝ) (f : WeightedSobolev ν w t) :
      (S t f : X → ℂ) =ᵐ[ν] u t f :=
    (hbase (-t)).ae_eq (hmem t f).coeFn_toLp
  have hSnorm (t : ℝ) (f : WeightedSobolev ν w t) : ‖S t f‖ = ‖f‖ := by
    rw [(weightedSobolev_norm ν hw (-t) (S t f)).2, (weightedSobolev_norm ν hw t f).2]
    congr 1
    apply integral_congr_ae
    filter_upwards [hS t f] with χ hχ
    change ‖S t f χ‖ ^ 2 * ρ (-t) χ = ‖f χ‖ ^ 2 * ρ t χ
    rw [hχ, hsq]
  let C : WeightedSobolev ν w s →ₗᵢ⋆[ℂ] WeightedSobolev ν w (-s) :=
    { toFun := S s
      map_add' := fun f g ↦ WeightedSobolev.ext_ae <| (hweighted (-s)).ae_eq <| by
        filter_upwards [hS s (f + g), hS s f, hS s g,
          (hbase s).ae_eq (WeightedSobolev.coeFn_add f g),
          (hbase (-s)).ae_eq (WeightedSobolev.coeFn_add (S s f) (S s g))] with χ hfg hf hg hχ hsum
        rw [hfg, hsum]
        change u s (f + g) χ = S s f χ + S s g χ
        rw [hf, hg]
        simp only [u, hχ, Pi.add_apply, star_add, mul_add]
      map_smul' := fun c f ↦ WeightedSobolev.ext_ae <| (hweighted (-s)).ae_eq <| by
        filter_upwards [hS s (c • f), hS s f, (hbase s).ae_eq (WeightedSobolev.coeFn_smul c f),
          (hbase (-s)).ae_eq (WeightedSobolev.coeFn_smul ((starRingEnd ℂ) c) (S s f))]
          with χ hcf hf hχ hsmul
        rw [hcf, hsmul]
        change u s (c • f) χ = (starRingEnd ℂ) c • S s f χ
        rw [hf]
        simp only [u, hχ, Pi.smul_apply, starRingEnd_apply, smul_eq_mul, star_mul', mul_left_comm]
      norm_map' := hSnorm s }
  have hSurj : Function.Surjective C := by
    intro g
    have hs' : - -s = s := neg_neg s
    let f : WeightedSobolev ν w s := hs' ▸ S (-s) g
    have hf : (f : X → ℂ) =ᵐ[ν] u (-s) g := by
      have hcast (t : ℝ) (ht : - -s = t) :
          ((ht ▸ S (-s) g : WeightedSobolev ν w t) : X → ℂ) = S (-s) g := by
        subst t
        rfl
      exact (hcast s hs').eventuallyEq.trans (hS (-s) g)
    refine ⟨f, Lp.ext ((hweighted (-s)).ae_eq ?_)⟩
    change (S s f : X → ℂ) =ᵐ[ν] g
    filter_upwards [hS s f, hf] with χ hSf hfχ
    have hstar : star (ρ (-s) χ : ℂ) = (ρ (-s) χ : ℂ) := Complex.conj_ofReal _
    rw [hSf]
    simp only [u, hfχ, star_mul', hstar, star_star]
    rw [← mul_assoc, ← Complex.ofReal_mul, hrecip, Complex.ofReal_one, one_mul]
  let R := InnerProductSpace.toDual ℂ (WeightedSobolev ν w s)
  let T : StrongDual ℂ (WeightedSobolev ν w s) ≃ₗᵢ[ℂ] WeightedSobolev ν w (-s) :=
    R.symm.trans (LinearIsometryEquiv.ofSurjective C hSurj)
  have hPair (Λ : StrongDual ℂ (WeightedSobolev ν w s)) (f : WeightedSobolev ν w s) :
      Integrable (fun χ ↦ f χ * T Λ χ) ν ∧
        Λ f = ∫ χ, f χ * T Λ χ ∂ν := by
    let g := R.symm Λ
    have hprod : (fun χ ↦ f χ * T Λ χ) =ᵐ[ν]
        fun χ ↦ (ENNReal.ofReal (ρ s χ)).toReal • inner ℂ (g χ) (f χ) := by
      filter_upwards [hS s g] with χ hχ
      change f χ * S s g χ = _
      rw [hχ, ENNReal.toReal_ofReal (hρpos s χ).le, RCLike.inner_apply, starRingEnd_apply]
      simp only [u, Complex.real_smul, mul_left_comm]
    refine ⟨?_, ?_⟩
    · exact ((integrable_withDensity_iff_integrable_smul' (hdens s) (hfinite s)).1
        (L2.integrable_inner g f)).congr hprod.symm
    · calc
        Λ f = inner ℂ g f := InnerProductSpace.toDual_symm_apply.symm
        _ = ∫ χ, inner ℂ (g χ) (f χ) ∂sobolevMeasure ν w s := L2.inner_def g f
        _ = ∫ χ, (ENNReal.ofReal (ρ s χ)).toReal • inner ℂ (g χ) (f χ) ∂ν :=
          integral_withDensity_eq_integral_toReal_smul (hdens s) (hfinite s) _
        _ = ∫ χ, f χ * T Λ χ ∂ν := integral_congr_ae hprod.symm
  refine ⟨T, hPair, fun T' hT' ↦ LinearIsometryEquiv.ext fun Λ ↦ ?_⟩
  apply T.symm.injective
  rw [T.symm_apply_apply]
  apply ContinuousLinearMap.ext
  intro f
  rw [(hPair (T.symm (T' Λ)) f).2, T.apply_symm_apply, (hT' Λ f).2]

/-- Paper: Lemma 10.1.1.5, p. 550. The unweighted integral of the pointwise product
pairs opposite degrees. It represents every continuous linear functional uniquely and
isometrically by an element in the opposite degree. -/
theorem weightedSobolev_dual (_hν : IsLCAPlancherelMeasure μ ν)
    (_hw : IsSobolevWeight w) (_hs : 0 ≤ s) :
    ∃! T : StrongDual ℂ (WeightedSobolev ν w s) ≃ₗᵢ[ℂ] WeightedSobolev ν w (-s),
      ∀ Λ f, Integrable (fun χ ↦ f χ * T Λ χ) ν ∧ Λ f = ∫ χ, f χ * T Λ χ ∂ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  exact weightedSobolev_dual_of_continuous ν _hw.1 s

end LCA

section Modulated

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  (m : G →ₜ* ℝ≥0ˣ)

/-- Paper: (10.1.2.1), p. 551. The logarithmic Sobolev weight is the absolute
value of the logarithm of the module. -/
def modulatedSobolevWeight (x : G) : ℝ≥0 :=
  ⟨|Real.log ((m x).val : ℝ)|, abs_nonneg _⟩

/-- Paper: (10.1.2.1), p. 551. At an element of module exp(t), the weight is |t|.
Deviation: Sanity check in logarithmic coordinates. -/
theorem modulatedSobolevWeight_of_exp {x : G} (t : ℝ)
    (hx : ((m x).val : ℝ) = Real.exp t) :
    (modulatedSobolevWeight m x : ℝ) = |t| := by
  change |Real.log ((m x).val : ℝ)| = |t|
  rw [hx, Real.log_exp]

/-- Paper: (10.1.2.1), p. 551. The logarithmic weight satisfies the Sobolev
weight condition with subadditivity constant one. -/
theorem modulatedSobolevWeight_subadditive :
    Continuous (modulatedSobolevWeight m) ∧
      ∀ x y, modulatedSobolevWeight m (x * y) ≤
        modulatedSobolevWeight m x + modulatedSobolevWeight m y := by
  have hne (x : G) : ((m x).val : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (m x).ne_zero
  constructor
  · have hm : Continuous (fun x ↦ ((m x).val : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)
    exact ((hm.log hne).abs).subtype_mk _
  · intro x y
    change |Real.log ((m (x * y)).val : ℝ)| ≤
      |Real.log ((m x).val : ℝ)| + |Real.log ((m y).val : ℝ)|
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul (hne x) (hne y)]
    exact abs_add_le _ _

variable [MeasurableSpace G] (μ : Measure G)

/-- Paper: Definition 10.1.2.1, p. 551. For every real degree s the modulated Sobolev
space consists of weighted L² classes on the original group, with weight the absolute
logarithm of the module. -/
def ModulatedSobolev (s : ℝ) : Type _ :=
  WeightedSobolev μ (modulatedSobolevWeight m) s

namespace ModulatedSobolev

variable (s : ℝ)

instance instCoeFun : CoeFun (ModulatedSobolev m μ s) (fun _ ↦ G → ℂ) :=
  inferInstanceAs (CoeFun (WeightedSobolev μ (modulatedSobolevWeight m) s) _)

instance instNormedAddCommGroup : NormedAddCommGroup (ModulatedSobolev m μ s) :=
  inferInstanceAs (NormedAddCommGroup (WeightedSobolev μ (modulatedSobolevWeight m) s))

instance instInnerProductSpace (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 ℂ] :
    InnerProductSpace 𝕜 (ModulatedSobolev m μ s) :=
  inferInstanceAs (InnerProductSpace 𝕜 (WeightedSobolev μ (modulatedSobolevWeight m) s))

instance instIsScalarTower : IsScalarTower ℝ ℂ (ModulatedSobolev m μ s) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (WeightedSobolev μ (modulatedSobolevWeight m) s))

instance instCompleteSpace : CompleteSpace (ModulatedSobolev m μ s) :=
  inferInstanceAs (CompleteSpace (WeightedSobolev μ (modulatedSobolevWeight m) s))

instance instSecondCountableTopology
    [SecondCountableTopology (WeightedSobolev μ (modulatedSobolevWeight m) s)] :
    SecondCountableTopology (ModulatedSobolev m μ s) :=
  inferInstanceAs (SecondCountableTopology (WeightedSobolev μ (modulatedSobolevWeight m) s))

variable {m : G →ₜ* ℝ≥0ˣ} {μ : Measure G} {s : ℝ}

/-- Taking representatives commutes with addition almost everywhere. -/
theorem coeFn_add (f g : ModulatedSobolev m μ s) :
    ⇑(f + g) =ᵐ[sobolevMeasure μ (modulatedSobolevWeight m) s] (f : G → ℂ) + (g : G → ℂ) :=
  WeightedSobolev.coeFn_add f g

/-- Taking representatives commutes with complex scalar multiplication almost everywhere. -/
theorem coeFn_smul (c : ℂ) (f : ModulatedSobolev m μ s) :
    ⇑(c • f) =ᵐ[sobolevMeasure μ (modulatedSobolevWeight m) s] c • (f : G → ℂ) :=
  WeightedSobolev.coeFn_smul c f

/-- Taking representatives commutes with subtraction almost everywhere. -/
theorem coeFn_sub (f g : ModulatedSobolev m μ s) :
    ⇑(f - g) =ᵐ[sobolevMeasure μ (modulatedSobolevWeight m) s] (f : G → ℂ) - (g : G → ℂ) :=
  Lp.coeFn_sub f g

end ModulatedSobolev

/-- Modulated Sobolev classes are equal if their representatives agree almost everywhere
for the logarithmically weighted measure. -/
theorem ModulatedSobolev.ext_ae {m : G →ₜ* ℝ≥0ˣ} {μ : Measure G} {s : ℝ}
    {f g : ModulatedSobolev m μ s}
    (h : (f : G → ℂ) =ᵐ[sobolevMeasure μ (modulatedSobolevWeight m) s] (g : G → ℂ)) :
    f = g :=
  WeightedSobolev.ext_ae h

/-- Paper: Definition 10.1.2.1, p. 551. The norm on the modulated Sobolev space is the weighted
integral norm on the original group for every real degree. -/
theorem modulatedSobolev_norm [BorelSpace G] (s : ℝ) (f : ModulatedSobolev m μ s) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (s / 2)) μ ∧
    ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 * (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (s / 2) ∂μ) :=
  weightedSobolev_norm μ (modulatedSobolevWeight_subadditive m).1 s f

-- The recall before Definition 10.1.2.1 on p. 551 assumes second countability.
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsHaarMeasure]

variable (ν : Measure (PontryaginDual G))

omit [SecondCountableTopology G] in
/-- The Fourier transform of an integrable square-integrable function on the dual,
evaluated at the canonical characters of the bidual, preserves its L² norm. -/
private theorem lcaFourier_eval_memLp [μ.Regular] (hν : IsLCAPlancherelMeasure μ ν)
    {u : PontryaginDual G → ℂ} (hu : Integrable u ν) (hu₂ : MemLp u 2 ν) :
    MemLp (fun x : G ↦ lcaFourier ν u (pontryaginDual_eval x)) 2 μ ∧
      eLpNorm (fun x : G ↦ lcaFourier ν u (pontryaginDual_eval x)) 2 μ = eLpNorm u 2 ν := by
  let U := (lcaFourier_unitary μ ν hν).exists.choose
  let v := U.symm (hu₂.toLp u)
  have hv : (U v : PontryaginDual G → ℂ) =ᵐ[ν] u := by
    rw [show U v = hu₂.toLp u from U.apply_symm_apply _]
    exact hu₂.coeFn_toLp
  obtain ⟨F, hF, hFormula⟩ := lcaInverseFourier_zeroAtInfty μ ν hν v u hu hv
  have hEval : (fun x : G ↦ lcaFourier ν u (pontryaginDual_eval x)) = F ∘ Inv.inv := by
    funext x
    rw [Function.comp_apply, hFormula, lcaFourier]
    congr with χ
    change u χ * star (χ x : ℂ) = u χ * (χ x⁻¹ : ℂ)
    rw [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]
  have hMem : MemLp (F : G → ℂ) 2 μ := MemLp.ae_eq hF.symm (Lp.memLp v)
  have hInv := Measure.measurePreserving_inv μ
  refine ⟨hEval ▸ hMem.comp_measurePreserving hInv, ?_⟩
  rw [hEval, eLpNorm_comp_measurePreserving hMem.aestronglyMeasurable hInv,
    eLpNorm_congr_ae hF, ← Lp.eNorm_def, U.symm.eNorm_map]
  exact Lp.eNorm_toLp hu₂

/-- Paper: Definition 10.1.2.1, p. 551. Evaluation into the bidual identifies the
group-side Sobolev space with H^s_w of the dual group. The pushed-forward Haar measure
on the bidual is the Plancherel measure of the dual group. -/
theorem modulatedSobolev_bidual (_hm : IsModulation m) (_hsurj : Function.Surjective m)
    (_hν : IsLCAPlancherelMeasure μ ν) (s : ℝ) :
    ∃ b : G ≃ₜ* PontryaginDual (PontryaginDual G),
      (∀ x χ, b x χ = χ x) ∧
      IsLCAPlancherelMeasure ν (μ.map b) ∧
      ∃ e : ModulatedSobolev m μ s ≃ₗᵢ[ℂ]
          WeightedSobolev (μ.map b) (modulatedSobolevWeight m ∘ b.symm) s,
        ∀ f, (e f : PontryaginDual (PontryaginDual G) → ℂ) =ᵐ[μ.map b] fun χ ↦ f (b.symm χ) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : BorelSpace (PontryaginDual (PontryaginDual G)) := ⟨rfl⟩
  obtain ⟨b, hb⟩ := pontryaginDual_bidual (G := G)
  let a := b.toHomeomorph.toMeasurableEquiv
  have ha : MeasurePreserving a μ (μ.map b) := ⟨a.measurable, rfl⟩
  have hEval : ∀ x : G, b x = pontryaginDual_eval x :=
    fun x ↦ PontryaginDual.ext (hb x)
  refine ⟨b, hb, ⟨b.isHaarMeasure_map μ, Measure.Regular.map b.toHomeomorph, ?_⟩, ?_⟩
  · intro u hu hu₂
    obtain ⟨hMem, hNorm⟩ := lcaFourier_eval_memLp μ ν _hν hu hu₂
    have hEq : lcaFourier ν u ∘ a = fun x ↦ lcaFourier ν u (pontryaginDual_eval x) :=
      funext fun x ↦ congrArg (lcaFourier ν u) (hEval x)
    have hMemComp : MemLp (lcaFourier ν u ∘ a) 2 μ := hEq.symm ▸ hMem
    have hMem' : MemLp (lcaFourier ν u) 2 (μ.map b) := by
      simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply] using
        hMemComp.comp_measurePreserving (ha.symm a)
    refine ⟨hMem', ?_⟩
    rw [← eLpNorm_comp_measurePreserving hMem'.aestronglyMeasurable ha, hEq]
    exact hNorm
  · let w := modulatedSobolevWeight m
    let ρ (x : G) : ℝ≥0∞ := ENNReal.ofReal ((1 + (w x : ℝ) ^ 2) ^ (s / 2))
    have hpos (x : G) : 0 < 1 + (w x : ℝ) ^ 2 := by positivity
    have hρ : Measurable ρ := (ENNReal.continuous_ofReal.comp
      (Continuous.rpow_const (continuous_const.add ((NNReal.continuous_coe.comp
        (modulatedSobolevWeight_subadditive m).1).pow 2)) fun x ↦ Or.inl (hpos x).ne')).measurable
    let μw := sobolevMeasure μ w s
    let νw := sobolevMeasure (μ.map b) (w ∘ b.symm) s
    have hw : MeasurePreserving a μw νw := by
      refine ⟨a.measurable, Measure.ext fun A hA ↦ ?_⟩
      change (Measure.map a (μ.withDensity ρ)) A =
        ((Measure.map a μ).withDensity (ρ ∘ a.symm)) A
      rw [a.measurableEmbedding.map_apply, withDensity_apply _ (a.measurable hA),
        withDensity_apply _ hA, ← lintegral_indicator (a.measurable hA), ← lintegral_indicator hA,
        a.measurableEmbedding.lintegral_map]
      exact lintegral_congr fun x ↦ by
        simp only [indicator, Function.comp_apply, a.symm_apply_apply]
        rfl
    let I : Lp ℂ 2 μw →ₗᵢ[ℂ] Lp ℂ 2 νw := Lp.compMeasurePreservingₗᵢ ℂ a.symm (hw.symm a)
    have hI : Function.Surjective I := by
      intro f
      refine ⟨Lp.compMeasurePreserving a hw f, ?_⟩
      change Lp.compMeasurePreserving a.symm (hw.symm a) (Lp.compMeasurePreserving a hw f) = f
      rw [← Lp.compMeasurePreserving_comp_apply f hw (hw.symm a)]
      simp
    let e := LinearIsometryEquiv.ofSurjective I hI
    refine ⟨e, fun f ↦ ?_⟩
    have hAC : μ.map b ≪ νw :=
      withDensity_absolutelyContinuous' (hρ.comp a.symm.measurable).aemeasurable
        (.of_forall fun χ ↦ (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos (hpos (a.symm χ)) _)).ne')
    exact hAC.ae_eq (Lp.coeFn_compMeasurePreserving f (hw.symm a))

/-- Pointwise comparison with the Sobolev density bounds each power multiplier
and recovers the weighted norm from the zeroth and highest powers. -/
private theorem sobolev_power_graph {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] (μ : Measure X) {w : X → ℝ≥0} (hw : Continuous w) (N : ℕ)
    (z : X → ℂ) (hz : Continuous z) (C : ℝ) (hC : 0 ≤ C)
    (hupper : ∀ (k : Fin (N + 1)) x, ‖z x‖ ^ (2 * (k : ℕ)) ≤
      C * (1 + (w x : ℝ) ^ 2) ^ N)
    (hlower : ∀ x, (1 + (w x : ℝ) ^ 2) ^ N ≤ C * (1 + ‖z x‖ ^ (2 * N))) :
    let E := WeightedSobolev μ w (2 * (N : ℝ))
    ∃ B : Fin (N + 1) → (E →L[ℂ] Lp ℂ 2 μ),
      (∀ k u, (B k u : X → ℂ) =ᵐ[μ] fun x ↦ z x ^ (k : ℕ) * u x) ∧
      IsEmbedding (fun u : E ↦ fun k ↦ B k u) := by
  dsimp only
  let E := WeightedSobolev μ w (2 * (N : ℝ))
  let ρ (x : X) : ℝ := (1 + (w x : ℝ) ^ 2) ^ N
  let μw := sobolevMeasure μ w (2 * (N : ℝ))
  have hρ : Continuous ρ := (continuous_const.add ((NNReal.continuous_coe.comp hw).pow 2)).pow N
  have hρpos (x : X) : 0 < ρ x := by
    dsimp [ρ]
    positivity
  have hμw : μw = μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    unfold μw sobolevMeasure
    congr 1
    funext x
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  have hAC : μ ≪ μw := by
    rw [hμw]
    exact withDensity_absolutelyContinuous' hρ.measurable.aemeasurable.ennreal_ofReal
      (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')
  have hW (u : E) :
      Integrable (fun x ↦ ‖u x‖ ^ 2 * ρ x) μ ∧
      ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 * ρ x ∂μ := by
    have h := weightedSobolev_norm μ hw (2 * (N : ℝ)) u
    simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, Real.sq_sqrt]
    exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hρpos x).le
  let b (k : Fin (N + 1)) (u : E) (x : X) := z x ^ (k : ℕ) * u x
  have hsquare (k : Fin (N + 1)) (u : E) (x : X) :
      ‖b k u x‖ ^ 2 = ‖u x‖ ^ 2 * ‖z x‖ ^ (2 * (k : ℕ)) := by
    simp only [b, norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm 2]
    exact mul_comm _ _
  have hbound (k : Fin (N + 1)) (u : E) (x : X) :
      ‖b k u x‖ ^ 2 ≤ C * (‖u x‖ ^ 2 * ρ x) := by
    rw [hsquare, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hupper k x) (sq_nonneg _)
  have hmem (k : Fin (N + 1)) (u : E) : MemLp (b k u) 2 μ := by
    have hm : AEStronglyMeasurable (b k u) μ :=
      (hz.pow (k : ℕ)).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).mono_ac hAC)
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    exact ((hW u).1.const_mul C).mono' (hm.norm.pow _) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound k u x)
  let T (k : Fin (N + 1)) : E →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun u ↦ (hmem k u).toLp (b k u)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [hAC.ae_eq (Lp.coeFn_add u v)] with x hx
        change z x ^ (k : ℕ) * (u + v) x = z x ^ (k : ℕ) * u x + z x ^ (k : ℕ) * v x
        rw [show (u + v) x = u x + v x from hx, mul_add]
      map_smul' c u := by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [hAC.ae_eq (Lp.coeFn_smul c u)] with x hx
        change z x ^ (k : ℕ) * (c • u) x = c * (z x ^ (k : ℕ) * u x)
        rw [show (c • u) x = c * u x from hx, mul_left_comm] }
  have hT (k : Fin (N + 1)) (u : E) :
      ‖T k u‖ ^ 2 = ∫ x, ‖b k u x‖ ^ 2 ∂μ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), Real.sq_sqrt (inner_self_nonneg (𝕜 := ℂ)),
      L2.inner_def, ← integral_re (L2.integrable_inner (T k u) (T k u))]
    simp_rw [inner_self_eq_norm_sq]
    apply integral_congr_ae
    exact (hmem k u).coeFn_toLp.mono fun x hx ↦ by
      change ‖(T k u) x‖ ^ 2 = _
      rw [show (T k u) x = b k u x from hx]
  let B (k : Fin (N + 1)) : E →L[ℂ] Lp ℂ 2 μ := (T k).mkContinuous (Real.sqrt C) (by
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hT, mul_pow, Real.sq_sqrt hC, (hW u).2, ← integral_const_mul]
    exact integral_mono ((memLp_two_iff_integrable_sq_norm (hmem k u).aestronglyMeasurable).mp
      (hmem k u)) ((hW u).1.const_mul C) (hbound k u))
  refine ⟨B, fun k u ↦ (hmem k u).coeFn_toLp, ?_⟩
  let L := ContinuousLinearMap.pi B
  have hL (u : E) : ‖u‖ ^ 2 ≤ (2 * C) * ‖L u‖ ^ 2 := by
    let i : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    let j : Fin (N + 1) := Fin.last N
    have hint (k : Fin (N + 1)) : Integrable (fun x ↦ ‖b k u x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hmem k u).aestronglyMeasurable).mp (hmem k u)
    have hpoint (x : X) : ‖u x‖ ^ 2 * ρ x ≤
        C * (‖b i u x‖ ^ 2 + ‖b j u x‖ ^ 2) := by
      rw [hsquare, hsquare]
      change _ ≤ C * (‖u x‖ ^ 2 * ‖z x‖ ^ (2 * 0) + ‖u x‖ ^ 2 * ‖z x‖ ^ (2 * N))
      rw [Nat.mul_zero, pow_zero, ← mul_add, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hlower x) (sq_nonneg _)
    have hle (k : Fin (N + 1)) : ‖T k u‖ ^ 2 ≤ ‖L u‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm (f := L u) k)
    calc
      ‖u‖ ^ 2 ≤ C * (‖T i u‖ ^ 2 + ‖T j u‖ ^ 2) := by
        rw [(hW u).2, hT, hT, ← integral_add (hint i) (hint j), ← integral_const_mul]
        exact integral_mono (hW u).1 (((hint i).add (hint j)).const_mul C) hpoint
      _ ≤ (2 * C) * ‖L u‖ ^ 2 := by
        rw [show (2 * C) * ‖L u‖ ^ 2 = C * (‖L u‖ ^ 2 + ‖L u‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (add_le_add (hle i) (hle j)) hC
  let K : ℝ≥0 := ⟨Real.sqrt (2 * C), Real.sqrt_nonneg _⟩
  have hAnti : AntilipschitzWith K L := AntilipschitzWith.of_le_mul_dist fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖u - v‖ ^ 2 ≤ (Real.sqrt (2 * C) * ‖L (u - v)‖) ^ 2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hL (u - v)
  exact hAnti.isEmbedding L.continuous

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- The logarithm of the positive modulation is continuous. -/
private theorem continuous_log_modulation :
    Continuous (fun x : G ↦ Real.log ((m x).val : ℝ)) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log
    fun x ↦ NNReal.coe_ne_zero.mpr (m x).ne_zero

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [μ.IsHaarMeasure] in
/-- The powers of any nonconstant affine function of the log modulation give
a topological embedding of the degree-`2N` Sobolev space into a finite product of L² spaces. -/
private theorem modulatedSobolev_affineLogPower_graph (N : ℕ) (a b : ℂ) (ha : a ≠ 0) :
    let E := ModulatedSobolev m μ (2 * (N : ℝ))
    ∃ B : Fin (N + 1) → (E →L[ℂ] Lp ℂ 2 μ),
      (∀ k u, (B k u : G → ℂ) =ᵐ[μ]
        fun x ↦ (a * (Real.log ((m x).val : ℝ) : ℂ) + b) ^ (k : ℕ) * u x) ∧
      IsEmbedding (fun u : E ↦ fun k ↦ B k u) := by
  let z (x : G) := a * (Real.log ((m x).val : ℝ) : ℂ) + b
  have hz : Continuous z :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_log_modulation m))).add
      continuous_const
  let Q (v : ℂ) : ℝ := 1 + ‖v‖ ^ 2
  let K (c d : ℂ) : ℝ := 1 + 2 * ‖c‖ ^ 2 + 2 * ‖d‖ ^ 2
  have hK (c d : ℂ) : 0 ≤ K c d := by dsimp [K]; positivity
  have hQ (c d v : ℂ) : Q (c * v + d) ≤ K c d * Q v := by
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (c * v) d)
    rw [norm_mul] at h
    dsimp [Q, K]
    nlinarith [sq_nonneg (‖c‖ * ‖v‖ - ‖d‖), sq_nonneg ‖c‖, sq_nonneg ‖d‖,
      sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖d‖) (sq_nonneg ‖v‖)]
  let C₁ := K a b ^ N
  let C₂ := (K a⁻¹ (-(a⁻¹ * b)) * 2) ^ N
  let C := max C₁ C₂
  refine sobolev_power_graph μ (modulatedSobolevWeight_subadditive m).1 N z hz C
    ((pow_nonneg (hK a b) _).trans (le_max_left _ _)) ?_ ?_
  · intro k x
    let v : ℂ := (Real.log ((m x).val : ℝ) : ℂ)
    have hv : ‖v‖ = (modulatedSobolevWeight m x : ℝ) := Complex.norm_real _
    rw [← hv]
    change ‖z x‖ ^ (2 * (k : ℕ)) ≤ C * Q v ^ N
    calc
      ‖z x‖ ^ (2 * (k : ℕ)) = (‖z x‖ ^ 2) ^ (k : ℕ) := pow_mul ..
      _ ≤ Q (z x) ^ (k : ℕ) := pow_le_pow_left₀ (sq_nonneg _) (by simp [Q]) _
      _ ≤ Q (z x) ^ N := pow_le_pow_right₀ (by simp [Q]) (Nat.le_of_lt_succ k.isLt)
      _ ≤ C₁ * Q v ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by dsimp [Q]; positivity) (hQ a b v) _
      _ ≤ C * Q v ^ N := mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp [Q]; positivity)
  · intro x
    let v : ℂ := (Real.log ((m x).val : ℝ) : ℂ)
    have hv : ‖v‖ = (modulatedSobolevWeight m x : ℝ) := Complex.norm_real _
    have hv' : a⁻¹ * z x + -(a⁻¹ * b) = v := by
      change a⁻¹ * (a * v + b) + -(a⁻¹ * b) = v
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, add_neg_cancel_right]
    have hreverse : Q v ≤ K a⁻¹ (-(a⁻¹ * b)) * Q (z x) := hv' ▸ hQ a⁻¹ (-(a⁻¹ * b)) (z x)
    rw [← hv]
    change Q v ^ N ≤ C * (1 + ‖z x‖ ^ (2 * N))
    let t := ‖z x‖ ^ 2
    have ht : 0 ≤ t := sq_nonneg _
    have hmax : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
      by_cases h : t ≤ 1
      · exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + t) (by linarith : 1 + t ≤ 2) N).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg ht _)))
      · have h' : 1 ≤ t := le_of_not_ge h
        calc
          (1 + t) ^ N ≤ (2 * t) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2 ^ N * t ^ N := mul_pow ..
          _ ≤ 2 ^ N * (1 + t ^ N) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (by positivity)
    rw [pow_mul]
    calc
      Q v ^ N ≤ (K a⁻¹ (-(a⁻¹ * b)) * Q (z x)) ^ N :=
        pow_le_pow_left₀ (by dsimp [Q]; positivity) hreverse _
      _ ≤ C₂ * (1 + t ^ N) := by
        rw [mul_pow, show C₂ = K a⁻¹ (-(a⁻¹ * b)) ^ N * (2 : ℝ) ^ N from mul_pow .., mul_assoc]
        exact mul_le_mul_of_nonneg_left hmax (pow_nonneg (hK _ _) _)
      _ ≤ C * (1 + t ^ N) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [MeasurableSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- Evaluation of differential operators on a character's eigenline is an algebra homomorphism. -/
private theorem bruhatDiff_exists_symbol_algHom (χ : PontryaginDual G) :
    ∃ S : bruhatDiffAlgebra G →ₐ[ℂ] ℂ, ∀ D, S D = bruhatDiffSymbol D χ := by
  let v : bruhatSmoothSubmodule (G := G) := ⟨_, pontryaginDual_mem_bruhatSmooth χ⟩
  let ev : bruhatSmoothSubmodule (G := G) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (1 : G)).comp (bruhatSmoothSubmodule (G := G)).subtype
  have hev : ev v = 1 := by change (χ 1 : ℂ) = 1; simp
  have heigen (D : bruhatDiffAlgebra G) : D.val v = bruhatDiffSymbol D χ • v := by
    obtain ⟨c, hc⟩ := bruhatDiff_exists_presentation D
    let applyV : bruhatDiffAlgebra G →ₗ[ℂ] bruhatSmoothSubmodule (G := G) :=
      (LinearMap.applyₗ v).comp (bruhatDiffAlgebra G).val.toLinearMap
    let e (w : List (LCATopologicalLie G)) :=
      (w.map fun a ↦ bruhatDiffSymbol (bruhatDiffGenerator a) χ).prod
    have hword (w : List (LCATopologicalLie G)) : applyV (bruhatDiffWord w) = e w • v := by
      apply Subtype.ext
      funext x
      exact bruhatDiffWord_character w χ x
    have hsum : D.val v = (c.sum fun w z ↦ z * e w) • v := by
      change applyV D = _
      rw [← hc]
      simp only [Finsupp.sum, map_sum, map_smul, hword, mul_smul, Finset.sum_smul]
    have hscalar := congrArg ev hsum
    change bruhatDiffSymbol D χ = ev ((c.sum fun w z ↦ z * e w) • v) at hscalar
    rw [map_smul, hev, smul_eq_mul, mul_one] at hscalar
    rwa [hscalar]
  let S : bruhatDiffAlgebra G →ₐ[ℂ] ℂ :=
    { toFun := fun D ↦ ev (D.val v)
      map_one' := hev
      map_mul' D E := by
        change ev (D.val (E.val v)) = ev (D.val v) * ev (E.val v)
        simp only [heigen E, map_smul, hev, smul_eq_mul, one_mul, mul_comm]
      map_zero' := ev.map_zero
      map_add' D E := ev.map_add (D.val v) (E.val v)
      commutes' c := by
        change ev (c • v) = c
        rw [map_smul, hev, smul_eq_mul, mul_one] }
  exact ⟨S, fun _ ↦ rfl⟩

omit [MeasurableSpace G] [BorelSpace G] in
/-- The logarithm of the modulation spans the frequencies of the dual's
real one-parameter subgroups. -/
private theorem modulatedSobolev_normalized_generator
    (hm : IsModulation m) (hs : Function.Surjective m)
    (b : G ≃ₜ* PontryaginDual (PontryaginDual G)) :
    ∃ δ : LCATopologicalLie (PontryaginDual G),
      (∀ (t : ℝ) (g : G), b g (δ (Multiplicative.ofAdd t)) =
        Circle.exp (2 * Real.pi * t * Real.log ((m g).val : ℝ))) ∧
      Algebra.adjoin ℂ {bruhatDiffGenerator δ} = ⊤ := by
  let expHomeo := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let e : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ :=
    { expHomeo with
      map_mul' := fun x y ↦ by
        apply Units.ext
        apply NNReal.eq
        change Real.exp (x.toAdd + y.toAdd) = Real.exp x.toAdd * Real.exp y.toAdd
        exact Real.exp_add _ _ }
  have hlog (x : ℝ≥0ˣ) : (e.symm x).toAdd = Real.log (x.val : ℝ) := by
    have h := congrArg (fun t : ℝ≥0ˣ ↦ (t.val : ℝ)) (e.apply_symm_apply x)
    change Real.exp (e.symm x).toAdd = (x.val : ℝ) at h
    rw [← h, Real.log_exp]
  let ℓ : G →ₜ* Multiplicative ℝ := (e.symm : ℝ≥0ˣ →ₜ* Multiplicative ℝ).comp m
  obtain ⟨τ, hτ⟩ := hm.exists_section
  let i : ℝ≥0ˣ →ₜ* m.toMonoidHom.range :=
    ⟨(MonoidHom.id _).codRestrict _ (fun t ↦ hs t), continuous_id.subtype_mk _⟩
  let s := (τ.comp i).comp (e : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  have hms (t : Multiplicative ℝ) : m (s t) = e t := hτ _
  have hfactor (f : G →ₜ* Multiplicative ℝ) :
      ∃ c : ℝ, ∀ x : G, (f x).toAdd = c * (ℓ x).toAdd := by
    let K := m.toMonoidHom.ker
    have habs : Continuous (fun x : G ↦ |(f x).toAdd|) :=
      (show Continuous (Multiplicative.toAdd ∘ f) from f.continuous).abs
    obtain ⟨y, hy, hmax⟩ := hm.isCompact_ker.exists_isMaxOn ⟨1, K.one_mem⟩ habs.continuousOn
    have hyy := hmax (K.mul_mem hy hy)
    change |(f (y * y)).toAdd| ≤ |(f y).toAdd| at hyy
    rw [map_mul] at hyy
    change |(f y).toAdd + (f y).toAdd| ≤ _ at hyy
    rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hyy
    have hyzero : |(f y).toAdd| = 0 := by linarith [abs_nonneg (f y).toAdd]
    have hk (x : G) (hx : x ∈ K) : f x = 1 := by
      have h := hmax hx
      change |(f x).toAdd| ≤ |(f y).toAdd| at h
      rw [hyzero, abs_nonpos_iff] at h
      exact h
    refine ⟨(f (s (Multiplicative.ofAdd 1))).toAdd, fun x ↦ ?_⟩
    have hsx : m (s (ℓ x)) = m x := (hms _).trans (e.apply_symm_apply _)
    have hker : x / s (ℓ x) ∈ K := by
      change m (x / s (ℓ x)) = 1
      rw [map_div, hsx, div_self']
    have heq := hk _ hker
    rw [map_div, div_eq_one] at heq
    rw [heq, mul_comm]
    exact lcaTopologicalLie_real (f.comp s) (ℓ x).toAdd
  let H := PontryaginDual G
  let A := bruhatDiffAlgebra H
  obtain ⟨σ, _, hσsmul, hχ⟩ := bruhatDiffDegreeOne_frequency (G := H)
  let d := σ.symm (ℓ.comp (b.symm : PontryaginDual H →ₜ* G))
  obtain ⟨a₀, ha₀⟩ := (mem_bruhatDiffDegreeOneReal_iff d.val).mp d.property
  let P : A := bruhatDiffGenerator a₀
  have hd (x : G) : σ d (b x) = ℓ x := by
    rw [show σ d = ℓ.comp (b.symm : PontryaginDual H →ₜ* G) from σ.apply_symm_apply _]
    change ℓ (b.symm (b x)) = ℓ x
    rw [b.symm_apply_apply]
  have hgen : Algebra.adjoin ℂ {P} = ⊤ := by
    let S := Algebra.adjoin ℂ {P}
    have hPmem : P ∈ S := Algebra.subset_adjoin (by simp)
    have hle : bruhatDiffAlgebra H ≤ S.map (bruhatDiffAlgebra H).val := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      let da : bruhatDiffDegreeOneReal (G := H) :=
        ⟨bruhatFirstOrder a, Submodule.subset_span ⟨a, rfl⟩⟩
      obtain ⟨c, hc⟩ := hfactor ((σ da).comp (b : G →ₜ* PontryaginDual H))
      have heq : da = c • d := by
        apply σ.injective
        apply ContinuousMonoidHom.ext
        intro χ
        obtain ⟨x, rfl⟩ := b.surjective χ
        apply Multiplicative.toAdd.injective
        rw [hσsmul, hd]
        exact hc x
      refine ⟨(c : ℂ) • P, S.smul_mem hPmem _, ?_⟩
      change (c : ℂ) • bruhatFirstOrder a₀ = bruhatFirstOrder a
      rw [← ha₀]
      exact (congrArg Subtype.val heq).symm
    apply top_unique
    intro T _
    obtain ⟨T', hT', heq⟩ := hle T.property
    exact (Subtype.ext heq : T' = T) ▸ hT'
  refine ⟨a₀, fun t x ↦ ?_, hgen⟩
  have h := (hχ a₀ d ha₀ (b x) t).symm
  rw [hd, show (ℓ x).toAdd = Real.log ((m x).val : ℝ) from hlog _,
    Real.fourierChar_apply'] at h
  convert h using 2
  ring

omit [MeasurableSpace G] [BorelSpace G] in
/-- A single algebra generator on the dual has a symbol affine in the logarithm
of the modulation, with nonzero slope. Its powers act by the corresponding symbol powers. -/
private theorem modulatedSobolev_generator_symbol
    (hm : IsModulation m) (hs : Function.Surjective m)
    (b : G ≃ₜ* PontryaginDual (PontryaginDual G))
    (D : bruhatDiffAlgebra (PontryaginDual G)) (hD : Algebra.adjoin ℂ {D} = ⊤) :
    ∃ a c : ℂ, a ≠ 0 ∧ ∀ k : ℕ, ∀ x : G,
      bruhatDiffSymbol (D ^ k) (b x) = (a * (Real.log ((m x).val : ℝ) : ℂ) + c) ^ k := by
  obtain ⟨δ, hδ, hgen⟩ := modulatedSobolev_normalized_generator m hm hs b
  let P := bruhatDiffGenerator δ
  have hP (x : G) : bruhatDiffSymbol P (b x) =
      2 * ↑Real.pi * Complex.I * (Real.log ((m x).val : ℝ) : ℂ) := by
    apply bruhatDiffSymbol_generator
    intro t
    rw [hδ, Real.fourierChar_apply']
    congr 1
    ring
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval ℂ P
    (show D ∈ Algebra.adjoin ℂ {P} by rw [hgen]; trivial)
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval ℂ D
    (show P ∈ Algebra.adjoin ℂ {D} by rw [hD]; trivial)
  let c : ℂ := 2 * ↑Real.pi * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  -- The polynomial presentations are inverse on every real frequency.
  have hpoly : q.comp p = Polynomial.X := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun t : ℝ ↦ c * (t : ℂ)) :=
      fun _ _ h ↦ Complex.ofReal_injective (mul_left_cancel₀ hc h)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := hs (Units.mk0 (Real.exp t).toNNReal
      (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos t))))
    have hlog : Real.log ((m x).val : ℝ) = t := by
      rw [hx, Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos t).le, Real.log_exp]
    obtain ⟨S, hS⟩ := bruhatDiff_exists_symbol_algHom (b x)
    have ht : S P = c * (t : ℂ) := by rw [hS, hP, hlog]
    change Polynomial.eval (c * (t : ℂ)) (q.comp p) = Polynomial.eval _ Polynomial.X
    rw [← ht, Polynomial.eval_comp, Polynomial.eval_X]
    have hp' := congrArg S hp
    have hq' := congrArg S hq
    rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id] at hp' hq'
    rw [hp', hq']
    exact ht
  have hdeg : p.natDegree = 1 := by
    have h := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at h
    exact Nat.eq_one_of_dvd_one ⟨q.natDegree, by simpa [Nat.mul_comm] using h.symm⟩
  have hpaff := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  refine ⟨p.coeff 1 * c, p.coeff 0, mul_ne_zero ?_ hc, fun k x ↦ ?_⟩
  · rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr fun hpz ↦ by simp [hpz] at hdeg
  obtain ⟨S, hS⟩ := bruhatDiff_exists_symbol_algHom (b x)
  rw [← hS, map_pow]
  congr 1
  rw [← hp, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id]
  conv_lhs => rw [hpaff]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_X, hS, hP]
  simp only [c, mul_assoc]

omit [SecondCountableTopology G] [BorelSpace G] in
/-- An integrable Schwartz–Bruhat function is square-integrable, since its stage
bounds include the unweighted supremum norm. -/
private theorem schwartzBruhat_memLp_two_of_integrable {μ : Measure G}
    (f : SchwartzBruhat G) (hf : Integrable (f : G → ℂ) μ) : MemLp (f : G → ℂ) 2 μ := by
  obtain ⟨p, e, s, hs⟩ := (mem_schwartzBruhatSubmodule_iff _).mp
    (show (f : G → ℂ) ∈ schwartzBruhatSubmodule G from
      (show schwartzBruhatSubmodule G from f).property)
  let i : ElementarySchwartzIndex e.realDim e.torusDim e.latticeRank := (0, 0, 0, 0)
  let M := elementarySchwartzBound (s : _ → ℂ) i
  have hM : M < ∞ := s.property.2 i
  have hMbound (z) : ‖s z‖ ≤ M.toReal := by
    have hz : (‖s z‖₊ : ℝ≥0∞) ≤ M := by
      change _ ≤ elementarySchwartzBound _ (0, 0, 0, 0)
      rw [elementarySchwartzBound_zero]
      exact le_iSup (fun y ↦ (‖s y‖₊ : ℝ≥0∞)) z
    exact ENNReal.toReal_mono hM.ne hz
  have hbound (x : G) : ‖f x‖ ≤ M.toReal := by
    rw [← congrFun hs x, schwartzBruhatStageRealization_apply]
    split_ifs
    · exact hMbound _
    · simp
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply (hf.norm.const_mul M.toReal).mono' (hf.aestronglyMeasurable.norm.pow 2)
  exact .of_forall fun x ↦ by
    change ‖‖f x‖ ^ 2‖ ≤ M.toReal * ‖f x‖
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

/-- On compactly supported smooth data, differentiation on the Fourier side amounts
to multiplication by the differential symbol evaluated at the inverse bidual character. -/
private theorem modulatedSobolev_fourier_test_symbol
    (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hs : Function.Surjective m)
    (hν : IsLCAPlancherelMeasure μ ν)
    (b : G ≃ₜ* PontryaginDual (PontryaginDual G)) (hb : ∀ x χ, b x χ = χ x)
    (hbν : IsLCAPlancherelMeasure ν (μ.map b))
    (f : G →C_c ℂ) (hf : IsBruhatSmooth (f : G → ℂ)) :
    ∃ F : bruhatSmoothSubmodule (G := PontryaginDual G), F.val = lcaFourier μ f ∧
      ∀ (Q : bruhatDiffAlgebra (PontryaginDual G)) (g : G → ℂ),
        Integrable g μ → (∀ x, g x = bruhatDiffSymbol Q (b x⁻¹) * f x) →
        lcaFourier μ g =ᵐ[ν] (Q.val F).val := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : BorelSpace (PontryaginDual (PontryaginDual G)) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  let : μ.Regular := inferInstance
  have hfC : (f : G → ℂ) ∈ bruhatCompactSupportSubmodule G :=
    ⟨(mem_bruhatSmoothSubmodule_iff _).mpr hf, f.hasCompactSupport⟩
  have hfS : (f : G → ℂ) ∈ schwartzBruhatSubmodule G := by
    rw [← modulatedExponentialDecaySubmodule_singleton_zero m]
    exact bruhatCompactSupport_le_modulatedExponentialDecay m {0} hm hs hfC
  let fS : SchwartzBruhat G := (⟨f, hfS⟩ : schwartzBruhatSubmodule G)
  obtain ⟨T, hT⟩ := schwartzBruhat_fourier_equiv μ
  obtain ⟨_, hT'⟩ := schwartzBruhat_fourier_equiv ν
  let F := T fS
  have hF : (F : PontryaginDual G → ℂ) = lcaFourier μ f := funext (hT fS).2
  let F₀ : bruhatSmoothSubmodule (G := PontryaginDual G) :=
    ⟨F, (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth F)⟩
  refine ⟨F₀, hF, fun Q g hg hg_eq ↦ ?_⟩
  let a := b.toHomeomorph.toMeasurableEquiv
  -- The Fourier transform on the dual uses the conjugate character.
  let j := (MeasurableEquiv.inv G).trans a
  have hj : MeasurePreserving j μ (μ.map b) :=
    (show MeasurePreserving a μ (μ.map b) from ⟨a.measurable, rfl⟩).comp
      (Measure.measurePreserving_inv μ)
  have hfj : Integrable (F : PontryaginDual G → ℂ) ν := (hT' F).1
  have hf₂ : MemLp (f : G → ℂ) 2 μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hUF :
      ((lcaFourier_unitary μ ν hν).exists.choose (hf₂.toLp f) : PontryaginDual G → ℂ)
        =ᵐ[ν] (F : PontryaginDual G → ℂ) := by
    rw [hF]
    exact (lcaFourier_unitary μ ν hν).exists.choose_spec _ (hT fS).1 hf₂
  obtain ⟨K, hK, hFormula⟩ :=
    lcaInverseFourier_zeroAtInfty μ ν hν (hf₂.toLp f) F hfj hUF
  have hBack : (fun x : G ↦ lcaFourier ν F (j x)) =ᵐ[μ] (f : G → ℂ) := by
    have hEq (x : G) : lcaFourier ν F (j x) = K x := by
      rw [hFormula, lcaFourier]
      apply integral_congr_ae
      exact .of_forall fun χ ↦ by
        change F χ * star (b x⁻¹ χ : ℂ) = _
        rw [hb, map_inv, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
    exact (show (fun x : G ↦ lcaFourier ν F (j x)) =ᵐ[μ] (K : G → ℂ)
      from Eventually.of_forall hEq).trans (hK.trans hf₂.coeFn_toLp)
  obtain ⟨_, R, hR, _, hRint, hQR⟩ := lcaFourier_bruhatDiff ν Q F
  have hREq : (R : PontryaginDual G → ℂ) = (Q.val F₀).val := hR
  have hR₂ := schwartzBruhat_memLp_two_of_integrable R hRint
  have hBackR : lcaFourier ν R =ᵐ[μ.map b] (g ∘ j.symm) := by
    rw [← hj.map_eq, Filter.EventuallyEq, j.measurableEmbedding.ae_map_iff]
    filter_upwards [hBack] with x hx
    rw [Function.comp_apply, j.symm_apply_apply, hg_eq, hQR, Pi.mul_apply]
    exact congrArg (bruhatDiffSymbol Q (b x⁻¹) * ·) hx
  have hUR : ((lcaFourier_unitary ν (μ.map b) hbν).exists.choose (hR₂.toLp R) :
      PontryaginDual (PontryaginDual G) → ℂ) =ᵐ[μ.map b] (g ∘ j.symm) :=
    ((lcaFourier_unitary ν (μ.map b) hbν).exists.choose_spec _ hRint hR₂).trans hBackR
  obtain ⟨L, hL, hLformula⟩ := lcaInverseFourier_zeroAtInfty ν (μ.map b) hbν (hR₂.toLp R)
    (g ∘ j.symm) ((hj.symm j).integrable_comp_of_integrable hg) hUR
  have hFourier : lcaFourier μ g = (L : PontryaginDual G → ℂ) := by
    funext χ
    rw [hLformula, ← hj.integral_comp', lcaFourier]
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      change g x * star (χ x : ℂ) = g (j.symm (j x)) * (b x⁻¹ χ : ℂ)
      rw [j.symm_apply_apply, hb, map_inv, Circle.coe_inv_eq_conj, Complex.star_def]
  rw [hFourier, ← hREq]
  exact hL.trans hR₂.coeFn_toLp

section ComponentTests

open scoped Pointwise

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H]

/-- A compactly supported Bruhat test function is continuous, by descent
to the elementary quotient of an open subgroup containing its support. -/
private theorem continuous_bruhatCompactTest
    (φ : bruhatSmoothSubmodule (G := H)) (hc : HasCompactSupport φ.val) :
    Continuous φ.val := by
  obtain ⟨k, hk, _, hd⟩ := ((mem_bruhatSmoothSubmodule_iff _).mp φ.property) 0
  have hkC : IsCompact (k : Set H) := (lcaDualAnnihilator_annihilator k hk.1) ▸
    isCompact_lcaDualAnnihilator (lcaAnnihilator k) hk.2.1
  obtain ⟨J, hJ⟩ := exists_openCompactlyGeneratedSubgroup_contains (hc.union hkC)
  let a : BruhatStructuralPair H := ⟨(J.val, OrderDual.toDual k), J.property.1, J.property.2, hk,
    fun _ hx ↦ hJ (Or.inr hx)⟩
  let e := Classical.choice a.elementary
  obtain ⟨f, hf, hdiff⟩ := hd a rfl
  let g := fun y ↦ f (e.equiv.symm (Multiplicative.ofAdd y))
  have hg : Continuous g := by
    let q (u : (EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim)) ×
        ((Fin e.latticeRank → ℤ) × e.finiteFactor)) :=
      elementaryCover u.1 u.2.1 u.2.2
    have hqW : IsOpenQuotientMap
        (fun u : EuclideanSpace ℝ (Fin e.torusDim) ↦ fun i ↦ (u i : AddCircle (1 : ℝ))) :=
      (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
        (PiLp.homeomorph 2 (fun _ : Fin e.torusDim ↦ ℝ)).isOpenQuotientMap
    have hq : IsOpenQuotientMap q :=
      (Homeomorph.prodAssoc _ _ _).isOpenQuotientMap.comp
        ((IsOpenQuotientMap.id.prodMap hqW).prodMap IsOpenQuotientMap.id)
    exact hq.continuous_comp_iff.mp
      (continuous_prod_of_discrete_right.mpr fun d ↦ (hdiff e d.1 d.2).continuous)
  have hfcont : Continuous f := by
    refine (hg.comp (continuous_toAdd.comp e.equiv.continuous)).congr fun x ↦ ?_
    change f (e.equiv.symm (e.equiv x)) = f x
    rw [e.equiv.symm_apply_apply]
  have hsub : Continuous (fun x : J.val ↦ φ.val x) :=
    (hfcont.comp QuotientGroup.continuous_mk).congr hf
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ J.val
  · exact (J.property.1.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).mp
      hsub.continuousAt
  · have hzero : φ.val =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.Eventually.mono ((J.val.isClosed_of_isOpen J.property.1).isOpen_compl.mem_nhds hx)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hJ (Or.inl ht))
    exact continuousAt_const.congr hzero.symm

/-- Invariant first derivatives have support contained in the support of the test. -/
private theorem bruhatFirstOrder_tsupport_subset
    (a : LCATopologicalLie H) (φ : bruhatSmoothSubmodule (G := H)) :
    tsupport (bruhatFirstOrder a φ).val ⊆ tsupport φ.val := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  change bruhatDirectionalDeriv a φ.val x = 0
  unfold bruhatDirectionalDeriv
  apply HasDerivAt.deriv
  apply (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ ↦ x * a (Multiplicative.ofAdd t)) :=
    continuous_const.mul (a.continuous.comp continuous_ofAdd)
  have hn := (isClosed_tsupport φ.val).isOpen_compl.mem_nhds h
  have hmap := hc.continuousAt (x := (0 : ℝ))
  change Tendsto _ _ _ at hmap
  simp only [ofAdd_zero, map_one, mul_one] at hmap
  exact Filter.Eventually.mono (hmap hn) fun _ ht ↦ image_eq_zero_of_notMem_tsupport ht

variable [MeasurableSpace H] [BorelSpace H] (η : Measure H) [η.IsHaarMeasure]

/-- A Haar integral over a set invariant under a one-parameter subgroup
takes the first derivative of a compact test to its character multiplier. -/
private theorem bruhatFirstOrder_setIntegral_symbol
    (a : LCATopologicalLie H) (φ : bruhatSmoothSubmodule (G := H))
    (hc : HasCompactSupport φ.val) (S : Set H) (hS : MeasurableSet S)
    (hS_mul : ∀ x (t : ℝ), x * a (Multiplicative.ofAdd t) ∈ S ↔ x ∈ S)
    (χ : PontryaginDual H) :
    (∫ x in S, (bruhatFirstOrder a φ).val x * star (χ x : ℂ) ∂η) =
      bruhatDiffSymbol (bruhatDiffGenerator a) χ *
        ∫ x in S, φ.val x * star (χ x : ℂ) ∂η := by
  let b (t : ℝ) := a (Multiplicative.ofAdd t)
  let v := (bruhatFirstOrder a φ).val
  let ψ (x : H) : ℂ := star (χ x : ℂ)
  have hb : Continuous b := a.continuous.comp continuous_ofAdd
  have hb₀ : b 0 = 1 := by simp [b]
  have hψ : Continuous ψ := (continuous_subtype_val.comp χ.continuous).star
  have hφ := continuous_bruhatCompactTest φ hc
  have hφ₁ := ((mem_bruhatSmoothSubmodule_iff _).mp φ.property) 1
  have hv : Continuous v := bruhatDirectionalDeriv_continuous a hφ₁
  have hvsub : tsupport v ⊆ tsupport φ.val := bruhatFirstOrder_tsupport_subset a φ
  let K := (tsupport φ.val) * ((b '' Icc (-1 : ℝ) 1)⁻¹)
  have hK : IsCompact K := hc.mul ((isCompact_Icc.image hb).inv)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  let F (t : ℝ) (x : H) := φ.val (x * b t) * ψ x
  let F' (t : ℝ) (x : H) := v (x * b t) * ψ x
  have hF (t) : Continuous (F t) := (hφ.comp (continuous_mul_const (b t))).mul hψ
  have hF' (t) : Continuous (F' t) := (hv.comp (continuous_mul_const (b t))).mul hψ
  have htime (x : H) (t : ℝ) : HasDerivAt (F · x) (F' t x) t := by
    have h := (hasDerivAt_bruhatDirectionalDeriv a hφ₁ (x * b t)).mul_const (ψ x)
    have ht : HasDerivAt _ (F' t x) (t - t) := sub_self t ▸ h
    convert ht.comp_sub_const t t using 1
    funext s
    have he : b t * b (s - t) = b s := by
      change a (Multiplicative.ofAdd t) * a (Multiplicative.ofAdd (s - t)) = _
      rw [← map_mul, ← ofAdd_add, add_sub_cancel]
    change φ.val (x * b s) * ψ x = φ.val (x * b t * b (s - t)) * ψ x
    rw [mul_assoc, he]
  have hbound (x : H) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ‖F' t x‖ ≤ K.indicator (fun _ ↦ max M 0) x := by
    have hn : ‖F' t x‖ = ‖v (x * b t)‖ := by simp [F', ψ]
    rw [hn]
    by_cases hx : x * b t ∈ tsupport φ.val
    · have hKx : x ∈ K := ⟨x * b t, hx, (b t)⁻¹, Set.inv_mem_inv.mpr ⟨t, ht, rfl⟩, by simp⟩
      rw [indicator_of_mem hKx]
      exact (hM _ hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvsub h)), norm_zero]
      exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) _
  have hint : Integrable (F 0) (η.restrict S) := by
    have h : Integrable (fun x ↦ φ.val x * ψ x) η :=
      (hφ.mul hψ).integrable_of_hasCompactSupport hc.mul_right
    simpa only [F, hb₀, mul_one] using h.restrict (s := S)
  have hdom : Integrable (K.indicator (fun _ ↦ max M 0)) (η.restrict S) :=
    ((integrableOn_const (C := max M 0) hK.measure_lt_top.ne (hC := eNorm_ne_top)).integrable_indicator
      hK.isClosed.measurableSet).restrict
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (μ := η.restrict S)
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (.of_forall fun t ↦ (hF t).aestronglyMeasurable) hint (hF' 0).aestronglyMeasurable
    (.of_forall hbound) hdom (.of_forall fun x t _ ↦ htime x t)).2
  have hshift (t : ℝ) : (∫ x in S, F t x ∂η) =
      (χ (b t) : ℂ) * ∫ x in S, φ.val x * ψ x ∂η := by
    let e := MeasurableEquiv.mulRight (b t)
    have hmap : MeasurePreserving e (η.restrict S) (η.restrict S) := by
      have hp : Measure.map e η = η := (measurePreserving_mul_right η (b t)).map_eq
      have he : e ⁻¹' S = S := Set.ext fun x ↦ hS_mul x t
      refine ⟨e.measurable, ?_⟩
      rw [← he, ← Measure.restrict_map e.measurable hS, hp, he]
    conv_rhs => rw [← integral_const_mul, ← hmap.integral_comp' (f := e)]
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      have he : e x = x * b t := rfl
      simp only [F, ψ, he, map_mul, Circle.coe_mul, star_mul]
      have hχ : (χ (b t) : ℂ) * star (χ (b t) : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]
        norm_num
      calc
        _ = ((χ (b t) : ℂ) * star (χ (b t) : ℂ)) *
            (φ.val (x * b t) * star (χ x : ℂ)) := by rw [hχ, one_mul]
        _ = _ := by ring
  have hχ : HasDerivAt (fun t : ℝ ↦ (χ (b t) : ℂ))
      (bruhatDiffSymbol (bruhatDiffGenerator a) χ) 0 := by
    change HasDerivAt _ (bruhatDirectionalDeriv a (fun x ↦ (χ x : ℂ)) 1) 0
    simpa only [b, one_mul] using hasDerivAt_bruhatDirectionalDeriv a
      (((mem_bruhatSmoothSubmodule_iff _).mp (pontryaginDual_mem_bruhatSmooth χ)) 1) 1
  have hdiff' : HasDerivAt (fun t ↦ ∫ x in S, F t x ∂η)
      (bruhatDiffSymbol (bruhatDiffGenerator a) χ * ∫ x in S, φ.val x * ψ x ∂η) 0 := by
    rw [funext hshift]
    exact hχ.mul_const _
  simpa only [F', v, hb₀, mul_one, ψ] using hdiff.unique hdiff'

/-- The first-order multiplier formula extends through sums and compositions,
and all operators preserve compact support. -/
private theorem bruhatDiff_setIntegral_symbol (S : Set H) (hS : MeasurableSet S)
    (hS_mul : ∀ (a : LCATopologicalLie H) x (t : ℝ), x * a (Multiplicative.ofAdd t) ∈ S ↔ x ∈ S)
    (χ : PontryaginDual H) (Q : bruhatDiffAlgebra H) (φ : bruhatSmoothSubmodule (G := H))
    (hc : HasCompactSupport φ.val) :
    HasCompactSupport (Q.val φ).val ∧
      (∫ x in S, (Q.val φ).val x * star (χ x : ℂ) ∂η) =
        bruhatDiffSymbol Q χ * ∫ x in S, φ.val x * star (χ x : ℂ) ∂η := by
  let Ch : bruhatSmoothSubmodule (G := H) := ⟨_, pontryaginDual_mem_bruhatSmooth χ⟩
  let I (f : bruhatSmoothSubmodule (G := H)) := ∫ x in S, f.val x * star (χ x : ℂ) ∂η
  have hIn (f : bruhatSmoothSubmodule (G := H)) (hf : HasCompactSupport f.val) :
      Integrable (fun x ↦ f.val x * star (χ x : ℂ)) (η.restrict S) :=
    by
      have hcont : Continuous (fun x ↦ f.val x * star (χ x : ℂ)) :=
        (continuous_bruhatCompactTest f hf).mul (continuous_subtype_val.comp χ.continuous).star
      have hi : Integrable (fun x ↦ f.val x * star (χ x : ℂ)) η :=
        hcont.integrable_of_hasCompactSupport hf.mul_right
      exact hi.restrict
  suffices h : ∀ (L : Module.End ℂ (bruhatSmoothSubmodule (G := H)))
      (_ : L ∈ bruhatDiffAlgebra H), ∃ c : ℂ, L Ch = c • Ch ∧
        ∀ f : bruhatSmoothSubmodule (G := H), HasCompactSupport f.val →
          HasCompactSupport (L f).val ∧ I (L f) = c * I f by
    obtain ⟨c, hCh, hφ⟩ := h Q.val Q.property
    have he : bruhatDiffSymbol Q χ = c := by
      change (Q.val Ch).val 1 = c
      rw [hCh]
      change c * (χ 1 : ℂ) = c
      simp
    rw [he]
    exact hφ φ hc
  intro L hL
  apply Algebra.adjoin_induction (p := fun L _ ↦ ∃ c : ℂ, L Ch = c • Ch ∧
    ∀ f : bruhatSmoothSubmodule (G := H), HasCompactSupport f.val →
      HasCompactSupport (L f).val ∧ I (L f) = c * I f) _ _ _ _ hL
  · rintro _ ⟨a, rfl⟩
    let c := bruhatDiffSymbol (bruhatDiffGenerator a) χ
    refine ⟨c, ?_, fun f hf ↦ ⟨hf.mono' ((subset_tsupport (bruhatFirstOrder a f).val).trans
      (bruhatFirstOrder_tsupport_subset a f)),
      bruhatFirstOrder_setIntegral_symbol η a f hf S hS (hS_mul a) χ⟩⟩
    apply Subtype.ext
    funext x
    change bruhatDirectionalDeriv a (fun y ↦ (χ y : ℂ)) x =
      bruhatDirectionalDeriv a (fun y ↦ (χ y : ℂ)) 1 * (χ x : ℂ)
    simp only [bruhatDirectionalDeriv, one_mul, map_mul, Circle.coe_mul, deriv_const_mul_field]
    exact mul_comm _ _
  · intro c
    refine ⟨c, rfl, fun f hf ↦ ⟨hf.smul_left, ?_⟩⟩
    change (∫ x in S, (c * f.val x) * star (χ x : ℂ) ∂η) = _
    simp only [mul_assoc, integral_const_mul, I]
  · rintro L M _ _ ⟨c, hc, hL⟩ ⟨d, hd, hM⟩
    refine ⟨c + d, by simp only [LinearMap.add_apply, hc, hd, add_smul], fun f hf ↦ ?_⟩
    obtain ⟨hfL, heL⟩ := hL f hf
    obtain ⟨hfM, heM⟩ := hM f hf
    refine ⟨hfL.add hfM, ?_⟩
    change (∫ x in S, ((L f).val x + (M f).val x) * star (χ x : ℂ) ∂η) = _
    simp only [add_mul, integral_add (hIn _ hfL) (hIn _ hfM)]
    change I (L f) + I (M f) = c * I f + d * I f
    rw [heL, heM]
  · rintro L M _ _ ⟨c, hc, hL⟩ ⟨d, hd, hM⟩
    refine ⟨c * d, ?_, fun f hf ↦ ?_⟩
    · change L (M Ch) = _
      rw [hd, map_smul, hc, smul_smul, mul_comm]
    · obtain ⟨hfM, heM⟩ := hM f hf
      obtain ⟨hfL, heL⟩ := hL (M f) hfM
      exact ⟨hfL, by rw [show (L * M) f = L (M f) from rfl, heL, heM, mul_assoc]⟩

end ComponentTests

/-- Bilinear Plancherel with a compact test on the inverse image of a measurable set. -/
private theorem lcaFourier_setIntegral_pairing
    (hν : IsLCAPlancherelMeasure μ ν) (u : Lp ℂ 2 μ)
    {S : Set (PontryaginDual G)} (hS : MeasurableSet S) {φ : PontryaginDual G → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ χ in Inv.inv ⁻¹' S, (lcaFourier_unitary μ ν hν).exists.choose u χ * φ χ⁻¹ ∂ν) =
      ∫ x, u x * (∫ χ in S, φ χ * (χ x : ℂ) ∂ν) ∂μ := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  let U := (lcaFourier_unitary μ ν hν).exists.choose
  let ψ (χ : PontryaginDual G) := star (φ χ⁻¹)
  have hψ : Continuous ψ := (hφ.comp continuous_inv).star
  have hcψ : HasCompactSupport ψ := HasCompactSupport.intro
    ((Homeomorph.inv _).isClosedEmbedding.isCompact_preimage hc) fun χ hn ↦ by
      change star (φ χ⁻¹) = 0
      have hz : φ χ⁻¹ = 0 := image_eq_zero_of_notMem_tsupport
        (show χ⁻¹ ∉ tsupport φ from hn)
      rw [hz, star_zero]
  let T := Inv.inv ⁻¹' S
  have hT : MeasurableSet T := measurable_inv hS
  let q := T.indicator ψ
  have hq₁ : Integrable q ν := (hψ.integrable_of_hasCompactSupport hcψ).indicator hT
  have hq₂ : MemLp q 2 ν := (hψ.memLp_of_hasCompactSupport hcψ).indicator hT.nullMeasurableSet
  let v := U.symm (hq₂.toLp q)
  have hv : (U v : PontryaginDual G → ℂ) =ᵐ[ν] q := by
    rw [show U v = hq₂.toLp q from U.apply_symm_apply _]
    exact hq₂.coeFn_toLp
  obtain ⟨P, hP, hPform⟩ := lcaInverseFourier_zeroAtInfty μ ν hν v q hq₁ hv
  have hEq (x : G) : star (P x) = ∫ χ in S, φ χ * (χ x : ℂ) ∂ν := by
    rw [hPform, Complex.star_def, ← integral_conj]
    have hmp : MeasurePreserving (MeasurableEquiv.inv (PontryaginDual G)) (ν.restrict S)
        (ν.restrict T) := by
      have hp := Measure.measurePreserving_inv ν
      refine ⟨measurable_inv, ?_⟩
      have hpre : Inv.inv ⁻¹' T = S := by ext χ; simp [T]
      change (ν.restrict S).map Inv.inv = ν.restrict T
      rw [← hpre, ← Measure.restrict_map measurable_inv hT, hp.map_eq]
    have hleft : (fun χ : PontryaginDual G ↦ (starRingEnd ℂ) (q χ * (χ x : ℂ))) =
        T.indicator (fun χ ↦ φ χ⁻¹ * (χ⁻¹ x : ℂ)) := by
      funext χ
      by_cases hχ : χ ∈ T
      · have he : (χ⁻¹ x : ℂ) = star (χ x : ℂ) := by
          change (↑((χ x)⁻¹) : ℂ) = _
          rw [Circle.coe_inv_eq_conj, Complex.star_def]
        rw [indicator_of_mem hχ, he]
        simp [q, ψ, hχ]
      · simp [q, hχ]
    rw [hleft, integral_indicator hT, ← hmp.integral_comp']
    congr 1
    funext χ
    simp
  calc
    _ = inner ℂ (U v) (U u) := by
      rw [L2.inner_def, ← integral_indicator hT]
      apply integral_congr_ae
      filter_upwards [hv] with χ hχ
      rw [RCLike.inner_apply, starRingEnd_apply, hχ]
      change T.indicator (fun ζ ↦ U u ζ * φ ζ⁻¹) χ = _
      by_cases hx : χ ∈ T <;> simp [q, ψ, hx]
    _ = inner ℂ v u := U.inner_map_map _ _
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, ← hx, hEq]

/-- Paper: Lemma 10.1.2.2, p. 553. The Plancherel transform of the symbol multiplier
represents the weak Fourier derivative on each real component. Evaluating the test function
at the inverse character transfers the operator to the test function in the bilinear integral. -/
theorem modulatedSobolev_fourier_weakDeriv (hm : IsModulation m)
    (hsurj : Function.Surjective m) (hν : IsLCAPlancherelMeasure μ ν) (N : ℕ)
    (D : bruhatDiffAlgebra (PontryaginDual G)) (hD : Algebra.adjoin ℂ {D} = ⊤)
    (k : Fin (N + 1)) (f : ModulatedSobolev m μ (2 * (N : ℝ))) (u v : Lp ℂ 2 μ)
    (hu : (u : G → ℂ) =ᵐ[μ] (f : G → ℂ))
    (hv : (v : G → ℂ) =ᵐ[μ] fun x ↦ bruhatDiffSymbol (D ^ (k : ℕ))
      (pontryaginDual_eval x⁻¹) * f x) :
    let U := (lcaFourier_unitary μ ν hν).exists.choose
    ∀ (χ₀ : PontryaginDual G) (φ : bruhatSmoothSubmodule (G := PontryaginDual G)),
      HasCompactSupport φ.val →
      ∫ χ in connectedComponent χ₀, U v χ * φ.val χ⁻¹ ∂ν =
        ∫ χ in connectedComponent χ₀, U u χ * ((D ^ (k : ℕ)).val φ).val χ⁻¹ ∂ν := by
  dsimp only
  intro χ₀ φ hc
  let H := PontryaginDual G
  let : BorelSpace H := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let S := Inv.inv ⁻¹' connectedComponent χ₀
  have hS : MeasurableSet S := measurable_inv isClosed_connectedComponent.measurableSet
  have hpre : Inv.inv ⁻¹' S = connectedComponent χ₀ := by ext χ; simp [S]
  have hS_mul (a : LCATopologicalLie H) (χ : H) (t : ℝ) :
      χ * a (Multiplicative.ofAdd t) ∈ S ↔ χ ∈ S := by
    let b (r : ℝ) := (χ * a (Multiplicative.ofAdd r))⁻¹
    have hb : Continuous b := (continuous_const.mul (a.continuous.comp continuous_ofAdd)).inv
    have hb₀ : b 0 = χ⁻¹ := by simp [b]
    have hmem : b t ∈ connectedComponent (χ⁻¹ : H) :=
      (isPreconnected_range hb).subset_connectedComponent
        ⟨0, hb₀⟩ (mem_range_self t)
    change b t ∈ connectedComponent χ₀ ↔ χ⁻¹ ∈ connectedComponent χ₀
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem,
      connectedComponent_eq hmem]
  let Q := D ^ (k : ℕ)
  have hchar (x : G) (χ : H) : star (pontryaginDual_eval x⁻¹ χ : ℂ) = (χ x : ℂ) := by
    change star (χ x⁻¹ : ℂ) = (χ x : ℂ)
    rw [map_inv, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
  have hQ (x : G) := bruhatDiff_setIntegral_symbol ν S hS hS_mul (pontryaginDual_eval x⁻¹) Q φ hc
  have hcQ : HasCompactSupport (Q.val φ).val := (hQ 1).1
  have hp := lcaFourier_setIntegral_pairing μ ν hν v hS (continuous_bruhatCompactTest φ hc) hc
  have hq := lcaFourier_setIntegral_pairing μ ν hν u hS
    (continuous_bruhatCompactTest (Q.val φ) hcQ) hcQ
  rw [hpre] at hp hq
  rw [hp, hq]
  apply integral_congr_ae
  filter_upwards [hv, hu] with x hx hy
  have he := (hQ x).2
  simp only [hchar] at he
  rw [he, hx, hy]
  ring

/-- Paper: Lemma 10.1.2.2, p. 552. At degree 2N the weak Fourier derivatives through
order N for any algebra generator give a topological embedding. Each coordinate satisfies
the componentwise test integral for every Sobolev class and agrees with the classical
derivative on smooth compactly supported data. -/
theorem modulatedSobolev_fourierDeriv_topology (_hm : IsModulation m)
    (_hsurj : Function.Surjective m) (_hν : IsLCAPlancherelMeasure μ ν) (N : ℕ)
    (D : bruhatDiffAlgebra (PontryaginDual G)) (_hD : Algebra.adjoin ℂ {D} = ⊤) :
    let E := ModulatedSobolev m μ (2 * (N : ℝ))
    let U := (lcaFourier_unitary μ ν _hν).exists.choose
    ∃ A : Fin (N + 1) → (E →L[ℂ] Lp ℂ 2 ν),
      (∀ f : E, ∃ u : Lp ℂ 2 μ, (u : G → ℂ) =ᵐ[μ] (f : G → ℂ) ∧
        ∀ (k : Fin (N + 1)) (χ₀ : PontryaginDual G)
          (φ : bruhatSmoothSubmodule (G := PontryaginDual G)), HasCompactSupport φ.val →
          ∫ χ in connectedComponent χ₀, A k f χ * φ.val χ⁻¹ ∂ν =
            ∫ χ in connectedComponent χ₀, U u χ * ((D ^ (k : ℕ)).val φ).val χ⁻¹ ∂ν) ∧
      (∀ (f : G →C_c ℂ), IsBruhatSmooth (f : G → ℂ) →
        ∃ (u : E) (F : bruhatSmoothSubmodule (G := PontryaginDual G)),
          (u : G → ℂ) =ᵐ[μ] (f : G → ℂ) ∧ F.val = lcaFourier μ f ∧
          ∀ k, (A k u : PontryaginDual G → ℂ) =ᵐ[ν] ((D ^ (k : ℕ)).val F).val) ∧
      IsEmbedding (fun f : E ↦ fun k ↦ A k f) := by
  dsimp only
  let E := ModulatedSobolev m μ (2 * (N : ℝ))
  obtain ⟨b, hb, hbν, _⟩ := modulatedSobolev_bidual m μ ν _hm _hsurj _hν (2 * (N : ℝ))
  obtain ⟨a, c, ha, hDpow⟩ := modulatedSobolev_generator_symbol m _hm _hsurj b D _hD
  obtain ⟨B, hB, hEmb⟩ :=
    modulatedSobolev_affineLogPower_graph m μ N (-a) c (neg_ne_zero.mpr ha)
  let U := (lcaFourier_unitary μ ν _hν).exists.choose
  let A (k : Fin (N + 1)) : E →L[ℂ] Lp ℂ 2 ν :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp (B k)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro f
    have hu : (B 0 f : G → ℂ) =ᵐ[μ] (f : G → ℂ) := by simpa using hB 0 f
    refine ⟨B 0 f, hu, fun k ↦ ?_⟩
    apply modulatedSobolev_fourier_weakDeriv m μ ν _hm _hsurj _hν N D _hD k f _ (B k f) hu
    filter_upwards [hB k f] with x hx
    rw [show pontryaginDual_eval x⁻¹ = b x⁻¹ from PontryaginDual.ext (fun χ ↦ (hb x⁻¹ χ).symm),
      hDpow, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using hx
  · intro f hf
    let w := modulatedSobolevWeight m
    let μw := sobolevMeasure μ w (2 * (N : ℝ))
    let ρ (x : G) : ℝ := (1 + (w x : ℝ) ^ 2) ^ ((2 * (N : ℝ)) / 2)
    have hbase (x : G) : 0 < 1 + (w x : ℝ) ^ 2 := by positivity
    have hρ : Continuous ρ :=
      (continuous_const.add ((NNReal.continuous_coe.comp
        (modulatedSobolevWeight_subadditive m).1).pow 2)).rpow_const
        fun x ↦ Or.inl (hbase x).ne'
    have hρpos (x : G) : 0 < ρ x := Real.rpow_pos_of_pos (hbase x) _
    let : IsLocallyFiniteMeasure μw := IsLocallyFiniteMeasure.withDensity_ofReal hρ
    have hAC : μ ≪ μw :=
      withDensity_absolutelyContinuous' hρ.measurable.aemeasurable.ennreal_ofReal
        (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')
    have hf₂ : MemLp (f : G → ℂ) 2 μw := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
    let u : E := hf₂.toLp f
    have hu : (u : G → ℂ) =ᵐ[μ] (f : G → ℂ) := hAC.ae_eq hf₂.coeFn_toLp
    obtain ⟨F, hF, htest⟩ := modulatedSobolev_fourier_test_symbol μ ν m _hm _hsurj _hν b hb hbν f hf
    refine ⟨u, F, hu, hF, fun k ↦ ?_⟩
    let z (x : G) := -a * (Real.log ((m x).val : ℝ) : ℂ) + c
    let g (x : G) := z x ^ (k : ℕ) * f x
    have hz : Continuous z :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_log_modulation m))).add
        continuous_const
    have hg : Integrable g μ :=
      ((hz.pow (k : ℕ)).mul f.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_left
    have hgu : (B k u : G → ℂ) =ᵐ[μ] g :=
      (hB k u).trans (hu.mono fun x hx ↦ congrArg (z x ^ (k : ℕ) * ·) hx)
    have hg₂ : MemLp g 2 μ := (Lp.memLp (B k u)).ae_eq hgu
    have hBg : B k u = hg₂.toLp g := Lp.ext (hgu.trans hg₂.coeFn_toLp.symm)
    have hspec := (lcaFourier_unitary μ ν _hν).exists.choose_spec g hg hg₂
    change (U (B k u) : PontryaginDual G → ℂ) =ᵐ[ν] _
    rw [hBg]
    refine hspec.trans (htest (D ^ (k : ℕ)) g hg fun x ↦ ?_)
    have hInv : Real.log ((m x⁻¹).val : ℝ) = -Real.log ((m x).val : ℝ) := by
      rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
    simp only [g, z, hDpow, hInv, Complex.ofReal_neg, mul_neg, neg_mul]
  · have hU : IsEmbedding (Pi.map (fun _ : Fin (N + 1) ↦ U)) :=
      IsEmbedding.piMap fun _ ↦ U.isometry.isEmbedding
    exact hU.comp hEmb

/-- Paper: Remark 10.1.2.3, p. 553. The real frequency supplied by the module gives
a one-parameter subgroup of the dual whose derivative generates the differential algebra. -/
theorem modulatedSobolev_exists_fourierDeriv_generator (hm : IsModulation m)
    (hsurj : Function.Surjective m) :
    ∃ δ : LCATopologicalLie (PontryaginDual G),
      (∀ (t : ℝ) (g : G), δ (Multiplicative.ofAdd t) g =
        Circle.exp (2 * Real.pi * t * Real.log ((m g).val : ℝ))) ∧
      Algebra.adjoin ℂ {bruhatDiffGenerator δ} = ⊤ := by
  obtain ⟨b, hb⟩ := pontryaginDual_bidual (G := G)
  obtain ⟨δ, hδ, hgen⟩ := modulatedSobolev_normalized_generator m hm hsurj b
  exact ⟨δ, fun t x ↦ (hb x _).symm.trans (hδ t x), hgen⟩

/-- Paper: Lemma 10.1.2.2, p. 553. For every continuous compactly supported function,
its Fourier transform is smooth along each real frequency line. At each character its
normalized kth derivative equals the Fourier transform of its kth logarithmic moment
by (10.1.2.11)–(10.1.2.12). -/
theorem modulatedSobolev_fourier_compact_logMoment (hm : IsModulation m)
    (hsurj : Function.Surjective m) (f : G →C_c ℂ) (χ : PontryaginDual G) (k : ℕ) :
    let δ := (modulatedSobolev_exists_fourierDeriv_generator m hm hsurj).choose
    let F := fun r : ℝ ↦ lcaFourier μ f (χ * δ (Multiplicative.ofAdd r))
    ContDiff ℝ (⊤ : ℕ∞) F ∧
      ((-2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ k * iteratedDeriv k F 0 =
        lcaFourier μ (fun g ↦ f g * (Real.log ((m g).val : ℝ) : ℂ) ^ k) χ := by
  dsimp only
  let δ := (modulatedSobolev_exists_fourierDeriv_generator m hm hsurj).choose
  have hδ := (modulatedSobolev_exists_fourierDeriv_generator m hm hsurj).choose_spec.1
  let ℓ (g : G) := Real.log ((m g).val : ℝ)
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I
  let a (g : G) := c * (ℓ g : ℂ)
  let ψ (g : G) := star (χ g : ℂ)
  let E (r : ℝ) (g : G) := Complex.exp ((r : ℂ) * a g)
  let F (n : ℕ) (r : ℝ) (g : G) := (a g ^ n * f g * ψ g) * E r g
  have ha : Continuous a :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_log_modulation m))
  have hψ : Continuous ψ := (continuous_subtype_val.comp χ.continuous).star
  have hE (r : ℝ) : Continuous (E r) := (continuous_const.mul ha).cexp
  have hEnorm (r : ℝ) (g : G) : ‖E r g‖ = 1 := by
    have he : E r g = (Circle.exp (-(2 * Real.pi * r * ℓ g)) : ℂ) := by
      rw [Circle.coe_exp]
      change Complex.exp ((r : ℂ) * (c * (ℓ g : ℂ))) = _
      congr 1
      push_cast
      dsimp only [c]
      ring
    rw [he, Circle.norm_coe]
  have hder (n : ℕ) (r : ℝ) (g : G) : HasDerivAt (fun y ↦ F n y g) (F (n + 1) r g) r := by
    have hbase : HasDerivAt (fun t ↦ E t g) (E r g * a g) r := by
      simpa only [id_eq, Complex.ofReal_one, one_mul] using
        (((hasDerivAt_id r).ofReal_comp.mul_const (a g)).cexp)
    have he : F (n + 1) r g = (a g ^ n * f g * ψ g) * (E r g * a g) := by
      simp only [F, pow_succ]
      ring
    rw [he]
    exact hbase.const_mul _
  have hF (n : ℕ) (r : ℝ) : Continuous (F n r) :=
    (((ha.pow n).mul f.continuous).mul hψ).mul (hE r)
  have hFint (n : ℕ) (r : ℝ) : Integrable (F n r) μ :=
    (hF n r).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left.mul_right.mul_right
  have hdiff (n : ℕ) (r : ℝ) : HasDerivAt (fun y ↦ ∫ g, F n y g ∂μ)
      (∫ g, F (n + 1) r g ∂μ) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F n) (F' := F (n + 1)) (s := univ) (bound := fun g ↦ ‖F (n + 1) 0 g‖)
      univ_mem (.of_forall fun y ↦ (hF n y).aestronglyMeasurable)
      (hFint n r) (hF _ r).aestronglyMeasurable ?_ (hFint (n + 1) 0).norm
      (.of_forall fun g y _ ↦ hder n y g)).2
    exact .of_forall fun g y _ ↦ by simp only [F, norm_mul, hEnorm, mul_one, le_rfl]
  have hFourier : (fun r : ℝ ↦ lcaFourier μ f (χ * δ (Multiplicative.ofAdd r))) =
      fun r ↦ ∫ g, F 0 r g ∂μ := by
    funext r
    unfold lcaFourier
    apply integral_congr_ae
    exact .of_forall fun g ↦ by
      have hphase : star (δ (Multiplicative.ofAdd r) g : ℂ) = E r g := by
        change star ((modulatedSobolev_exists_fourierDeriv_generator m hm hsurj).choose
          (Multiplicative.ofAdd r) g : ℂ) = E r g
        rw [hδ, Circle.coe_exp, Complex.star_def, ← Complex.exp_conj]
        change Complex.exp _ = Complex.exp ((r : ℂ) * (c * (ℓ g : ℂ)))
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      change f g * star (↑(χ g * δ (Multiplicative.ofAdd r) g) : ℂ) = _
      simp only [Circle.coe_mul, star_mul, hphase, F, ψ, pow_zero, one_mul]
      ring
  change ContDiff ℝ (⊤ : ℕ∞)
      (fun r : ℝ ↦ lcaFourier μ f (χ * δ (Multiplicative.ofAdd r))) ∧ _
  rw [hFourier]
  have hiter (n : ℕ) : iteratedDeriv n (fun r ↦ ∫ g, F 0 r g ∂μ) =
      fun r ↦ ∫ g, F n r g ∂μ := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun r ↦ (hdiff n r).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ ↦ ?_), ?_⟩
  · rw [hiter]
    exact fun r ↦ (hdiff n r).differentiableAt
  · rw [hiter, ← integral_const_mul]
    unfold lcaFourier
    apply integral_congr_ae
    exact .of_forall fun g ↦ by
      have hc : c ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      change c⁻¹ ^ k * F k 0 g = _
      simp only [F, E, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, a, mul_pow]
      rw [show c⁻¹ ^ k * (c ^ k * (ℓ g : ℂ) ^ k * f g * ψ g) =
        (c⁻¹ ^ k * c ^ k) * (f g * (ℓ g : ℂ) ^ k * ψ g) by ring,
        ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]

/-- Paper: Remark 10.1.2.3, p. 553. The dual of the additive p-adic field is totally
disconnected, so every continuous one-parameter subgroup of it is constant. -/
theorem padic_sobolev_totallyDisconnected_dual (p : ℕ) [Fact p.Prime] :
    TotallyDisconnectedSpace (PontryaginDual (Multiplicative (Padic p))) := by
  let : TotallySeparatedSpace (Padic p) := totallySeparatedSpace_iff_exists_isClopen.mpr
    fun x y h ↦ ⟨Metric.ball x (dist x y), IsUltrametricDist.isClopen_ball _ _,
      Metric.mem_ball_self (dist_pos.mpr h), by simp [Metric.mem_ball, dist_comm y x]⟩
  let : TotallyDisconnectedSpace (Multiplicative (Padic p)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Padic p))
  exact (exists_padicPontryaginDualEquiv p).choose.toHomeomorph.totallyDisconnectedSpace

/-- Paper: Remark 10.1.2.3, p. 553. In the self-dual p-adic coordinate the absolute
value is an unbounded Sobolev weight. -/
theorem padic_sobolevWeight_unbounded (p : ℕ) [Fact p.Prime] :
    let e := (exists_padicPontryaginDualEquiv p).choose
    let w := fun χ : PontryaginDual (Multiplicative (Padic p)) ↦ ‖(e.symm χ).toAdd‖₊
    IsSobolevWeight w ∧ ¬ BddAbove (range w) := by
  dsimp only
  let e := (exists_padicPontryaginDualEquiv p).choose
  refine ⟨⟨continuous_nnNorm.comp (continuous_toAdd.comp e.symm.continuous), 1, one_pos, ?_⟩, ?_⟩
  · intro χ ψ
    change ‖(e.symm (χ * ψ)).toAdd‖₊ ≤ 1 * (‖(e.symm χ).toAdd‖₊ + ‖(e.symm ψ).toAdd‖₊)
    rw [one_mul, map_mul]
    exact nnNorm_add_le _ _
  · rintro ⟨M, hM⟩
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M : ℝ) hp
    let x : Padic p := ((p : Padic p)⁻¹) ^ n
    have hbound : ‖(e.symm (e (Multiplicative.ofAdd x))).toAdd‖₊ ≤ M := hM (mem_range_self _)
    rw [e.symm_apply_apply] at hbound
    have hreal : ‖x‖ ≤ (M : ℝ) := hbound
    have hnorm : ‖x‖ = (p : ℝ) ^ n := by
      dsimp only [x]
      rw [norm_pow, norm_inv, Padic.norm_p, inv_inv]
    exact (not_lt_of_ge (hnorm ▸ hreal)) hn

section RealFourierTests

open scoped FourierTransform

/-- Bilinear Plancherel on the real line, for an arbitrary L² class and a compact smooth test. -/
private theorem realFourier_integral_pairing (u : Lp ℂ 2 (volume : Measure ℝ))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, Lp.fourierTransformₗᵢ ℝ ℂ u x * φ x) = ∫ x, u x * 𝓕 φ x := by
  let hc' : HasCompactSupport (fun x ↦ star (φ x)) :=
    hc.mono' fun x hx ↦ subset_tsupport φ (fun he ↦ hx (by simp [he]))
  let ψ := hc'.toSchwartzMap (Complex.conjCLE.contDiff.comp hφ)
  let U := Lp.fourierTransformₗᵢ ℝ ℂ
  let q := ψ.toLp 2
  have hq : (q : ℝ → ℂ) =ᵐ[volume] fun x ↦ star (φ x) := ψ.coeFn_toLp 2
  have hv : (U.symm q : ℝ → ℂ) =ᵐ[volume] ((𝓕⁻ ψ : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    have he : U.symm q = (𝓕⁻ ψ).toLp 2 := SchwartzMap.toLp_fourierInv_eq ψ
    rw [he]
    exact (𝓕⁻ ψ).coeFn_toLp 2
  have hψ (x : ℝ) : star ((𝓕⁻ ψ : SchwartzMap ℝ ℂ) x) = 𝓕 φ x := by
    rw [show (𝓕⁻ ψ : SchwartzMap ℝ ℂ) x = (𝓕⁻ (ψ : ℝ → ℂ)) x from
      congrFun ψ.fourierInv_coe x, Real.fourierInv_eq', Real.fourier_eq', Complex.star_def,
      ← integral_conj]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      change starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * inner ℝ y x) * Complex.I) *
        star (φ y)) = Complex.exp (↑(-2 * Real.pi * inner ℝ y x) * Complex.I) * φ y
      rw [map_mul, show starRingEnd ℂ (star (φ y)) = φ y from star_star _, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      push_cast
      ring
  calc
    _ = inner ℂ q (U u) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, hx, star_star]
    _ = inner ℂ (U.symm q) u := by
      rw [← U.inner_map_map (U.symm q) u, U.apply_symm_apply]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, hx, hψ]

/-- Paper: Remark 10.1.2.3, p. 553. On the additive real line with exponential module
and Lebesgue measure, the weak ordinary derivatives of the Plancherel transform through
order N induce the degree-2N topology. -/
theorem realSobolev_fourierDeriv_topology (N : ℕ) :
    let E := WeightedSobolev (volume : Measure ℝ) (fun x ↦ ‖x‖₊) (2 * (N : ℝ))
    ∃ A : Fin (N + 1) → (E →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
      (∀ f : E, ∃ u : Lp ℂ 2 (volume : Measure ℝ), (u : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) ∧
        ∀ (k : Fin (N + 1)) (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ∫ x, A k f x * φ x = (-1 : ℂ) ^ (k : ℕ) *
            ∫ x, Lp.fourierTransformₗᵢ ℝ ℂ u x * iteratedDeriv (k : ℕ) φ x) ∧
      IsEmbedding (fun f : E ↦ fun k ↦ A k f) := by
  dsimp only
  let E := WeightedSobolev (volume : Measure ℝ) (fun x ↦ ‖x‖₊) (2 * (N : ℝ))
  have hupper (k : Fin (N + 1)) (x : ℝ) :
      ‖(x : ℂ)‖ ^ (2 * (k : ℕ)) ≤ (2 : ℝ) ^ N * (1 + (‖x‖₊ : ℝ) ^ 2) ^ N := by
    rw [Complex.norm_real, pow_mul, coe_nnNorm]
    have hbase : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h₁ : (‖x‖ ^ 2) ^ (k : ℕ) ≤ (1 + ‖x‖ ^ 2) ^ (k : ℕ) :=
      pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _
    have h₂ : (1 + ‖x‖ ^ 2) ^ (k : ℕ) ≤ (1 + ‖x‖ ^ 2) ^ N :=
      pow_le_pow_right₀ hbase (Nat.le_of_lt_succ k.isLt)
    exact (h₁.trans h₂).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have hlower (x : ℝ) :
      (1 + (‖x‖₊ : ℝ) ^ 2) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖(x : ℂ)‖ ^ (2 * N)) := by
    rw [Complex.norm_real, pow_mul, coe_nnNorm]
    rcases le_total (‖x‖ ^ 2) 1 with h | h
    · calc
        _ ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (pow_nonneg (sq_nonneg _) _))
    · calc
        _ ≤ (2 * ‖x‖ ^ 2) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          gcongr
          exact le_add_of_nonneg_left zero_le_one
  obtain ⟨B, hB, hEmb⟩ := sobolev_power_graph (volume : Measure ℝ) continuous_nnNorm N
    (fun x ↦ (x : ℂ)) Complex.continuous_ofReal ((2 : ℝ) ^ N) (by positivity) hupper hlower
  let U := Lp.fourierTransformₗᵢ ℝ ℂ
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  let A (k : Fin (N + 1)) : E →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp (c ^ (k : ℕ) • B k)
  refine ⟨A, ?_, ?_⟩
  · intro f
    have h0 : (B 0 f : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := by
      simpa only [Fin.val_zero, pow_zero, one_mul] using hB 0 f
    refine ⟨B 0 f, h0, fun k φ hφ hφc ↦ ?_⟩
    have hD (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n φ) := by
      rw [iteratedDeriv_eq_iterate]
      exact hφ.iterate_deriv n
    have hDc (n : ℕ) : HasCompactSupport (iteratedDeriv n φ) := by
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using hφc
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have hF := Real.fourier_iteratedDeriv hφ
      (fun n _ ↦ (hD n).continuous.integrable_of_hasCompactSupport (hDc n))
      (n := (k : ℕ)) (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)
    change (∫ x, U (c ^ (k : ℕ) • B k f) x * φ x) =
      (-1 : ℂ) ^ (k : ℕ) * ∫ x, U (B 0 f) x * iteratedDeriv (k : ℕ) φ x
    rw [realFourier_integral_pairing _ φ hφ hφc,
      realFourier_integral_pairing _ _ (hD _) (hDc _), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (c ^ (k : ℕ)) (B k f), hB k f, h0] with x hx hx' hx₀
    rw [hx, Pi.smul_apply, smul_eq_mul, hx', hx₀, hF]
    change c ^ (k : ℕ) * ((x : ℂ) ^ (k : ℕ) * f x) * 𝓕 φ x =
      (-1 : ℂ) ^ (k : ℕ) * (f x * ((2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^
        (k : ℕ) * 𝓕 φ x))
    simp only [show c = (-1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by simp [c], mul_pow]
    ring
  · have hU : IsEmbedding (Pi.map (fun k : Fin (N + 1) ↦
          fun a : Lp ℂ 2 (volume : Measure ℝ) ↦ U (c ^ (k : ℕ) • a))) :=
      IsEmbedding.piMap fun k ↦ U.isometry.isEmbedding.comp
        (Homeomorph.smulOfNeZero (c ^ (k : ℕ)) (pow_ne_zero _ hc)).isEmbedding
    exact hU.comp hEmb

end RealFourierTests

/-- On the real line, `|u|^(2k) (1 + |u|²)^(-s/2)` is Lebesgue integrable exactly when
`2k + 1 < s`. -/
private theorem integrable_pow_mul_one_add_sq_rpow_iff (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun u : ℝ ↦ |u| ^ (2 * k) * (1 + |u| ^ 2) ^ (-s / 2)) ↔
      2 * (k : ℝ) + 1 < s := by
  constructor
  · intro h
    have hI : IntegrableOn (fun x : ℝ ↦ x ^ (2 * (k : ℝ) - s)) (Ioi 1) := by
      refine (h.integrableOn.const_mul ((2 : ℝ) ^ (s / 2))).mono' ?_ ?_
      · exact (continuousOn_id.rpow_const fun x hx ↦
          Or.inl (zero_lt_one.trans hx).ne').aestronglyMeasurable measurableSet_Ioi
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ ?_
        have hx0 : 0 < x := zero_lt_one.trans hx
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        have hle : 1 + |x| ^ 2 ≤ 2 * x ^ 2 := by
          rw [abs_of_pos hx0]; nlinarith
        have h1 : (2 * x ^ 2) ^ (-s / 2) ≤ (1 + |x| ^ 2) ^ (-s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
        have h2 : (2 * x ^ 2) ^ (-s / 2) = (2 : ℝ) ^ (-s / 2) * x ^ (-s) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hx0.le]
          congr 2; ring
        have h3 : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (-s / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf; exact Real.rpow_zero 2
        have h4 : x ^ (2 * (k : ℝ) - s) = |x| ^ (2 * k) * x ^ (-s) := by
          rw [sub_eq_add_neg, Real.rpow_add hx0, abs_of_pos hx0, ← Real.rpow_natCast]
          norm_num
        calc x ^ (2 * (k : ℝ) - s)
            = |x| ^ (2 * k) * ((2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-s / 2) * x ^ (-s))) := by
              rw [← mul_assoc ((2 : ℝ) ^ (s / 2)), h3, one_mul, h4]
          _ ≤ |x| ^ (2 * k) * ((2 : ℝ) ^ (s / 2) * (1 + |x| ^ 2) ^ (-s / 2)) := by
              rw [← h2]; gcongr
          _ = (2 : ℝ) ^ (s / 2) * (|x| ^ (2 * k) * (1 + |x| ^ 2) ^ (-s / 2)) := by ring
    have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hI
    linarith
  · intro h
    have hr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < s - 2 * (k : ℝ) := by simp; linarith
    have hint := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hr
    refine hint.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
    · exact ((continuous_abs.pow _).mul ((continuous_const.add (continuous_abs.pow 2)).rpow_const
        fun u ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).aestronglyMeasurable
    · have hp : 0 < 1 + |u| ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
      have hexp : -(s - 2 * (k : ℝ)) / 2 = (k : ℝ) + -s / 2 := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, hexp,
        Real.rpow_add hp, Real.rpow_natCast, pow_mul]
      gcongr
      exact le_add_of_nonneg_left zero_le_one

/-- For a surjective modulation and any Haar measure, a continuous function of the logarithm
of the module is integrable on the group exactly when it is Lebesgue integrable on the real
line: the canonical Haar measure is the kernel's probability Haar measure times `dt/t`, and
`dt/t` is the exponential image of Lebesgue measure. -/
private theorem integrable_comp_log_module_iff (hm : IsModulation m) (hsurj : Function.Surjective m)
    {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun x ↦ h (Real.log ((m x).val : ℝ))) μ ↔ Integrable h := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  set f : G → ℝ := fun x ↦ h (Real.log ((m x).val : ℝ))
  set F : ℝ≥0ˣ → ℝ := fun t ↦ h (Real.log ((t.val : ℝ≥0) : ℝ))
  have hne (t : ℝ≥0ˣ) : ((t.val : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr t.ne_zero
  have hFc : Continuous F := hh.comp ((NNReal.continuous_coe.comp Units.continuous_val).log hne)
  have hfc : Continuous f := hFc.comp m.continuous
  obtain ⟨τ', hτ'⟩ := hm.exists_section
  let r : ℝ≥0ˣ →ₜ* m.toMonoidHom.range :=
    ⟨(MonoidHom.id ℝ≥0ˣ).codRestrict _ fun t ↦ hsurj t, continuous_id.subtype_mk _⟩
  let τ : ℝ≥0ˣ →ₜ* G := τ'.comp r
  have hτ : Function.RightInverse τ m := fun t ↦ hτ' (r t)
  have : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let μ₁ : Measure m.toMonoidHom.ker := Measure.haarMeasure ⊤
  have hμ₁ : μ₁ univ = 1 := Measure.haarMeasure_self
  have hcan := canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁
  have hνH : (canonicalModulatedHaar m hm).IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have h1 : Integrable f μ ↔ Integrable f (canonicalModulatedHaar m hm) := by
    constructor
    · intro h; rw [Measure.isMulLeftInvariant_eq_smul (canonicalModulatedHaar m hm) μ]
      exact h.smul_measure_nnreal
    · intro h; rw [Measure.isMulLeftInvariant_eq_smul μ (canonicalModulatedHaar m hm)]
      exact h.smul_measure_nnreal
  have hφ : Continuous fun z : m.toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2 := by fun_prop
  have h2 : Integrable f (canonicalModulatedHaar m hm) ↔
      Integrable (F ∘ Prod.snd) (μ₁.prod positiveRealHaar) := by
    rw [hcan, integrable_map_measure hfc.aestronglyMeasurable hφ.aemeasurable]
    congr! 1
    funext z
    have hk : m (z.1 : G) = 1 := z.1.property
    simp only [Function.comp_apply, f, F, map_mul, hk, one_mul, hτ z.2]
  have h3 : Integrable (F ∘ Prod.snd) (μ₁.prod positiveRealHaar) ↔
      Integrable F positiveRealHaar := by
    rw [← integrable_map_measure hFc.aestronglyMeasurable measurable_snd.aemeasurable,
      Measure.map_snd_prod, hμ₁, one_smul]
  have h4 : Integrable F positiveRealHaar ↔ Integrable h := by
    have hE : Continuous fun x : ℝ ↦ Units.mk0 (Real.exp x).toNNReal
        (Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos x))) := by
      rw [Units.continuous_iff]
      refine ⟨continuous_real_toNNReal.comp Real.continuous_exp, ?_⟩
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact (continuous_real_toNNReal.comp Real.continuous_exp).inv₀ fun x ↦
        Real.toNNReal_eq_zero.not.mpr (not_le_of_gt (Real.exp_pos x))
    unfold positiveRealHaar
    rw [integrable_map_measure hFc.aestronglyMeasurable hE.aemeasurable]
    congr! 1
    funext x
    simp [F, Real.coe_toNNReal _ (Real.exp_pos x).le]
  rw [h1, h2, h3, h4]

/-- Paper: Lemma 10.1.2.4, p. 554. The reciprocal logarithmic Sobolev
density is integrable exactly above degree one. -/
theorem modulatedSobolev_reciprocal_integrable_iff (_hm : IsModulation m)
    (_hsurj : Function.Surjective m) {s : ℝ} (_hs : 0 ≤ s) :
    Integrable (fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)) μ ↔ 1 < s := by
  have hh : Continuous fun u : ℝ ↦ (1 + |u| ^ 2) ^ (-s / 2) :=
    (continuous_const.add (continuous_abs.pow 2)).rpow_const
      fun u ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  refine (integrable_comp_log_module_iff m μ _hm _hsurj hh).trans ?_
  simpa using integrable_pow_mul_one_add_sq_rpow_iff 0 _hs

/-- Paper: Proposition 10.1.2.5, p. 554. The unweighted product pairing on the group
identifies the strong dual isometrically with the space of opposite degree. -/
theorem modulatedSobolev_dual (_hm : IsModulation m) (_hsurj : Function.Surjective m)
    {s : ℝ} (_hs : 0 ≤ s) :
    ∃! T : StrongDual ℂ (ModulatedSobolev m μ s) ≃ₗᵢ[ℂ] ModulatedSobolev m μ (-s),
      ∀ Λ f, Integrable (fun x ↦ f x * T Λ x) μ ∧ Λ f = ∫ x, f x * T Λ x ∂μ :=
  weightedSobolev_dual_of_continuous μ (modulatedSobolevWeight_subadditive m).1 s

-- The logarithmic bracket grows at most quadratically under a real shift.
private theorem one_add_sq_add_le (c t : ℝ) :
    1 + |t + c| ^ 2 ≤ 2 * (1 + c ^ 2) * (1 + |t| ^ 2) := by
  have hcross : 2 * |t| * |c| ≤ |t| ^ 2 + |c| ^ 2 := two_mul_le_add_sq |t| |c|
  have hsq : |t + c| ^ 2 ≤ (|t| + |c|) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_abs, abs_of_nonneg (add_nonneg (abs_nonneg t) (abs_nonneg c))] using
      abs_add_le t c
  nlinarith [sq_nonneg (|t| * |c|), sq_abs c, sq_abs t]

/-- Raising the shifted bracket to any real power costs only a constant depending on the shift. -/
private theorem one_add_sq_add_rpow_le (σ c t : ℝ) :
    (1 + |t + c| ^ 2) ^ σ ≤ (2 * (1 + c ^ 2)) ^ |σ| * (1 + |t| ^ 2) ^ σ := by
  by_cases hσ : 0 ≤ σ
  · have hbase := one_add_sq_add_le c t
    calc
      (1 + |t + c| ^ 2) ^ σ ≤ (2 * (1 + c ^ 2) * (1 + |t| ^ 2)) ^ σ :=
        Real.rpow_le_rpow (by positivity) hbase hσ
      _ = (2 * (1 + c ^ 2)) ^ σ * (1 + |t| ^ 2) ^ σ := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = (2 * (1 + c ^ 2)) ^ |σ| * (1 + |t| ^ 2) ^ σ := by rw [abs_of_nonneg hσ]
  · have hσn : σ < 0 := lt_of_not_ge hσ
    have hlow : (1 + |t| ^ 2) / (2 * (1 + c ^ 2)) ≤ 1 + |t + c| ^ 2 := by
      have h := one_add_sq_add_le (-c) (t + c)
      have hshift : t + c + -c = t := by ring
      have hsq : (-c) ^ 2 = c ^ 2 := by ring
      rw [hshift, hsq] at h
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact h
    calc
      (1 + |t + c| ^ 2) ^ σ ≤ ((1 + |t| ^ 2) / (2 * (1 + c ^ 2))) ^ σ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlow hσn.le
      _ = (1 + |t| ^ 2) ^ σ / (2 * (1 + c ^ 2)) ^ σ := by
        rw [Real.div_rpow (by positivity) (by positivity)]
      _ = (2 * (1 + c ^ 2)) ^ |σ| * (1 + |t| ^ 2) ^ σ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), abs_of_neg hσn, mul_comm]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
private theorem lp_norm_sq_eq_integral (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : G → ℂ) x‖ ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), Real.sq_sqrt inner_self_nonneg]
    _ = RCLike.re (∫ x, inner ℂ (f x) (f x) ∂μ) := by rw [L2.inner_def]
    _ = ∫ x, RCLike.re (inner ℂ (f x) (f x)) ∂μ :=
      (integral_re (L2.integrable_inner f f)).symm
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by simp_rw [inner_self_eq_norm_sq]

omit [CommGroup G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- Multiplication by a bounded continuous function is a bounded operator on Haar `L²`. -/
private theorem lp_mulCLM {ψ : G → ℂ} (hψ : Continuous ψ) {C : ℝ}
    (hC : 0 ≤ C) (hψC : ∀ x, ‖ψ x‖ ≤ C) :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ v, ‖M v‖ ≤ C * ‖v‖) ∧ ∀ v, (M v : G → ℂ) =ᵐ[μ] fun x ↦ ψ x * v x := by
  have hmem (v : Lp ℂ 2 μ) : MemLp (fun x ↦ ψ x * v x) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ψ x * v x) μ :=
      hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1
      (Lp.memLp v)).const_mul (C ^ 2)).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hψC x) 2) (sq_nonneg _)
  let M0 : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := fun v ↦ (hmem v).toLp (fun x ↦ ψ x * v x)
    map_add' := fun v w ↦ by
      apply Lp.ext
      filter_upwards [(hmem (v + w)).coeFn_toLp, (hmem v).coeFn_toLp, (hmem w).coeFn_toLp,
        Lp.coeFn_add ((hmem v).toLp _) ((hmem w).toLp _), Lp.coeFn_add v w] with x hvw hv hw hadd hsum
      rw [hvw, hadd, Pi.add_apply, hv, hw, hsum, Pi.add_apply, mul_add]
    map_smul' := fun c v ↦ by
      apply Lp.ext
      filter_upwards [(hmem (c • v)).coeFn_toLp, (hmem v).coeFn_toLp,
        Lp.coeFn_smul c ((hmem v).toLp _), Lp.coeFn_smul c v] with x hcv hv hsmul hcv'
      rw [hcv, RingHom.id_apply, hsmul, Pi.smul_apply, hv, hcv', Pi.smul_apply, smul_eq_mul]
      ring
  }
  have hbound (v : Lp ℂ 2 μ) : ‖M0 v‖ ≤ C * ‖v‖ := by
    have hsq : ‖M0 v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [lp_norm_sq_eq_integral μ (M0 v), mul_pow, lp_norm_sq_eq_integral μ v]
      rw [show ∫ x, ‖(M0 v : G → ℂ) x‖ ^ 2 ∂μ = ∫ x, ‖ψ x * v x‖ ^ 2 ∂μ from
        integral_congr_ae (((hmem v).coeFn_toLp).mono fun x hx ↦
          congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx)]
      calc
        ∫ x, ‖ψ x * v x‖ ^ 2 ∂μ ≤ ∫ x, C ^ 2 * ‖v x‖ ^ 2 ∂μ := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1
              (Lp.memLp v)).const_mul _)
            (ae_of_all _ fun x ↦ ?_)
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hψC x) 2) (sq_nonneg _)
        _ = C ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ := integral_const_mul _ _
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))
  refine ⟨M0.mkContinuous C hbound, ?_, ?_⟩
  · intro v
    simpa using hbound v
  · intro v
    simpa [M0] using (hmem v).coeFn_toLp

/-- Multiplication by the logarithmic bracket identifies a modulated Sobolev space with Haar `L²`. -/
private theorem modulatedSobolev_weightIsometry (t : ℝ) :
    ∃ W : ModulatedSobolev m μ t ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ f, (W f : G → ℂ) =ᵐ[μ] fun x ↦
        Complex.ofReal ((1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (t / 4)) * f x := by
  let α : G → ℝ := fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (t / 4)
  let ρ : G → ℝ := fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (t / 2)
  have hne (x : G) : ((m x).val : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (m x).ne_zero
  have hlog : Continuous fun x ↦ Real.log ((m x).val : ℝ) :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log hne)
  have hbase : Continuous fun x ↦ 1 + |Real.log ((m x).val : ℝ)| ^ 2 :=
    continuous_const.add (hlog.abs.pow 2)
  have hbase_pos (x : G) : 0 < 1 + |Real.log ((m x).val : ℝ)| ^ 2 := by positivity
  have hα : Continuous α := hbase.rpow_const fun x ↦ Or.inl (hbase_pos x).ne'
  have hρ : Continuous ρ := hbase.rpow_const fun x ↦ Or.inl (hbase_pos x).ne'
  have hα_pos (x : G) : 0 < α x := Real.rpow_pos_of_pos (hbase_pos x) _
  have hρ_pos (x : G) : 0 < ρ x := Real.rpow_pos_of_pos (hbase_pos x) _
  have hαsq (x : G) : α x ^ 2 = ρ x := by
    dsimp [α, ρ]
    rw [← Real.rpow_mul_natCast (hbase_pos x).le (t / 4) 2]
    congr 1
    ring
  let μt := sobolevMeasure μ (modulatedSobolevWeight m) t
  have hdens : Measurable fun x ↦ ENNReal.ofReal (ρ x) :=
    (ENNReal.continuous_ofReal.comp hρ).measurable
  have hμt_ac : μt ≪ μ := withDensity_absolutelyContinuous _ _
  have hμ_ac : μ ≪ μt :=
    withDensity_absolutelyContinuous' hdens.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hρ_pos x)).ne')
  have hmem (f : ModulatedSobolev m μ t) : MemLp (fun x ↦ (α x : ℂ) * f x) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (α x : ℂ) * f x) μ :=
      (Complex.continuous_ofReal.comp hα).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).mono_ac hμ_ac)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine ((modulatedSobolev_norm m μ t f).1).congr (ae_of_all _ fun x ↦ ?_)
    dsimp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα_pos x).le, mul_pow,
      hαsq x, mul_comm]
  let M0 : ModulatedSobolev m μ t →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := fun f ↦ (hmem f).toLp (fun x ↦ (α x : ℂ) * f x)
    map_add' := fun f g ↦ by
      apply Lp.ext
      filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
        Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
        hμ_ac.ae_eq (ModulatedSobolev.coeFn_add f g)] with x hfg hf hg hadd hsum
      rw [hfg, hadd, Pi.add_apply, hf, hg, hsum, Pi.add_apply, mul_add]
    map_smul' := fun c f ↦ by
      apply Lp.ext
      filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
        Lp.coeFn_smul c ((hmem f).toLp _), hμ_ac.ae_eq (ModulatedSobolev.coeFn_smul c f)]
        with x hcf hf hsmul hcx
      rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, hcx, Pi.smul_apply, smul_eq_mul]
      ring
  }
  have hnorm (f : ModulatedSobolev m μ t) : ‖M0 f‖ = ‖f‖ := by
    have hsq : ‖M0 f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral μ (M0 f), (modulatedSobolev_norm m μ t f).2,
        Real.sq_sqrt (integral_nonneg fun x ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hbase_pos x).le _))]
      simp only [M0, LinearMap.coe_mk, AddHom.coe_mk]
      apply integral_congr_ae
      filter_upwards [(hmem f).coeFn_toLp] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα_pos x).le,
        mul_pow, hαsq x, mul_comm]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hsurj : Function.Surjective M0 := by
    intro g
    let u : G → ℂ := fun x ↦ (α x)⁻¹ * g x
    have hu_meas : AEStronglyMeasurable u μ :=
      (Complex.continuous_ofReal.comp (hα.inv₀ fun x ↦ (hα_pos x).ne')).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g)
    have hu_int : Integrable (fun x ↦ ‖u x‖ ^ 2) μt := by
      have hμt_eq : μt = μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl
      rw [hμt_eq, integrable_withDensity_iff hdens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1
        (Lp.memLp g)).congr (ae_of_all _ fun x ↦ ?_)
      change ‖(g : G → ℂ) x‖ ^ 2 = ‖u x‖ ^ 2 * (ENNReal.ofReal (ρ x)).toReal
      rw [ENNReal.toReal_ofReal (hρ_pos x).le]
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (hα_pos x).le), mul_pow, ← hαsq x]
      field_simp [(hα_pos x).ne']
    have hu_mem : MemLp u 2 μt :=
      (memLp_two_iff_integrable_sq_norm (hu_meas.mono_ac hμt_ac)).2 hu_int
    refine ⟨hu_mem.toLp u, ?_⟩
    apply Lp.ext
    simp only [M0, LinearMap.coe_mk, AddHom.coe_mk]
    filter_upwards [(hmem (hu_mem.toLp u)).coeFn_toLp, hμ_ac.ae_eq hu_mem.coeFn_toLp]
      with x hW hu
    rw [hW]
    change (α x : ℂ) * (hu_mem.toLp u) x = g x
    rw [hu]
    dsimp [u]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hα_pos x).ne',
      Complex.ofReal_one, one_mul]
  let Wlin : ModulatedSobolev m μ t →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearMap := M0, norm_map' := hnorm }
  refine ⟨LinearIsometryEquiv.ofSurjective Wlin hsurj, fun f ↦ ?_⟩
  simpa [LinearIsometryEquiv.coe_ofSurjective, Wlin, M0, LinearMap.coe_mk, AddHom.coe_mk, α] using
    (hmem f).coeFn_toLp

/-- Left translation is a jointly continuous representation on a modulated Sobolev space. -/
private theorem modulatedSobolev_leftTranslation (t : ℝ) :
    ∃ L : G →* (ModulatedSobolev m μ t →L[ℂ] ModulatedSobolev m μ t),
      Continuous (fun p : G × ModulatedSobolev m μ t ↦ L p.1 p.2) ∧
      ∀ g f, (L g f : G → ℂ) =ᵐ[μ] fun x ↦ f (g⁻¹ * x) := by
  obtain ⟨W, hW⟩ := modulatedSobolev_weightIsometry m μ t
  let E := ModulatedSobolev m μ t
  let logm (x : G) : ℝ := Real.log ((m x).val : ℝ)
  let α (x : G) : ℝ := (1 + |logm x| ^ 2) ^ (t / 4)
  let Cg (g : G) : ℝ := (2 * (1 + logm g ^ 2)) ^ |t / 4|
  have hne (x : G) : ((m x).val : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (m x).ne_zero
  have hα_pos (x : G) : 0 < α x := by
    dsimp [α, logm]; exact Real.rpow_pos_of_pos (by positivity) _
  have hCg_nonneg (g : G) : 0 ≤ Cg g := by
    dsimp [Cg]; exact Real.rpow_nonneg (by positivity) _
  have hlog_add (x y : G) : logm (x * y) = logm x + logm y := by
    dsimp [logm]
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul (hne x) (hne y)]
  have hlog_inv (x : G) : logm x⁻¹ = -logm x := by
    dsimp [logm]
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
  have hψ_le (g x : G) : |α x / α (g⁻¹ * x)| ≤ Cg g := by
    have hden : 0 < α (g⁻¹ * x) := hα_pos _
    rw [abs_of_nonneg (div_nonneg (hα_pos x).le hden.le), div_le_iff₀ hden]
    have hlogφ : logm (g⁻¹ * x) = logm x - logm g := by rw [hlog_add, hlog_inv]; ring
    have hineq := one_add_sq_add_rpow_le (t / 4) (logm g) (logm x - logm g)
    have hshift : (logm x - logm g) + logm g = logm x := by ring
    rw [hshift] at hineq
    dsimp [α, Cg]
    rw [hlogφ]
    exact hineq
  have hα_cont : Continuous α := by
    dsimp [α, logm]
    have hlogc : Continuous fun x ↦ Real.log ((m x).val : ℝ) :=
      ((NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log hne)
    exact (continuous_const.add (hlogc.abs.pow 2)).rpow_const fun x ↦ Or.inl
      (ne_of_gt (by positivity : 0 < 1 + |Real.log ((m x).val : ℝ)| ^ 2))
  have hψ (g : G) : Continuous fun x ↦ (α x / α (g⁻¹ * x) : ℂ) := by
    have hnum : Continuous fun x ↦ (α x : ℂ) := Complex.continuous_ofReal.comp hα_cont
    exact hnum.div (hnum.comp (continuous_const.mul continuous_id))
      fun x ↦ Complex.ofReal_ne_zero.mpr (hα_pos (g⁻¹ * x)).ne'
  have hM (g : G) :
      ∃ Mop : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
        (∀ v, ‖Mop v‖ ≤ Cg g * ‖v‖) ∧
          ∀ v, (Mop v : G → ℂ) =ᵐ[μ] fun x ↦ (α x / α (g⁻¹ * x) : ℂ) * v x :=
    lp_mulCLM μ (hψ g) (hCg_nonneg g) fun x ↦ by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        ← abs_div]
      exact hψ_le g x
  let M (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Classical.choose (hM g)
  have hMspec (g : G) := Classical.choose_spec (hM g)
  let Tg (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : G ↦ g⁻¹ * x)
      (measurePreserving_mul_left μ g⁻¹)).toContinuousLinearMap
  let Lraw (g : G) : E →L[ℂ] E :=
    (W.symm.toLinearIsometry.toContinuousLinearMap).comp
      ((M g).comp ((Tg g).comp W.toLinearIsometry.toContinuousLinearMap))
  have hWL (g : G) (f : E) : W (Lraw g f) = M g (Tg g (W f)) :=
    W.apply_symm_apply _
  have hLae (g : G) (f : E) : (Lraw g f : G → ℂ) =ᵐ[μ] fun x ↦ f (g⁻¹ * x) := by
    have hMcoe : (W (Lraw g f) : G → ℂ) =ᵐ[μ]
        fun x ↦ (α x / α (g⁻¹ * x) : ℂ) * Tg g (W f) x := by
      rw [hWL g f]
      exact (hMspec g).2 _
    have hTcoe : (Tg g (W f) : G → ℂ) =ᵐ[μ] fun x ↦ W f (g⁻¹ * x) := by
      have hEq : Tg g (W f) =
          Lp.compMeasurePreserving (fun x : G ↦ g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹) (W f) :=
        rfl
      rw [hEq]
      filter_upwards [Lp.coeFn_compMeasurePreserving (W f) (measurePreserving_mul_left μ g⁻¹)]
        with x hx
      simpa [Function.comp_apply] using hx
    have hcomp : (fun x ↦ W f (g⁻¹ * x)) =ᵐ[μ]
        fun x ↦ Complex.ofReal ((1 + |Real.log ((m (g⁻¹ * x)).val : ℝ)| ^ 2) ^ (t / 4)) *
          f (g⁻¹ * x) :=
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (hW f)
    filter_upwards [hW (Lraw g f), hMcoe, hTcoe, hcomp] with x h1 h2 h3 h4
    have hcancel : (α x : ℂ) * Lraw g f x = (α x : ℂ) * f (g⁻¹ * x) := by
      have h1' : W (Lraw g f) x = (α x : ℂ) * Lraw g f x := by
        simpa [α, logm] using h1
      rw [← h1', h2, h3, h4]
      simp only [α, logm]
      rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hα_pos (g⁻¹ * x)).ne')]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hα_pos x).ne') hcancel
  have hμt : sobolevMeasure μ (modulatedSobolevWeight m) t ≪ μ :=
    withDensity_absolutelyContinuous _ _
  let Lhom : G →* (E →L[ℂ] E) :=
    { toFun := Lraw
      map_one' := by
        refine ContinuousLinearMap.ext fun f ↦ ModulatedSobolev.ext_ae ?_
        apply hμt.ae_eq
        filter_upwards [hLae 1 f] with x hx
        rw [hx]
        simp
      map_mul' := fun g h ↦ by
        refine ContinuousLinearMap.ext fun f ↦ ModulatedSobolev.ext_ae ?_
        apply hμt.ae_eq
        filter_upwards [hLae (g * h) f, hLae g (Lraw h f),
          (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (hLae h f)]
          with x h1 h2 h3
        rw [Function.comp_apply] at h3
        rw [h1, mul_apply_eq_comp, h2, h3, mul_inv_rev, mul_assoc]
        simp [Function.comp_apply] }
  have hLbound (g : G) (f : E) : ‖Lhom g f‖ ≤ Cg g * ‖f‖ := by
    change ‖Lraw g f‖ ≤ Cg g * ‖f‖
    rw [← W.norm_map (Lraw g f), hWL g f]
    calc
      ‖M g (Tg g (W f))‖ ≤ Cg g * ‖Tg g (W f)‖ := (hMspec g).1 _
      _ = Cg g * ‖W f‖ := by
        simp [Tg]
      _ = Cg g * ‖f‖ := by rw [W.norm_map]
  have hCg_cont : Continuous Cg := by
    have hlogc : Continuous logm := by
      dsimp [logm]
      exact ((NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log hne)
    exact (continuous_const.mul (continuous_const.add (hlogc.pow 2))).rpow_const
      fun g ↦ Or.inl (ne_of_gt (mul_pos two_pos (by positivity : 0 < 1 + logm g ^ 2)))
  have hTg_cont (v : Lp ℂ 2 μ) : Continuous fun g ↦ Tg g v := by
    have hg : Continuous fun g : G ↦ ContinuousMap.mulLeft (X := G) g⁻¹ :=
      (ContinuousMap.curry
        ⟨fun q : G × G ↦ q.1⁻¹ * q.2, continuous_fst.inv.mul continuous_snd⟩).continuous
    convert continuous_const.compMeasurePreservingLp (f := fun _ : G ↦ v) hg
      (fun g ↦ measurePreserving_mul_left μ g⁻¹) (by simp : (2 : ℝ≥0∞) ≠ ∞) using 1
    ext g
    rfl
  have hstrong (f : E) : Continuous fun g ↦ Lhom g f := by
    rw [continuous_iff_continuousAt]
    intro g0
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    let v : Lp ℂ 2 μ := W f
    let w : Lp ℂ 2 μ := Tg g0 v
    have hsq (g : G) : ‖M g w - M g0 w‖ ^ 2 =
        ∫ x, ‖((α x / α (g⁻¹ * x) : ℂ) - (α x / α (g0⁻¹ * x) : ℂ)) * w x‖ ^ 2 ∂μ := by
      rw [lp_norm_sq_eq_integral μ (M g w - M g0 w)]
      apply integral_congr_ae
      filter_upwards [(hMspec g).2 w, (hMspec g0).2 w, Lp.coeFn_sub (M g w) (M g0 w)]
        with x hg hg0 hsub
      rw [hsub, Pi.sub_apply, hg, hg0, ← sub_mul]
    have hpoint (x : G) : Continuous fun g ↦ (α x / α (g⁻¹ * x) : ℂ) := by
      have hden : Continuous fun g : G ↦ (α (g⁻¹ * x) : ℂ) :=
        (Complex.continuous_ofReal.comp hα_cont).comp
          (continuous_inv.mul (continuous_const : Continuous fun _ : G ↦ x))
      exact continuous_const.div hden fun g ↦
        Complex.ofReal_ne_zero.mpr (hα_pos (g⁻¹ * x)).ne'
    have hsq_tendsto : Tendsto (fun g ↦ ∫ x,
        ‖((α x / α (g⁻¹ * x) : ℂ) - (α x / α (g0⁻¹ * x) : ℂ)) * w x‖ ^ 2 ∂μ)
        (𝓝 g0) (𝓝 0) := by
      let Cmax := Cg g0 + 1
      have hCev : ∀ᶠ g in 𝓝 g0, Cg g ≤ Cmax := by
        have hlt : Cg g0 < Cmax := by dsimp [Cmax]; linarith
        exact ((hCg_cont.tendsto g0).eventually (Iio_mem_nhds hlt)).mono fun g hg ↦ hg.le
      suffices Tendsto (fun g ↦ ∫ x,
          ‖((α x / α (g⁻¹ * x) : ℂ) - (α x / α (g0⁻¹ * x) : ℂ)) * w x‖ ^ 2 ∂μ) (𝓝 g0)
          (𝓝 (∫ _ : G, (0 : ℝ) ∂μ)) by simpa [integral_zero] using this
      apply tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (2 * Cmax) ^ 2 * ‖(w : G → ℂ) x‖ ^ 2)
      · filter_upwards with g
        have hF : AEStronglyMeasurable
            (fun x ↦ ((α x / α (g⁻¹ * x) : ℂ) - (α x / α (g0⁻¹ * x) : ℂ)) * w x) μ :=
          ((hψ g).sub (hψ g0)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)
        exact (continuous_pow 2).comp_aestronglyMeasurable hF.norm
      · filter_upwards [hCev] with g hg
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖(α x / α (g⁻¹ * x) : ℂ) - (α x / α (g0⁻¹ * x) : ℂ)‖ ≤ 2 * Cmax := by
          have h1 : ‖(α x / α (g⁻¹ * x) : ℂ)‖ ≤ Cg g := by
            rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, ← abs_div]
            exact hψ_le g x
          have h2b : ‖(α x / α (g0⁻¹ * x) : ℂ)‖ ≤ Cg g0 := by
            rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, ← abs_div]
            exact hψ_le g0 x
          have h0 : Cg g0 ≤ Cmax := by dsimp [Cmax]; linarith
          calc
            _ ≤ ‖(α x / α (g⁻¹ * x) : ℂ)‖ + ‖(α x / α (g0⁻¹ * x) : ℂ)‖ := norm_sub_le _ _
            _ ≤ Cg g + Cg g0 := add_le_add h1 h2b
            _ ≤ Cmax + Cmax := add_le_add hg h0
            _ = 2 * Cmax := by ring
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)
      · exact (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1
          (Lp.memLp w)).const_mul ((2 * Cmax) ^ 2))
      · refine ae_of_all _ fun x ↦ ?_
        have h0 : Tendsto (fun g ↦ (α x / α (g⁻¹ * x) : ℂ) - (α x / α (g0⁻¹ * x) : ℂ))
            (𝓝 g0) (𝓝 0) := by
          have hconst : Tendsto (fun _ : G ↦ (α x / α (g0⁻¹ * x) : ℂ)) (𝓝 g0)
              (𝓝 ((α x / α (g0⁻¹ * x) : ℂ))) := tendsto_const_nhds
          have := ((hpoint x).tendsto g0).sub hconst
          simpa using this
        have hmul0 := h0.mul (tendsto_const_nhds (x := (w : G → ℂ) x))
        simp only [zero_mul] at hmul0
        have hn := (continuous_norm.tendsto (0 : ℂ)).comp hmul0
        simp only [norm_zero] at hn
        simpa [Function.comp_def, pow_two, mul_zero] using
          ((continuous_pow 2).tendsto (0 : ℝ)).comp hn
    have hmul : Tendsto (fun g ↦ ‖M g w - M g0 w‖) (𝓝 g0) (𝓝 0) := by
      have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq_tendsto
      simp only [Real.sqrt_zero] at hs
      refine hs.congr fun g ↦ ?_
      simp only [Function.comp_apply]
      rw [← hsq g, Real.sqrt_sq (norm_nonneg _)]
    have hfirst : Tendsto (fun g ↦ ‖M g (Tg g v - w)‖) (𝓝 g0) (𝓝 0) := by
      have hT : Tendsto (fun g ↦ Tg g v) (𝓝 g0) (𝓝 w) := by
        simpa [w] using (hTg_cont v).tendsto g0
      have hdiff : Tendsto (fun g ↦ ‖Tg g v - w‖) (𝓝 g0) (𝓝 0) := by
        have hconst : Tendsto (fun _ : G ↦ w) (𝓝 g0) (𝓝 w) := tendsto_const_nhds
        have hsub := (hT.sub hconst).norm
        simpa using hsub
      have hprod : Tendsto (fun g ↦ Cg g * ‖Tg g v - w‖) (𝓝 g0) (𝓝 0) := by
        have := (hCg_cont.tendsto g0).mul hdiff
        simpa using this
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ (hMspec g).1 _) hprod
    have hadd := hfirst.add hmul
    simp only [zero_add] at hadd
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hadd
    · intro g
      have hnorm : ‖Lhom g f - Lhom g0 f‖ = ‖M g (Tg g v) - M g0 w‖ := by
        change ‖Lraw g f - Lraw g0 f‖ = _
        rw [← W.norm_map (Lraw g f - Lraw g0 f), map_sub, hWL g f, hWL g0 f]
      rw [hnorm]
      have hsplit : M g (Tg g v) - M g0 w =
          M g (Tg g v - w) + (M g w - M g0 w) := by
        rw [map_sub, sub_add_sub_cancel]
      rw [hsplit]
      exact norm_add_le _ _
  have hjoint : Continuous (fun p : G × E ↦ Lhom p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g0, f0⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hconstF : Tendsto (fun _ : G × E ↦ f0) (𝓝 (g0, f0)) (𝓝 f0) := tendsto_const_nhds
    have hconstL : Tendsto (fun _ : G ↦ Lhom g0 f0) (𝓝 g0) (𝓝 (Lhom g0 f0)) :=
      tendsto_const_nhds
    have hupper : Tendsto
        (fun p : G × E ↦ Cg p.1 * ‖p.2 - f0‖ + ‖Lhom p.1 f0 - Lhom g0 f0‖)
        (𝓝 (g0, f0)) (𝓝 0) := by
      have h1 : Tendsto (fun p : G × E ↦ Cg p.1) (𝓝 (g0, f0)) (𝓝 (Cg g0)) :=
        hCg_cont.continuousAt.comp continuousAt_fst
      have hsub0 := continuousAt_snd.sub hconstF
      simp only [ContinuousAt] at hsub0
      have heq : (fun p : G × E ↦ p.2 - f0) = Prod.snd - fun _ : G × E ↦ f0 := rfl
      have hsub : Tendsto (fun p : G × E ↦ p.2 - f0) (𝓝 (g0, f0)) (𝓝 0) := by
        simpa [heq] using hsub0
      have h2 := (continuous_norm.tendsto (0 : E)).comp hsub
      simp only [norm_zero] at h2
      have hprod := h1.mul h2
      simp only [mul_zero] at hprod
      have h3 : Tendsto (fun g ↦ ‖Lhom g f0 - Lhom g0 f0‖) (𝓝 g0) (𝓝 0) := by
        simpa using (((hstrong f0).tendsto g0).sub hconstL).norm
      have hfst : Tendsto (fun p : G × E ↦ p.1) (𝓝 (g0, f0)) (𝓝 g0) :=
        continuous_fst.continuousAt
      have hrest := h3.comp hfst
      have hsum := hprod.add hrest
      simpa using hsum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hupper
    · intro p
      have hsum : Lhom p.1 p.2 - Lhom g0 f0 =
          Lhom p.1 (p.2 - f0) + (Lhom p.1 f0 - Lhom g0 f0) := by
        rw [map_sub, sub_add_sub_cancel]
      rw [hsum]
      exact (norm_add_le _ _).trans (add_le_add (hLbound p.1 (p.2 - f0)) le_rfl)
  exact ⟨Lhom, hjoint, hLae⟩

/-- Paper: Proposition 10.1.2.5, p. 554. The dual isometry intertwines the transpose
of left translation with right translation. Both translations are jointly continuous.
The transpose is precomposition as in (7.3.3.3). -/
theorem modulatedSobolev_dual_equivariant (hm : IsModulation m)
    (hsurj : Function.Surjective m) {s : ℝ} (hs : 0 ≤ s) :
    let E := ModulatedSobolev m μ s
    let F := ModulatedSobolev m μ (-s)
    let T := Classical.choose (modulatedSobolev_dual m μ hm hsurj hs).exists
    ∃ (L : G →* (E →L[ℂ] E)) (R : G →* (F →L[ℂ] F)),
      Continuous (fun p : G × E ↦ L p.1 p.2) ∧
      Continuous (fun p : G × F ↦ R p.1 p.2) ∧
      (∀ g f, (L g f : G → ℂ) =ᵐ[μ] fun x ↦ f (g⁻¹ * x)) ∧
      (∀ g u, (R g u : G → ℂ) =ᵐ[μ] fun x ↦ u (x * g)) ∧
      ∀ g Λ, T (Λ.comp (L g)) = R g (T Λ) := by
  intro E F T
  have hrep := Classical.choose_spec (modulatedSobolev_dual m μ hm hsurj hs).exists
  obtain ⟨L, hLcont, hLae⟩ := modulatedSobolev_leftTranslation m μ s
  obtain ⟨Lneg, hLnegcont, hLnegae⟩ := modulatedSobolev_leftTranslation m μ (-s)
  have hμF : sobolevMeasure μ (modulatedSobolevWeight m) (-s) ≪ μ :=
    withDensity_absolutelyContinuous _ _
  have hcomm (a b : G) (u : F) : Lneg a (Lneg b u) = Lneg b (Lneg a u) := by
    apply ModulatedSobolev.ext_ae
    apply hμF.ae_eq
    filter_upwards [hLnegae a (Lneg b u),
      (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp (hLnegae b u),
      hLnegae b (Lneg a u),
      (measurePreserving_mul_left μ b⁻¹).quasiMeasurePreserving.ae_eq_comp (hLnegae a u)]
      with x h1 h2 h3 h4
    rw [Function.comp_apply] at h2 h4
    rw [h1, h2, h3, h4]
    simp [mul_assoc, mul_left_comm, mul_comm]
  let R : G →* (F →L[ℂ] F) :=
    { toFun := fun g ↦ Lneg g⁻¹
      map_one' := by simp
      map_mul' := fun g h ↦ by
        refine ContinuousLinearMap.ext fun u ↦ ModulatedSobolev.ext_ae ?_
        apply hμF.ae_eq
        have hfun : (Lneg (g * h)⁻¹ u : G → ℂ) =
            ((Lneg g⁻¹ * Lneg h⁻¹) u : G → ℂ) := by
          apply congrArg (fun v : F ↦ (v : G → ℂ))
          rw [mul_inv_rev, Lneg.map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
          exact hcomm h⁻¹ g⁻¹ u
        exact EventuallyEq.of_eq hfun }
  have hRcont : Continuous (fun p : G × F ↦ R p.1 p.2) :=
    hLnegcont.comp (continuous_fst.inv.prodMk continuous_snd)
  have hRae (g : G) (u : F) : (R g u : G → ℂ) =ᵐ[μ] fun x ↦ u (x * g) := by
    have hcoe : (R g u : G → ℂ) = (Lneg g⁻¹ u : G → ℂ) := rfl
    filter_upwards [hLnegae g⁻¹ u] with x hx
    rw [hcoe, hx, inv_inv, mul_comm]
  refine ⟨L, R, hLcont, hRcont, hLae, hRae, ?_⟩
  intro g Λ
  have hpair (f : E) : Integrable (fun x ↦ f x * (R g (T Λ)) x) μ ∧
      Λ (L g f) = ∫ x, f x * (R g (T Λ)) x ∂μ := by
    have hint := (hrep Λ (L g f)).1
    have hint1 : Integrable (fun x ↦ f (g⁻¹ * x) * (T Λ) x) μ :=
      hint.congr (by filter_upwards [hLae g f] with x hx; rw [hx])
    have hint2 : Integrable (fun y ↦ f y * (T Λ) (g * y)) μ := by
      simpa [inv_mul_cancel_left, mul_comm] using hint1.comp_mul_left g
    have hint3 : Integrable (fun y ↦ f y * (R g (T Λ)) y) μ :=
      hint2.congr (by
        filter_upwards [hRae g (T Λ)] with y hy
        rw [mul_comm g y, ← hy])
    refine ⟨hint3, ?_⟩
    calc
      Λ (L g f) = ∫ x, (L g f) x * (T Λ) x ∂μ := (hrep Λ (L g f)).2
      _ = ∫ x, f (g⁻¹ * x) * (T Λ) x ∂μ :=
        integral_congr_ae (by filter_upwards [hLae g f] with x hx; rw [hx])
      _ = ∫ y, f y * (T Λ) (g * y) ∂μ := by
        simpa [inv_mul_cancel_left] using
          (integral_mul_left_eq_self (fun x ↦ f (g⁻¹ * x) * (T Λ) x) g).symm
      _ = ∫ y, f y * (R g (T Λ)) y ∂μ :=
        integral_congr_ae (by
          filter_upwards [hRae g (T Λ)] with y hy
          rw [mul_comm g y, ← hy])
  let Λ' := Λ.comp (L g)
  let u := R g (T Λ)
  have hint_eq (f : E) : ∫ x, f x * (T Λ') x ∂μ = ∫ x, f x * u x ∂μ := by
    rw [← (hrep Λ' f).2, ContinuousLinearMap.comp_apply, (hpair f).2]
  let w := u - T Λ'
  have hw (f : E) : ∫ x, f x * w x ∂μ = 0 := by
    have hsubf : (fun x ↦ f x * w x) =ᵐ[μ]
        (fun x ↦ f x * u x) - fun x ↦ f x * (T Λ') x := by
      have hμ_le_F : μ ≪ sobolevMeasure μ (modulatedSobolevWeight m) (-s) := by
        have hwC : Continuous (modulatedSobolevWeight m) :=
          (modulatedSobolevWeight_subadditive m).1
        have hρ : Continuous fun x ↦
            (1 + (modulatedSobolevWeight m x : ℝ) ^ 2) ^ ((-s) / 2) :=
          (continuous_const.add ((NNReal.continuous_coe.comp hwC).pow 2)).rpow_const
            fun x ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))
        exact withDensity_absolutelyContinuous' (ENNReal.continuous_ofReal.comp hρ).aemeasurable
          (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr
            (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) _)).ne')
      filter_upwards [hμ_le_F.ae_eq (ModulatedSobolev.coeFn_sub u (T Λ'))] with x hx
      rw [show w = u - T Λ' from rfl, hx]
      simp [Pi.sub_apply, mul_sub]
    have hpi : ((fun x ↦ f x * u x) - fun x ↦ f x * (T Λ') x) =
        fun x ↦ f x * u x - f x * (T Λ') x := rfl
    rw [integral_congr_ae hsubf, hpi, integral_sub (hpair f).1 (hrep Λ' f).1, hint_eq f,
      sub_self]
  let Λw : StrongDual ℂ E := T.symm w
  have hΛw : Λw = 0 := by
    ext f
    rw [zero_apply, (hrep Λw f).2,
      LinearIsometryEquiv.apply_symm_apply, hw f]
  have hw0 : w = 0 := by
    calc
      w = T Λw := (LinearIsometryEquiv.apply_symm_apply T w).symm
      _ = T 0 := by rw [hΛw]
      _ = 0 := map_zero T
  have hu : u = T Λ' := by simpa [w, sub_eq_zero] using hw0
  simpa [Λ', u] using hu.symm

/-- Paper: Proposition 10.1.2.5, p. 554. A unitary module character times a natural
power of the logarithm lies in degree −s exactly when the power is less than (s−1)/2. -/
theorem modulatedSobolev_logPower_mem_iff (_hm : IsModulation m) (_hsurj : Function.Surjective m)
    {s : ℝ} (_hs : 1 < s) (t : ℝ) (k : ℕ) :
    MemLp (fun x ↦
      Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m x).val : ℝ) : ℂ)) *
        (Real.log ((m x).val : ℝ) : ℂ) ^ k) 2
      (sobolevMeasure μ (modulatedSobolevWeight m) (-s)) ↔ (k : ℝ) < (s - 1) / 2 := by
  have hne (x : G) : (((m x).val : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (m x).ne_zero
  have hL : Continuous fun x ↦ Real.log ((m x).val : ℝ) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log hne
  have hg : Continuous fun x ↦
      Complex.exp (Complex.I * (t : ℂ) * (Real.log ((m x).val : ℝ) : ℂ)) *
        (Real.log ((m x).val : ℝ) : ℂ) ^ k := by
    have := Complex.continuous_ofReal.comp hL
    fun_prop
  have hρ : Continuous fun x ↦ (1 + (modulatedSobolevWeight m x : ℝ) ^ 2) ^ (-s / 2) :=
    (continuous_const.add ((NNReal.continuous_coe.comp
      (modulatedSobolevWeight_subadditive m).1).pow 2)).rpow_const
        fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  have hh : Continuous fun u : ℝ ↦ |u| ^ (2 * k) * (1 + |u| ^ 2) ^ (-s / 2) :=
    (continuous_abs.pow _).mul ((continuous_const.add (continuous_abs.pow 2)).rpow_const
      fun u ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable, sobolevMeasure,
    integrable_withDensity_iff (f := fun x ↦
        ENNReal.ofReal ((1 + (modulatedSobolevWeight m x : ℝ) ^ 2) ^ (-s / 2)))
      (ENNReal.continuous_ofReal.comp hρ).measurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_congr (ae_of_all _ fun x ↦ ?_)).trans
    ((integrable_comp_log_module_iff m μ _hm _hsurj hh).trans
      ((integrable_pow_mul_one_add_sq_rpow_iff k (by linarith)).trans ?_))
  · rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]
    have hw : ((modulatedSobolevWeight m x : ℝ≥0) : ℝ) = |Real.log ((m x).val : ℝ)| := rfl
    rw [hw]
    simp only [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simp [← pow_mul, mul_comm]
  · constructor <;> intro h <;> linarith

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- Haar measure is absolutely continuous with respect to the strictly positive
logarithmic Sobolev density. -/
private theorem modulatedSobolev_measure_ac (s : ℝ) :
    μ ≪ sobolevMeasure μ (modulatedSobolevWeight m) s := by
  have hPpos (x : G) : 0 < 1 + |Real.log ((m x).val : ℝ)| ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hP : Continuous fun x ↦ 1 + |Real.log ((m x).val : ℝ)| ^ 2 :=
    continuous_const.add ((continuous_log_modulation m).abs.pow 2)
  have hρ : Continuous fun x ↦ (1 + (modulatedSobolevWeight m x : ℝ) ^ 2) ^ (s / 2) :=
    hP.rpow_const fun x ↦ Or.inl (hPpos x).ne'
  exact withDensity_absolutelyContinuous' (ENNReal.continuous_ofReal.comp hρ).aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hPpos x) _)).ne')

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- Cauchy–Schwarz gives the L¹ bound as soon as the reciprocal density is integrable. -/
private theorem modulatedSobolev_integral_norm_le {s : ℝ}
    (hI : Integrable (fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)) μ)
    (f : ModulatedSobolev m μ s) :
    Integrable (f : G → ℂ) μ ∧
      (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2) ∂μ)
        * ‖f‖ := by
  have hPpos (x : G) : 0 < 1 + |Real.log ((m x).val : ℝ)| ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hP : Continuous fun x ↦ 1 + |Real.log ((m x).val : ℝ)| ^ 2 :=
    continuous_const.add ((continuous_log_modulation m).abs.pow 2)
  have hac₂ := modulatedSobolev_measure_ac m μ s
  set I := ∫ x, (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2) ∂μ
  obtain ⟨hfi, hfn⟩ := modulatedSobolev_norm m μ s f
  have hfm : AEStronglyMeasurable (f : G → ℂ) μ := (Lp.aestronglyMeasurable f).mono_ac hac₂
  set a : G → ℝ := fun x ↦
    ‖(f : G → ℂ) x‖ * (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (s / 4)
  set b : G → ℝ := fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 4)
  have hab (x : G) : a x * b x = ‖(f : G → ℂ) x‖ := by
    simp only [a, b]
    rw [mul_assoc, ← Real.rpow_add (hPpos x), show s / 4 + -s / 4 = 0 by ring,
      Real.rpow_zero, mul_one]
  have ha2 (x : G) : a x ^ 2 =
      ‖(f : G → ℂ) x‖ ^ 2 * (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (s / 2) := by
    simp only [a]
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hPpos x).le]
    norm_num; ring_nf
  have hb2 (x : G) : b x ^ 2 = (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2) := by
    simp only [b]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hPpos x).le]
    norm_num; ring_nf
  have hbc : Continuous b := hP.rpow_const fun x ↦ Or.inl (hPpos x).ne'
  have ham : MemLp a 2 μ :=
    (memLp_two_iff_integrable_sq (hfm.norm.mul
      (hP.rpow_const fun x ↦ Or.inl (hPpos x).ne').aestronglyMeasurable)).mpr
      (hfi.congr (ae_of_all _ fun x ↦ (ha2 x).symm))
  have hbm : MemLp b 2 μ :=
    (memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).mpr
      (hI.congr (ae_of_all _ fun x ↦ (hb2 x).symm))
  have hint : Integrable (fun x ↦ ‖(f : G → ℂ) x‖) μ :=
    (ham.integrable_mul hbm).congr (ae_of_all _ hab)
  refine ⟨(integrable_norm_iff hfm).mp hint, ?_⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hPpos x).le _))
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hPpos x).le _)
    (by rw [ENNReal.ofReal_ofNat]; exact ham) (by rw [ENNReal.ofReal_ofNat]; exact hbm)
  have e1 : ∫ x, a x * b x ∂μ = ∫ x, ‖(f : G → ℂ) x‖ ∂μ :=
    integral_congr_ae (ae_of_all _ hab)
  have e2 : ∫ x, a x ^ (2 : ℝ) ∂μ =
      ∫ x, ‖(f : G → ℂ) x‖ ^ 2 *
        (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (s / 2) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by beta_reduce; rw [Real.rpow_two, ha2])
  have e3 : ∫ x, b x ^ (2 : ℝ) ∂μ = I :=
    integral_congr_ae (ae_of_all _ fun x ↦ by beta_reduce; rw [Real.rpow_two, hb2])
  calc ∫ x, ‖(f : G → ℂ) x‖ ∂μ = ∫ x, a x * b x ∂μ := e1.symm
    _ ≤ (∫ x, a x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, b x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hH
    _ = Real.sqrt I * ‖f‖ := by
      rw [e2, e3, hfn, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_comm]

/-- Paper: Proposition 10.1.2.6, p. 555. Above degree one, each modulated Sobolev class
is absolutely integrable and the canonical inclusion into Haar L¹ is bounded. -/
theorem modulatedSobolev_toL1 (_hm : IsModulation m) (_hsurj : Function.Surjective m)
    {s : ℝ} (_hs : 1 < s) :
    ∃ (J : ModulatedSobolev m μ s →L[ℂ] Lp ℂ 1 μ) (C : ℝ),
      Function.Injective J ∧ 0 < C ∧ ‖J‖ ≤ C ∧
      ∀ f : ModulatedSobolev m μ s,
        Integrable (f : G → ℂ) μ ∧ (J f : G → ℂ) =ᵐ[μ] (f : G → ℂ) := by
  have hac₁ : sobolevMeasure μ (modulatedSobolevWeight m) s ≪ μ :=
    withDensity_absolutelyContinuous _ _
  have hac₂ := modulatedSobolev_measure_ac m μ s
  set I := ∫ x, (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2) ∂μ
  have hI : Integrable (fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)) μ :=
    (modulatedSobolev_reciprocal_integrable_iff m μ _hm _hsurj (by linarith)).mpr _hs
  have key (f : ModulatedSobolev m μ s) :
      Integrable (f : G → ℂ) μ ∧
        ∫ x, ‖(f : G → ℂ) x‖ ∂μ ≤ Real.sqrt I * ‖f‖ :=
    modulatedSobolev_integral_norm_le m μ hI f
  -- The inclusion as a linear map into L¹.
  let J₀ : ModulatedSobolev m μ s →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := fun f ↦ (key f).1.toL1 _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(key (f + g)).1.coeFn_toL1, (key f).1.coeFn_toL1,
          (key g).1.coeFn_toL1, Lp.coeFn_add ((key f).1.toL1 _) ((key g).1.toL1 _),
          hac₂.ae_le (ModulatedSobolev.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(key (c • f)).1.coeFn_toL1, (key f).1.coeFn_toL1,
          Lp.coeFn_smul c ((key f).1.toL1 _), hac₂.ae_le (ModulatedSobolev.coeFn_smul c f)]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
  have hJ₀ (f : ModulatedSobolev m μ s) : ‖J₀ f‖ ≤ Real.sqrt I * ‖f‖ := by
    change ‖(key f).1.toL1 _‖ ≤ _
    rw [L1.norm_of_fun_eq_integral_norm]
    exact (key f).2
  let J := J₀.mkContinuous (Real.sqrt I) hJ₀
  refine ⟨J, Real.sqrt I + 1, ?_, by positivity,
    (J₀.mkContinuous_norm_le (Real.sqrt_nonneg _) hJ₀).trans (by linarith),
    fun f ↦ ⟨(key f).1, (key f).1.coeFn_toL1⟩⟩
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h0 : ((key f).1.toL1 (f : G → ℂ) : G → ℂ) =ᵐ[μ] 0 := by
    have : (key f).1.toL1 (f : G → ℂ) = 0 := hf
    rw [this]
    exact Lp.coeFn_zero _ _ _
  have h1 : (f : G → ℂ) =ᵐ[sobolevMeasure μ (modulatedSobolevWeight m) s] 0 :=
    hac₁.ae_le ((key f).1.coeFn_toL1.symm.trans h0)
  exact Lp.ext (h1.trans (Lp.coeFn_zero _ _ _).symm)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [μ.IsHaarMeasure] in
/-- A reciprocal density restricted to a measurable set has L¹ norm equal
to its weighted L² norm squared. -/
private theorem modulatedSobolev_reciprocal_indicator (s : ℝ) {S : Set G}
    (hS : MeasurableSet S)
    (hI : IntegrableOn (fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)) S μ) :
    let q : G → ℝ := fun x ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)
    ∃ f : ModulatedSobolev m μ s,
      (f : G → ℂ) =ᵐ[μ] (S.indicator fun x ↦ (q x : ℂ)) ∧
        Integrable (f : G → ℂ) μ ∧
        (∫ x, ‖f x‖ ∂μ) = ∫ x in S, q x ∂μ ∧
        ‖f‖ = Real.sqrt (∫ x in S, q x ∂μ) := by
  dsimp only
  let P (x : G) := 1 + |Real.log ((m x).val : ℝ)| ^ 2
  let q (x : G) := P x ^ (-s / 2)
  let ρ (x : G) := P x ^ (s / 2)
  let μw := sobolevMeasure μ (modulatedSobolevWeight m) s
  let F : G → ℂ := S.indicator fun x ↦ (q x : ℂ)
  have hP (x : G) : 0 < P x := by dsimp [P]; positivity
  have hPc : Continuous P := continuous_const.add ((continuous_log_modulation m).abs.pow 2)
  have hqc : Continuous q := hPc.rpow_const fun x ↦ Or.inl (hP x).ne'
  have hρc : Continuous ρ := hPc.rpow_const fun x ↦ Or.inl (hP x).ne'
  have hqpos (x) : 0 < q x := Real.rpow_pos_of_pos (hP x) _
  have hρpos (x) : 0 < ρ x := Real.rpow_pos_of_pos (hP x) _
  have hρ : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
    (ENNReal.continuous_ofReal.comp hρc).measurable
  have hm : Measurable F := (Complex.continuous_ofReal.comp hqc).measurable.indicator hS
  have he (x : G) : ‖F x‖ = S.indicator q x := by
    by_cases hx : x ∈ S <;> simp [F, hx, abs_of_pos (hqpos x)]
  have hsq (x : G) : ‖F x‖ ^ 2 * ρ x = S.indicator q x := by
    rw [he]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, sq, mul_assoc]
      have hmul : q x * ρ x = 1 := by
        dsimp only [q, ρ]
        rw [← Real.rpow_add (hP x), show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero]
      rw [hmul, mul_one]
    · simp [indicator_of_notMem hx]
  have hIq : Integrable (S.indicator q) μ := hI.integrable_indicator hS
  have hF₂ : MemLp F 2 μw := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    change Integrable (fun x ↦ ‖F x‖ ^ 2) (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    apply (integrable_withDensity_iff hρ (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    refine hIq.congr (.of_forall fun x ↦ ?_)
    change S.indicator q x = ‖F x‖ ^ 2 * (ENNReal.ofReal (ρ x)).toReal
    rw [ENNReal.toReal_ofReal (hρpos x).le]
    exact (hsq x).symm
  let f : ModulatedSobolev m μ s := hF₂.toLp F
  have hrep : (f : G → ℂ) =ᵐ[μ] F := (modulatedSobolev_measure_ac m μ s).ae_eq hF₂.coeFn_toLp
  have hFn : Integrable (fun x ↦ ‖F x‖) μ := hIq.congr (.of_forall fun x ↦ (he x).symm)
  refine ⟨f, hrep, ((integrable_norm_iff hm.aestronglyMeasurable).mp hFn).congr hrep.symm, ?_, ?_⟩
  · rw [← integral_indicator hS]
    exact integral_congr_ae (hrep.mono fun x hx ↦ (congrArg norm hx).trans (he x))
  · rw [(modulatedSobolev_norm m μ s f).2, ← integral_indicator hS]
    congr 1
    apply integral_congr_ae
    exact hrep.mono fun x hx ↦ by
      change ‖f x‖ ^ 2 * ρ x = _
      rw [hx, hsq]

/-- Paper: Proposition 10.1.2.6, p. 555. For the chosen Haar measure the optimal L¹ bound
is the square root of the integral of the reciprocal density, attained by that density. -/
theorem modulatedSobolev_toL1_sharp (hm : IsModulation m) (hsurj : Function.Surjective m)
    {s : ℝ} (hs : 1 < s) :
    let q := fun x : G ↦ (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)
    let C := Real.sqrt (∫ x, q x ∂μ)
    (∀ f : ModulatedSobolev m μ s, (∫ x, ‖f x‖ ∂μ) ≤ C * ‖f‖) ∧
      ∃ f : ModulatedSobolev m μ s, (f : G → ℂ) =ᵐ[μ] (fun x ↦ (q x : ℂ)) ∧
        0 < ‖f‖ ∧ (∫ x, ‖f x‖ ∂μ) = C * ‖f‖ := by
  dsimp only
  let q (x : G) := (1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2)
  have hI : Integrable q μ :=
    (modulatedSobolev_reciprocal_integrable_iff m μ hm hsurj (by linarith)).2 hs
  refine ⟨fun f ↦ (modulatedSobolev_integral_norm_le m μ hI f).2, ?_⟩
  obtain ⟨f, hrep, _, hL, hW⟩ :=
    modulatedSobolev_reciprocal_indicator m μ s MeasurableSet.univ hI.integrableOn
  have hq (x : G) : 0 < q x := Real.rpow_pos_of_pos (by positivity) _
  have hqpos : 0 < ∫ x, q x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hq x).le) hI).2
    have he : Function.support q = univ :=
      eq_univ_of_forall fun x ↦ (hq x).ne'
    rw [he]
    exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hL' : (∫ x, ‖f x‖ ∂μ) = ∫ x, q x ∂μ := by simpa only [Measure.restrict_univ] using hL
  have hW' : ‖f‖ = Real.sqrt (∫ x, q x ∂μ) := by simpa only [Measure.restrict_univ] using hW
  refine ⟨f, by simpa only [indicator_univ] using hrep, ?_, ?_⟩
  · rw [hW']; exact Real.sqrt_pos.2 hqpos
  · rw [hL', hW', Real.mul_self_sqrt hqpos.le]

/-- Paper: Proposition 10.1.2.6, p. 555. In degrees from zero through one, truncations of
the reciprocal density to bounded log-module intervals violate every uniform L¹ bound. -/
theorem modulatedSobolev_toL1_unbounded (hm : IsModulation m) (hsurj : Function.Surjective m)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (C : ℝ) :
    ∃ (R : ℝ) (f : ModulatedSobolev m μ s), 0 < R ∧
      (f : G → ℂ) =ᵐ[μ] (fun x ↦ if |Real.log ((m x).val : ℝ)| ≤ R then
        (((1 + |Real.log ((m x).val : ℝ)| ^ 2) ^ (-s / 2) : ℝ) : ℂ) else 0) ∧
      Integrable (f : G → ℂ) μ ∧ C * ‖f‖ < ∫ x, ‖f x‖ ∂μ := by
  let ℓ (x : G) := Real.log ((m x).val : ℝ)
  let q (x : G) := (1 + |ℓ x| ^ 2) ^ (-s / 2)
  let S (n : ℕ) : Set G := {x | |ℓ x| ≤ (n : ℝ) + 1}
  have hℓ : Continuous ℓ := continuous_log_modulation m
  have hproper : IsProperMap ℓ := by
    let e : ℝ≥0ˣ ≃ₜ ℝ :=
      (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.symm.toHomeomorph
    have he : e ∘ m = ℓ := funext fun x ↦
      (Real.log_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (m x)))).symm
    exact he ▸ e.isProperMap.comp hm.1
  have hq : Continuous q := (continuous_const.add (hℓ.abs.pow 2)).rpow_const
    fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  have hq₀ (x : G) : 0 ≤ q x := Real.rpow_nonneg (by positivity) _
  have hc (n) : IsCompact (S n) := by
    have he : S n = ℓ ⁻¹' Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext x
      change |ℓ x| ≤ (n : ℝ) + 1 ↔ -((n : ℝ) + 1) ≤ ℓ x ∧ ℓ x ≤ (n : ℝ) + 1
      exact abs_le
    rw [he]
    exact hproper.isCompact_preimage isCompact_Icc
  have hS (n) : MeasurableSet (S n) := (hc n).isClosed.measurableSet
  have hi (n) : IntegrableOn q (S n) μ := hq.continuousOn.integrableOn_compact (hc n)
  have hbig : ∃ n, (max C 0) ^ 2 < ∫ x in S n, q x ∂μ := by
    by_contra! hb
    have hnI : ¬ Integrable q μ :=
      fun h ↦ not_lt_of_ge hs' ((modulatedSobolev_reciprocal_integrable_iff m μ hm hsurj hs).1 h)
    apply hnI
    refine ⟨hq.aestronglyMeasurable, (hasFiniteIntegral_iff_norm q).2 ?_⟩
    let r (n : ℕ) (x : G) := ENNReal.ofReal ((S n).indicator q x)
    have hr (n) : Measurable (r n) :=
      (ENNReal.continuous_ofReal.measurable.comp (hq.measurable.indicator (hS n)))
    have hmon : Monotone r := by
      intro n k hnk x
      refine ENNReal.ofReal_le_ofReal (indicator_le_indicator_of_subset ?_ (fun y ↦ hq₀ y) x)
      intro y hy
      change |ℓ y| ≤ (n : ℝ) + 1 at hy
      change |ℓ y| ≤ (k : ℝ) + 1
      have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
      linarith
    have hSup : (fun x ↦ ENNReal.ofReal ‖q x‖) = fun x ↦ ⨆ n, r n x := by
      funext x
      rw [Real.norm_of_nonneg (hq₀ x)]
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_ge |ℓ x|
        have hx : x ∈ S n := by
          change |ℓ x| ≤ (n : ℝ) + 1
          linarith
        exact le_iSup_of_le n (by simp [r, hx])
      · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
        exact indicator_le_self' (fun _ _ ↦ hq₀ _) _
    rw [hSup, lintegral_iSup hr hmon]
    refine (iSup_le fun n ↦ ?_).trans_lt
      (show ENNReal.ofReal ((max C 0) ^ 2) < ∞ from ENNReal.ofReal_lt_top)
    have hnn : 0 ≤ᵐ[μ] (S n).indicator q := .of_forall (indicator_nonneg fun x _ ↦ hq₀ x)
    have he : (∫⁻ x, r n x ∂μ) = ENNReal.ofReal (∫ x in S n, q x ∂μ) := by
      rw [← integral_indicator (hS n)]
      exact (ofReal_integral_eq_lintegral_ofReal ((hi n).integrable_indicator (hS n)) hnn).symm
    exact he ▸ ENNReal.ofReal_le_ofReal (hb n)
  obtain ⟨n, hn⟩ := hbig
  obtain ⟨f, hf, hint, hL, hW⟩ := modulatedSobolev_reciprocal_indicator m μ s (hS n) (hi n)
  refine ⟨(n : ℝ) + 1, f, by positivity, ?_, hint, ?_⟩
  · apply hf.mono
    intro x hx
    change f x = if |ℓ x| ≤ (n : ℝ) + 1 then (q x : ℂ) else 0
    rw [hx]
    by_cases h : x ∈ S n
    · rw [indicator_of_mem h, ite_eq_left (show |ℓ x| ≤ (n : ℝ) + 1 from h)]
    · rw [indicator_of_notMem h, ite_eq_right (show ¬ |ℓ x| ≤ (n : ℝ) + 1 from h)]
  have hle : max C 0 < Real.sqrt (∫ x in S n, q x ∂μ) :=
    (Real.lt_sqrt (le_max_right C 0)).2 hn
  have hpos : 0 < Real.sqrt (∫ x in S n, q x ∂μ) := (le_max_right C 0).trans_lt hle
  calc
    C * ‖f‖ = C * Real.sqrt (∫ x in S n, q x ∂μ) := congrArg (C * ·) hW
    _ < Real.sqrt (∫ x in S n, q x ∂μ) * Real.sqrt (∫ x in S n, q x ∂μ) :=
      mul_lt_mul_of_pos_right ((le_max_left C 0).trans_lt hle) hpos
    _ = ∫ x in S n, q x ∂μ := Real.mul_self_sqrt (integral_nonneg hq₀)
    _ = ∫ x, ‖f x‖ ∂μ := hL.symm

end Modulated

end RiemannMasullo
