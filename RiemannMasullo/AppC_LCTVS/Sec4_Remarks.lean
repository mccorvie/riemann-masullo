module

public import RiemannMasullo.AppC_LCTVS.Sec4
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Scalar integration and finite-mass restrictions of the Radon product -/

@[expose] public noncomputable section

namespace RiemannMasullo

open MeasureTheory Set
open scoped CompactlySupported ENNReal

section RadonProduct

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] (μ : PettisMeasure X) (ν : PettisMeasure Y)

attribute [local instance] pettisRadonProductMeasurableSpaceSec4

variable (ρ : Measure (X × Y)) (hρ : IsPettisRadonProduct μ.variation ν.variation ρ)

local notation "Z" => NullMeasurableSpace (X × Y) ρ
local notation "density" => (fun z : Z ↦ μ.polarDensity (Prod.fst z) * ν.polarDensity (Prod.snd z))

/-- Paper: Lemma C.4.4.1, p. 935. On L¹ of the completed Radon product of the
variations, integrate the scalar test against the product of the Borel polar densities. -/
def pettisRadonProductIntegral
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [BorelSpace X]
    [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] [BorelSpace Y]
    [μ.variation.Regular] [ν.variation.Regular] (_hρ : IsPettisRadonProduct μ.variation ν.variation ρ)
    (h : Lp ℂ 1 ρ.completion) : ℂ :=
  ∫ z, density z * h z ∂ρ.completion

/-- Paper: Lemma C.4.4.1, p. 935. On a measurable set of finite mass the product
of the polar densities defines a complex measure, extended by zero off the set. -/
def pettisRadonProductOn
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [BorelSpace X]
    [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] [BorelSpace Y]
    [μ.variation.Regular] [ν.variation.Regular] (_hρ : IsPettisRadonProduct μ.variation ν.variation ρ)
    (A : Set Z) (_hA : MeasurableSet A) (_hfin : ρ.completion A < ∞) : ComplexMeasure Z :=
  (ρ.completion.restrict A).withDensityᵥ density

section

private theorem measurable_pettisRadonProduct_polarDensity {W : Type*} [MeasurableSpace W]
    (m : PettisMeasure W) : Measurable m.polarDensity := by
  cases m with
  | positive m => exact measurable_const
  | complex m =>
    let : MeasurableSpace (ℝ × ℝ) := Prod.instMeasurableSpace
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
      ((SignedMeasure.measurable_rnDeriv m.re _).prodMk
        (SignedMeasure.measurable_rnDeriv m.im _))

end

private theorem measurable_pettisRadonProduct_density_prod :
    @Measurable (X × Y) ℂ Prod.instMeasurableSpace _
      (fun z : X × Y ↦ μ.polarDensity z.1 * ν.polarDensity z.2) :=
  Measurable.mul
    (Measurable.comp (measurable_pettisRadonProduct_polarDensity μ) (@measurable_fst X Y _ _))
    (Measurable.comp (measurable_pettisRadonProduct_polarDensity ν) (@measurable_snd X Y _ _))

private theorem measurable_pettisRadonProduct_density [BorelSpace X] [BorelSpace Y] :
    Measurable density := by
  have hd : Measurable (fun z : X × Y ↦ μ.polarDensity z.1 * ν.polarDensity z.2) :=
    (measurable_pettisRadonProduct_density_prod μ ν).mono
      (prod_le_borel_prod (α := X) (β := Y)) le_rfl
  exact fun _ hs ↦ (hd hs).nullMeasurableSet

variable [t2X : T2Space X] [lcX : LocallyCompactSpace X] [scX : SigmaCompactSpace X]
  [bX : BorelSpace X] [t2Y : T2Space Y] [lcY : LocallyCompactSpace Y]
  [scY : SigmaCompactSpace Y] [bY : BorelSpace Y] [regμ : μ.variation.Regular]
  [regν : ν.variation.Regular]

include t2X lcX scX bX t2Y lcY scY bY regμ regν hρ

/-- Paper: Lemma C.4.4.1, p. 935. The product of the polar densities has modulus
one almost everywhere for the completed Radon product. -/
theorem norm_pettisRadonProduct_density_ae :
    ∀ᵐ z ∂ρ.completion, ‖density z‖ = 1 := by
  change ∀ᵐ z ∂ρ, ‖density z‖ = 1
  apply ae_of_ae_trim (prod_le_borel_prod (α := X) (β := Y))
  rw [hρ.trim_eq_prod]
  let : MeasurableSpace (X × Y) := Prod.instMeasurableSpace
  have hd := measurable_pettisRadonProduct_density_prod μ ν
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hd.norm measurable_const)).2
  filter_upwards [μ.norm_polarDensity_ae] with x hx
  filter_upwards [ν.norm_polarDensity_ae] with y hy
  simp only [norm_mul, hx, hy, mul_one]

/-- Paper: Lemma C.4.4.1, p. 935. For every L¹ test, the density-weighted test
in the product integral is absolutely integrable. -/
theorem integrable_pettisRadonProduct_density_mul (h : Lp ℂ 1 ρ.completion) :
    Integrable (fun z : Z ↦ density z * h z) ρ.completion := by
  exact (L1.integrable_coeFn h).bdd_mul
    (measurable_pettisRadonProduct_density μ ν ρ).aestronglyMeasurable
    ((norm_pettisRadonProduct_density_ae μ ν ρ hρ).mono fun _ hz ↦ hz.le)

private theorem pettisRadonProductIntegral_of_integrable (g : X × Y → ℂ)
    (hg : Integrable g ρ)
    (hg_left : ∀ x, Integrable (fun y ↦ g (x, y)) ν.variation)
    (hg_right : ∀ y, Integrable (fun x ↦ g (x, y)) μ.variation) :
    ∃ hi : Integrable (fun z : Z ↦ g z) ρ.completion,
      pettisRadonProductIntegral μ ν ρ hρ (hi.toL1 (fun z : Z ↦ g z)) =
        μ.scalarIntegral (fun x ↦ ν.scalarIntegral (fun y ↦ g (x, y))) := by
  let f : Z → X × Y := fun z ↦ z
  have hf : Measurable f := fun _ hs ↦ hs.nullMeasurableSet
  have hpres : MeasurePreserving f ρ.completion ρ := by
    refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hf hs]
    rfl
  have hi : Integrable (fun z : Z ↦ g z) ρ.completion :=
    hpres.integrable_comp_of_integrable hg
  have hx (x : X) : PettisIntegrable ν (fun y ↦ g (x, y)) :=
    (pettisIntegral_complex_iff ν _ 0).2.1.mpr (hg_left x)
  have hy (y : Y) : PettisIntegrable μ (fun x ↦ g (x, y)) :=
    (pettisIntegral_complex_iff μ _ 0).2.1.mpr (hg_right y)
  obtain ⟨hw, _, _, _, hiter⟩ := pettisWeakIntegral_prod μ ν ρ hρ g
    ((pettisIntegral_complex_iff (.positive ρ) g 0).1.mpr hg) hx hy
  let φ : StrongDual ℂ ℂ := ContinuousLinearMap.id ℂ ℂ
  have heq := congrArg (fun a : PettisWeakCompletion ℂ ↦
    (show Module.Dual ℂ (StrongDual ℂ ℂ) from a) φ) hiter
  let weighted : X × Y → ℂ := fun z ↦ (μ.polarDensity z.1 * ν.polarDensity z.2) * g z
  change (∫ z, weighted z ∂ρ) =
    μ.scalarIntegral (fun x ↦ pettisIntegral ν (fun y ↦ g (x, y)) (hx x)) at heq
  have hscalar (x : X) :
      pettisIntegral ν (fun y ↦ g (x, y)) (hx x) = ν.scalarIntegral (fun y ↦ g (x, y)) :=
    ((pettisIntegral_complex_iff ν _ _).2.2.mp (hasPettisIntegral_pettisIntegral ν _ (hx x))).2
  have hw_integrable : Integrable weighted ρ := hw φ
  have hw_map : AEStronglyMeasurable weighted (ρ.completion.map f) :=
    hpres.map_eq.symm ▸ hw_integrable.aestronglyMeasurable
  refine ⟨hi, ?_⟩
  change (∫ z, density z * (hi.toL1 (fun z : Z ↦ g z)) z ∂ρ.completion) = _
  calc
    _ = ∫ z : Z, weighted (f z) ∂ρ.completion :=
      integral_congr_ae (hi.coeFn_toL1.mono fun z hz ↦ congrArg (density z * ·) hz)
    _ = ∫ z, weighted z ∂ρ := by
      simpa only [hpres.map_eq] using (integral_map hf.aemeasurable hw_map).symm
    _ = _ := by simpa only [hscalar] using heq

/-- Paper: Lemma C.4.4.1, p. 935. On an elementary tensor of compactly supported
continuous functions the product integral is the product of the two scalar integrals. -/
theorem pettisRadonProductIntegral_tensor (u : X →C_c ℂ) (v : Y →C_c ℂ) :
    let h := fun z : Z ↦ u z.1 * v z.2
    ∃ hi : Integrable h ρ.completion, pettisRadonProductIntegral μ ν ρ hρ (hi.toL1 h) =
      μ.scalarIntegral u * ν.scalarIntegral v := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let : ρ.Regular := hρ.1
  let g : X × Y → ℂ := fun z ↦ u z.1 * v z.2
  have hg_support : HasCompactSupport g := by
    refine HasCompactSupport.intro (IsCompact.prod u.hasCompactSupport v.hasCompactSupport) ?_
    intro z hz
    by_cases hx : z.1 ∈ tsupport u
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hy ↦ hz ⟨hx, hy⟩)
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  have hg_cont : Continuous g :=
    (u.continuous.comp continuous_fst).mul (v.continuous.comp continuous_snd)
  have hg : Integrable g ρ := hg_cont.integrable_of_hasCompactSupport hg_support
  have hu : Integrable u μ.variation :=
    u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  have hv : Integrable v ν.variation :=
    v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
  obtain ⟨hi, heq⟩ := pettisRadonProductIntegral_of_integrable μ ν ρ hρ g hg
    (fun x ↦ hv.const_mul (u x)) (fun y ↦ hu.mul_const (v y))
  refine ⟨hi, heq.trans ?_⟩
  have hν (x : X) : ν.scalarIntegral (fun y ↦ u x * v y) = u x * ν.scalarIntegral v := by
    rw [ν.scalarIntegral_eq_integral_polarDensity _ (hv.const_mul (u x)),
      ν.scalarIntegral_eq_integral_polarDensity _ hv]
    simp only [mul_left_comm _ (u x), integral_const_mul]
  change μ.scalarIntegral (fun x ↦ ν.scalarIntegral (fun y ↦ u x * v y)) = _
  simp_rw [hν]
  rw [μ.scalarIntegral_eq_integral_polarDensity _ (hu.mul_const (ν.scalarIntegral v)),
    μ.scalarIntegral_eq_integral_polarDensity _ hu]
  simp only [← mul_assoc, integral_mul_const]

/-- Paper: Lemma C.4.4.1, p. 935. On every compactly supported continuous scalar
test the integral agrees with the Radon product evaluated by iterated integration. -/
theorem pettisRadonProductIntegral_compactlySupported (f : (X × Y) →C_c ℂ) :
    let h := fun z : Z ↦ f z
    ∃ hi : Integrable h ρ.completion, pettisRadonProductIntegral μ ν ρ hρ (hi.toL1 h) =
      μ.scalarIntegral (fun x ↦ ν.scalarIntegral (fun y ↦ f (x, y))) := by
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let : ρ.Regular := hρ.1
  refine pettisRadonProductIntegral_of_integrable μ ν ρ hρ f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) ?_ ?_
  · intro x
    apply (f.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (f.hasCompactSupport.image continuous_snd) fun y hy ↦ ?_
    change f (x, y) = 0
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(x, y), h, rfl⟩
  · intro y
    apply (f.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (f.hasCompactSupport.image continuous_fst) fun x hx ↦ ?_
    change f (x, y) = 0
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(x, y), h, rfl⟩

private theorem integrable_pettisRadonProduct_density_restrict (A : Set Z)
    (hfin : ρ.completion A < ∞) : Integrable density (ρ.completion.restrict A) := by
  let : IsFiniteMeasure (ρ.completion.restrict A) := isFiniteMeasure_restrict.mpr hfin.ne
  exact (integrable_const (1 : ℝ)).mono'
    (measurable_pettisRadonProduct_density μ ν ρ).aestronglyMeasurable
    ((ae_restrict_of_ae (norm_pettisRadonProduct_density_ae μ ν ρ hρ)).mono fun _ hz ↦ hz.le)

private theorem pettisRadonProductOn_apply_inter (A : Set Z) (hA : MeasurableSet A)
    (hfin : ρ.completion A < ∞) (B : Set Z) (hB : MeasurableSet B) :
    pettisRadonProductOn μ ν ρ hρ A hA hfin B = ∫ z in B ∩ A, density z ∂ρ.completion := by
  change (ρ.completion.restrict A).withDensityᵥ density B = _
  rw [withDensityᵥ_apply (integrable_pettisRadonProduct_density_restrict μ ν ρ hρ A hfin) hB,
    Measure.restrict_restrict hB]

/-- Paper: Lemma C.4.4.1, p. 935. On a measurable subset of a finite-mass set
the local complex measure integrates the product density over that subset. -/
theorem pettisRadonProductOn_apply (A : Set Z) (hA : MeasurableSet A) (hfin : ρ.completion A < ∞)
    (B : Set Z) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    pettisRadonProductOn μ ν ρ hρ A hA hfin B = ∫ z in B, density z ∂ρ.completion := by
  rw [pettisRadonProductOn_apply_inter μ ν ρ hρ A hA hfin B hB, inter_eq_left.mpr hBA]

/-- Paper: Lemma C.4.4.1, p. 935. The total variation of the local complex measure
is the restriction of the completed Radon product to the same set. -/
theorem pettisRadonProductOn_variation (A : Set Z) (hA : MeasurableSet A)
    (hfin : ρ.completion A < ∞) :
    (pettisRadonProductOn μ ν ρ hρ A hA hfin).variation = ρ.completion.restrict A := by
  have hunit : (fun z : Z ↦ ‖density z‖ₑ) =ᵐ[ρ.completion.restrict A] 1 :=
    (ae_restrict_of_ae (norm_pettisRadonProduct_density_ae μ ν ρ hρ)).mono fun z hz ↦ by
      change ‖density z‖ₑ = 1
      rw [← ofReal_norm, hz, ENNReal.ofReal_one]
  change ((ρ.completion.restrict A).withDensityᵥ density).variation = _
  rw [Measure.variation_withDensityᵥ (integrable_pettisRadonProduct_density_restrict μ ν ρ hρ A hfin),
    withDensity_congr_ae hunit, withDensity_one]

/-- Paper: Lemma C.4.4.1, p. 935. The local complex measures of two finite-mass
measurable sets agree on their intersection. -/
theorem pettisRadonProductOn_overlap (A B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : ρ.completion A < ∞) (hBfin : ρ.completion B < ∞) :
    (pettisRadonProductOn μ ν ρ hρ A hA hAfin).restrict B =
      (pettisRadonProductOn μ ν ρ hρ B hB hBfin).restrict A := by
  apply VectorMeasure.ext
  intro S hS
  rw [VectorMeasure.restrict_apply _ hB hS, VectorMeasure.restrict_apply _ hA hS,
    pettisRadonProductOn_apply_inter μ ν ρ hρ A hA hAfin (S ∩ B) (hS.inter hB),
    pettisRadonProductOn_apply_inter μ ν ρ hρ B hB hBfin (S ∩ A) (hS.inter hA),
    inter_right_comm S B A]

end RadonProduct

/-- Paper: Lemma C.4.4.1, p. 935. A product of infinite total variation need not
extend to a complex measure on all measurable sets.
Deviation: The existential observation is witnessed by counting measure times the
point mass of weight i at zero. Even the required singleton masses have no such extension. -/
theorem not_exists_complexMeasure_count_prod_imaginaryDirac :
    ¬ ∃ P : ComplexMeasure (ℕ × ℕ), ∀ n : ℕ,
      P {(n, 0)} = ((Measure.count.real {n} : ℝ) : ℂ) *
        (VectorMeasure.dirac (0 : ℕ) Complex.I) {0} := by
  rintro ⟨P, hP⟩
  let s (n : ℕ) : Set (ℕ × ℕ) := {(n, 0)}
  have hdisj : Pairwise (fun i j ↦ Disjoint (s i) (s j)) := by
    intro i j hij
    exact disjoint_singleton.mpr fun h ↦ hij (congrArg Prod.fst h)
  have hmass (n : ℕ) : P (s n) = Complex.I := by
    simpa [s, count_real_singleton] using hP n
  have hsum : Summable (fun n ↦ P (s n)) :=
    (P.hasSum_of_disjoint_iUnion (fun n ↦ measurableSet_singleton (n, 0)) hdisj).summable
  simp only [hmass] at hsum
  exact Complex.I_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

end RiemannMasullo
