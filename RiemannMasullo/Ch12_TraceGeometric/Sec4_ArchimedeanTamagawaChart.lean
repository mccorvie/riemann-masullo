module

public import RiemannMasullo.AppA_AlgebraicNT.Sec3
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ArchimedeanProductFourier
public import RiemannMasullo.ForMathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import RiemannMasullo.AppA_AlgebraicNT.Sec2
import RiemannMasullo.ForMathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Complex

/-!
# The archimedean Tamagawa Fourier chart

The real coordinates use Lebesgue measure and the original frequency. The
complex coordinates use twice plane Lebesgue measure and twice the conjugate
frequency in the real Euclidean pairing.
-/

open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.InfinitePlace.Completion
open scoped Classical ENNReal FourierTransform NumberField.AdeleRing

@[expose] public noncomputable section

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]
variable (F)

open Classical in
/-- The trace of a single archimedean summand is the ordinary real or complex field trace.
The rational archimedean idempotent kills all finite components of its trace. -/
private theorem archSingleTrace {B : Type*} [NormedField B] [NormedAlgebra ℝ B]
    (v : InfinitePlace F) (e : v.Completion ≃+* B) (he : Continuous e)
    (x : v.Completion) :
    adeleStandardCharacter F (Pi.single v x, 0) =
      Circle.exp (2 * Real.pi * Algebra.trace ℝ B (e x)) := by
  classical
  let := (rationalAdeleEmbedding F).toAlgebra
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let d : InfiniteAdeleRing ℚ ≃ₜ ℝ :=
    (Homeomorph.piUnique InfinitePlace.Completion).trans
      (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph
  let p : 𝔸[ℚ] →+* ℝ :=
    (ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
      ((Pi.evalRingHom _ Rat.infinitePlace).comp (RingHom.fst _ _))
  let q : 𝔸[F] →+* B := e.toRingHom.comp ((Pi.evalRingHom _ v).comp (RingHom.fst _ _))
  let s : B →+ 𝔸[F] :=
    { toFun := fun z ↦ (Pi.single v (e.symm z), 0)
      map_zero' := by apply Prod.ext; change Pi.single v (e.symm 0) = 0; simp; rfl
      map_add' := by
        intro a b
        apply Prod.ext
        · change Pi.single v (e.symm (a + b)) = Pi.single v (e.symm a) + Pi.single v (e.symm b)
          simp [Pi.single_add]
        · change (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) = 0 + 0
          simp }
  have hp (r : ℝ) : p (d.symm r, 0) = r := d.apply_symm_apply r
  have hqs (z : B) : q (s z) = z := by change e (Pi.single v (e.symm z) v) = z; simp
  have hs (a : 𝔸[F]) (z : B) : s (q a * z) = a * s z := by
    apply Prod.ext
    · funext i
      change Pi.single v (e.symm (e (a.1 v) * z)) i = a.1 i * Pi.single v (e.symm z) i
      by_cases h : i = v
      · subst i; simp
      · simp [Pi.single_eq_of_ne h]
    · change 0 = a.2 * 0; simp
  let j (r : ℝ) := q (rationalAdeleEmbedding F (d.symm r, 0))
  have hj : Continuous j := he.comp ((continuous_apply v).comp
    (continuous_fst.comp ((rationalAdeleEmbedding_spec F).1.comp
      (d.symm.continuous.prodMk continuous_const))))
  have hj' : j = algebraMap ℝ B := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer hj (continuous_algebraMap ℝ B)
    funext r
    have harg : d.symm (r : ℝ) = (algebraMap ℚ 𝔸[ℚ] r).1 := by
      apply d.symm_apply_eq.mpr
      change (r : ℝ) = extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (algebraMap ℚ Rat.infinitePlace.Completion r)
      simp
    have h := rationalAdeleEmbedding_fst_eq F (d.symm (r : ℝ), 0) (algebraMap ℚ 𝔸[ℚ] r) harg
    change e ((rationalAdeleEmbedding F _).1 v) = _
    rw [h, (rationalAdeleEmbedding_spec F).2.1]
    exact DFunLike.congr_fun (Subsingleton.elim
      (q.comp ((algebraMap F 𝔸[F]).comp (algebraMap ℚ F)))
      ((algebraMap ℝ B).comp (algebraMap ℚ ℝ))) r
  have hq (r : 𝔸[ℚ]) : q (algebraMap 𝔸[ℚ] 𝔸[F] r) = algebraMap ℝ B (p r) := by
    have h := rationalAdeleEmbedding_fst_eq F r (d.symm (p r), 0) (d.symm_apply_apply r.1).symm
    change e ((rationalAdeleEmbedding F r).1 v) = _
    rw [h]
    exact congrFun hj' (p r)
  obtain ⟨basis⟩ := rationalAdeleEmbedding_hasBasis F
  obtain ⟨_, htrace⟩ := trace_of_algebra_projection basis p (fun r ↦ ⟨_, hp r⟩) q s hqs hq hs
  let a : 𝔸[ℚ] := (1, 0)
  let t := Algebra.trace 𝔸[ℚ] 𝔸[F] (s (e x))
  have ha : a • s (e x) = s (e x) := by
    change algebraMap 𝔸[ℚ] 𝔸[F] a * _ = _
    rw [← hs, hq, show p a = 1 from map_one (ringEquivRealOfIsReal Rat.isReal_infinitePlace),
      map_one, one_mul]
  have ht : a * t = t := by
    change a • Algebra.trace 𝔸[ℚ] 𝔸[F] _ = _
    rw [← map_smul, ha]
  have hfin : t.2 = 0 := by
    have h := congrArg Prod.snd ht
    change 0 * t.2 = t.2 at h
    simpa using h.symm
  have hsingle : s (e x) = (Pi.single v x, 0) := by change (Pi.single v (e.symm (e x)), _) = _; simp
  change ratAdeleStandardCharacter (Algebra.trace 𝔸[ℚ] 𝔸[F] (Pi.single v x, 0)) = _
  rw [← hsingle, ← htrace]
  apply ratAdeleStandardCharacter_of_integral t
  apply (mem_ratIntegralAdeles t).mpr
  intro w
  rw [hfin]
  exact (w.adicCompletionIntegers ℚ).zero_mem

/-- The standard archimedean character on one real place, in local coordinates. -/
theorem archStandardCharacter_single_real (v : InfinitePlace F) (hv : v.IsReal)
    (x : v.Completion) :
    adeleStandardCharacter F (Pi.single v x, 0) =
      Circle.exp (2 * Real.pi * ringEquivRealOfIsReal hv x) := by
  simpa only [Algebra.trace_self, LinearMap.id_apply] using
    archSingleTrace F v (ringEquivRealOfIsReal hv)
      (isometryEquivRealOfIsReal hv).continuous x

/-- The standard archimedean character on one complex place has twice the real-part phase. -/
theorem archStandardCharacter_single_complex (v : InfinitePlace F) (hv : v.IsComplex)
    (x : v.Completion) :
    adeleStandardCharacter F (Pi.single v x, 0) =
      Circle.exp (2 * Real.pi * (2 * (ringEquivComplexOfIsComplex hv x).re)) := by
  simpa only [Algebra.trace_complex_apply] using
    archSingleTrace F v (ringEquivComplexOfIsComplex hv)
      (isometryEquivComplexOfIsComplex hv).continuous x

/-- The real trace form of the standard additive local character on a product. -/
def archPlacePairing (v : InfinitePlace F) (x y : v.Completion) : ℝ :=
  if h : v.IsReal then ringEquivRealOfIsReal h x * ringEquivRealOfIsReal h y
  else
    let e := ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)
    2 * (e x * e y).re

private theorem circle_exp_sum {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    Circle.exp (∑ i, g i) = ∏ i, Circle.exp (g i) := by
  classical
  exact congrArg Additive.toMul (map_sum Circle.expHom g Finset.univ)

/-- At the empty finite stage the archimedean Fourier character is exactly the
product of local trace pairings. -/
theorem sAdeleStandardCharacter_arch_pair_eq_exp
    (x y : InfiniteAdeleRing F) :
    sAdeleStandardCharacter F (∅ : Finset (HeightOneSpectrum (𝓞 F))) (x * y, 0) =
      Circle.exp (2 * Real.pi * ∑ v, archPlacePairing F v (x v) (y v)) := by
  classical
  simp only [sAdeleStandardCharacter, Fintype.prod_empty, mul_one, Finset.mul_sum, circle_exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  change adeleStandardCharacter F (Pi.single v (x v * y v), 0) = _
  by_cases hv : v.IsReal
  · rw [archStandardCharacter_single_real F v hv, archPlacePairing, dite_eq_left hv]
    exact congrArg (fun t : ℝ => Circle.exp (2 * Real.pi * t))
      (map_mul (ringEquivRealOfIsReal hv) (x v) (y v))
  · let e := ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.mp hv)
    rw [archStandardCharacter_single_complex F v (InfinitePlace.not_isReal_iff_isComplex.mp hv),
      archPlacePairing, dite_eq_right hv]
    exact congrArg (fun t : ℂ => Circle.exp (2 * Real.pi * (2 * t.re)))
      (map_mul e (x v) (y v))

end RiemannMasullo

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

set_option quotPrecheck false

local notation "R" => {w : InfinitePlace F // w.IsReal}
local notation "C" => {w : InfinitePlace F // w.IsComplex}
local notation "N" => {w : InfinitePlace F // ¬w.IsReal}

local instance instArchTamagawaMeasureCompletionMeasurableSpace (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _
local instance instArchTamagawaMeasureInfiniteAdelesMeasurableSpace :
    MeasurableSpace (InfiniteAdeleRing F) :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance instArchTamagawaMeasureCompletionBorelSpace (w : InfinitePlace F) :
    BorelSpace w.Completion := ⟨rfl⟩
local instance instArchTamagawaMeasureCompletionSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
local instance instArchTamagawaMeasureCompletionIsAddHaar (w : InfinitePlace F) :
    (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
  infiniteLocalAdditiveTamagawaMeasure_haar F w

local instance instArchTamagawaMeasureTwoVolumeSigmaFinite :
    SigmaFinite ((2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
  change SigmaFinite ((2 : NNReal) • (volume : Measure ℂ))
  infer_instance

private theorem pi_two_smul_volume {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => (2 : ℝ≥0∞) • (volume : Measure ℂ)) =
      (2 : ℝ≥0∞) ^ Fintype.card ι • (volume : Measure (ι → ℂ)) := by
  refine Measure.pi_eq (μ := fun _ : ι => (2 : ℝ≥0∞) • (volume : Measure ℂ)) (fun s _ => ?_)
  rw [_root_.smul_apply, volume_pi_pi]
  simp only [_root_.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

/-- The archimedean Tamagawa measure becomes product Lebesgue measure times
one factor of `2` for every complex place. -/
theorem map_infiniteLocalTamagawa_pi_to_mixed :
    Measure.map (infiniteAdeleHomeomorphMixedSpace F)
        (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)) =
      (2 : ℝ≥0∞) ^ Fintype.card C • (volume : Measure (mixedEmbedding.mixedSpace F)) := by
  classical
  let μ := infiniteLocalAdditiveTamagawaMeasure F
  let eR (v : R) := (isometryEquivRealOfIsReal v.2).toHomeomorph.toMeasurableEquiv
  let eN (v : N) :=
    let hc := InfinitePlace.not_isReal_iff_isComplex.mp v.2
    (isometryEquivComplexOfIsComplex hc).toHomeomorph.toMeasurableEquiv
  let eP := MeasurableEquiv.piEquivPiSubtypeProd (fun v : InfinitePlace F => v.Completion)
    (fun v => v.IsReal)
  let eNC : N ≃ C := Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex
  have hR (v : R) : MeasurePreserving (eR v) (μ v.1) volume := by
    refine ⟨(eR v).measurable, ?_⟩
    rw [show μ v.1 = Measure.map (eR v).symm (volume : Measure ℝ) by
      exact dite_eq_left v.2]
    rw [Measure.map_map (eR v).measurable (eR v).symm.measurable]
    simp
  have hN (v : N) : MeasurePreserving (eN v) (μ v.1)
      ((2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
    refine ⟨(eN v).measurable, ?_⟩
    rw [show μ v.1 = Measure.map (eN v).symm ((2 : ℝ≥0∞) • (volume : Measure ℂ)) by
      change infiniteLocalAdditiveTamagawaMeasure F v.1 = _
      rw [infiniteLocalAdditiveTamagawaMeasure, dite_eq_right v.2]
      congr 1
      ext s hs
      simp only [two_nsmul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, two_mul]]
    rw [Measure.map_map (eN v).measurable (eN v).symm.measurable]
    simp
  have hP : MeasurePreserving eP (Measure.pi μ)
      ((Measure.pi fun v : R => μ v.1).prod (Measure.pi fun v : N => μ v.1)) :=
    measurePreserving_piEquivPiSubtypeProd μ (fun v => v.IsReal)
  have heR : MeasurePreserving (fun x (v : R) => eR v (x v))
      (Measure.pi fun v : R => μ v.1) volume := measurePreserving_pi _ _ hR
  have heN : MeasurePreserving (fun x (v : N) => eN v (x v))
      (Measure.pi fun v : N => μ v.1)
      (Measure.pi fun _ : N => (2 : ℝ≥0∞) • (volume : Measure ℂ)) :=
    measurePreserving_pi _ _ hN
  have hNC : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : C => ℂ) eNC)
      (Measure.pi fun _ : N => (2 : ℝ≥0∞) • (volume : Measure ℂ))
      (Measure.pi fun _ : C => (2 : ℝ≥0∞) • (volume : Measure ℂ)) :=
    measurePreserving_piCongrLeft (fun _ => (2 : ℝ≥0∞) • (volume : Measure ℂ)) eNC
  have h := (heR.prod (hNC.comp heN)).comp hP
  rw [pi_two_smul_volume, Measure.prod_smul_right] at h
  exact h.map_eq

end RiemannMasullo



open MeasureTheory Set WithLp

private theorem measurePreserving_piUncurry_scalar
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)).symm := by
  let c := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  refine ⟨c.symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  have he : c.symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp [c, MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry, Set.mem_pi]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h ⟨i, j⟩ => h i j⟩
  rw [c.symm.map_apply, he]
  simp only [volume_pi_pi, Fintype.prod_sigma]

section

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
    [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)]

local instance instArchTamagawaVolumeDependentPiLpFiniteDimensional :
    FiniteDimensional ℝ (PiLp 2 V) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ ((i : ι) → V i)).toLinearMap
    (WithLp.linearEquiv 2 ℝ ((i : ι) → V i)).injective

/-- Volume on a finite Euclidean product of real inner-product spaces agrees with
product volume on the coordinate space. -/
theorem volume_preserving_ofLp_dependent :
    MeasurePreserving (@WithLp.ofLp 2 ((i : ι) → V i)) := by
  let κ (i : ι) := Fin (Module.finrank ℝ (V i))
  let B (i : ι) : OrthonormalBasis (κ i) ℝ (V i) := stdOrthonormalBasis ℝ (V i)
  let c := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  have hc : MeasurePreserving c := (measurePreserving_piUncurry_scalar (κ := κ)).symm
  have hi := volume_preserving_pi (fun i =>
    (B i).measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (κ i)))
  have h := hi.comp (hc.comp ((PiLp.volume_preserving_ofLp (Σ i, κ i)).comp
    (Pi.orthonormalBasis B).measurePreserving_repr))
  convert h using 1
  funext x i
  simp [Pi.orthonormalBasis, c, Function.comp_def, MeasurableEquiv.coe_piCurry]

end


namespace RiemannMasullo

set_option quotPrecheck false

open scoped ENNReal RealInnerProductSpace
open WithLp

variable (F : Type*) [Field F] [NumberField F]

local notation "R" => {w : InfinitePlace F // w.IsReal}
local notation "C" => {w : InfinitePlace F // w.IsComplex}
local notation "I" => R ⊕ C

/-- Each real or complex completion in the mixed chart is one Euclidean block. -/
def ArchEuclideanBlock (i : I) : Type :=
  match i with
  | .inl _ => ℝ
  | .inr _ => ℂ

@[simp]
theorem archEuclideanBlock_real (i : R) : ArchEuclideanBlock F (.inl i) = ℝ := rfl

@[simp]
theorem archEuclideanBlock_complex (i : C) : ArchEuclideanBlock F (.inr i) = ℂ := rfl

local notation "V" => ArchEuclideanBlock F
local notation "P" => PiLp 2 V

instance instArchEuclideanBlockNormedAddCommGroup (i : I) : NormedAddCommGroup (V i) := by
  cases i with
  | inl i => exact inferInstanceAs (NormedAddCommGroup ℝ)
  | inr i => exact inferInstanceAs (NormedAddCommGroup ℂ)
instance instArchEuclideanBlockInnerProductSpace (i : I) : InnerProductSpace ℝ (V i) := by
  cases i with
  | inl i => exact inferInstanceAs (InnerProductSpace ℝ ℝ)
  | inr i => exact inferInstanceAs (InnerProductSpace ℝ ℂ)
instance instArchEuclideanBlockFiniteDimensional (i : I) : FiniteDimensional ℝ (V i) := by
  cases i with
  | inl i => exact inferInstanceAs (FiniteDimensional ℝ ℝ)
  | inr i => exact inferInstanceAs (FiniteDimensional ℝ ℂ)
instance instArchEuclideanBlockMeasurableSpace (i : I) : MeasurableSpace (V i) := by
  cases i with
  | inl i => exact inferInstanceAs (MeasurableSpace ℝ)
  | inr i => exact inferInstanceAs (MeasurableSpace ℂ)
instance instArchEuclideanBlockBorelSpace (i : I) : BorelSpace (V i) := by
  cases i with
  | inl i => exact inferInstanceAs (BorelSpace ℝ)
  | inr i => exact inferInstanceAs (BorelSpace ℂ)
instance instArchEuclideanBlockSecondCountable (i : I) : SecondCountableTopology (V i) := by
  cases i with
  | inl i => exact inferInstanceAs (SecondCountableTopology ℝ)
  | inr i => exact inferInstanceAs (SecondCountableTopology ℂ)
instance instFiniteDimensionalArchEuclideanProduct : FiniteDimensional ℝ P :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ (∀ i, V i)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (∀ i, V i)).injective
local instance instArchTamagawaChartCompletionMeasurableSpace (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _
local instance instArchTamagawaChartCompletionBorelSpace (w : InfinitePlace F) :
    BorelSpace w.Completion := ⟨rfl⟩
local instance instArchTamagawaChartCompletionSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
local instance instArchTamagawaChartCompletionIsAddHaar (w : InfinitePlace F) :
    (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
  infiniteLocalAdditiveTamagawaMeasure_haar F w
local instance instArchTamagawaChartInfiniteAdelesMeasurableSpace :
    MeasurableSpace (InfiniteAdeleRing F) :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance instArchTamagawaChartInfiniteAdelesBorelSpace : BorelSpace (InfiniteAdeleRing F) :=
  inferInstanceAs (BorelSpace ((w : InfinitePlace F) → w.Completion))

/-- The archimedean completion charts, with the Euclidean product norm. -/
def archTamagawaEuclideanChart : InfiniteAdeleRing F ≃ᵐ P :=
  (infiniteAdeleHomeomorphMixedSpace F).toMeasurableEquiv.trans
    ((MeasurableEquiv.sumPiEquivProdPi V).symm.trans (MeasurableEquiv.toLp 2 (∀ i, V i)))

/-- The dual coordinate is the original real frequency or twice its complex conjugate. -/
def archTamagawaEuclideanFrequency (y : InfiniteAdeleRing F) : P :=
  toLp 2 fun i =>
    match i with
    | .inl r => (infiniteAdeleHomeomorphMixedSpace F y).1 r
    | .inr c => (2 : ℝ) • (star ((infiniteAdeleHomeomorphMixedSpace F y).2 c) : ℂ)

theorem map_archTamagawaEuclideanChart :
    (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).map
      (archTamagawaEuclideanChart F) = (2 : ℝ≥0∞) ^ Fintype.card C • (volume : Measure P) := by
  let e := (infiniteAdeleHomeomorphMixedSpace F).toMeasurableEquiv
  let q := (MeasurableEquiv.sumPiEquivProdPi V).symm
  let p := MeasurableEquiv.toLp 2 (∀ i, V i)
  have hps : MeasurePreserving p.symm := volume_preserving_ofLp_dependent
  have hp : MeasurePreserving p := hps.symm
  have hq : MeasurePreserving q :=
    volume_measurePreserving_sumPiEquivProdPi_symm V
  let u : mixedEmbedding.mixedSpace F → P := p ∘ q
  have hu : MeasurePreserving u := hp.comp hq
  change Measure.map (u ∘ e) _ = _
  rw [← Measure.map_map hu.measurable e.measurable]
  change Measure.map u (Measure.map (infiniteAdeleHomeomorphMixedSpace F) _) = _
  rw [map_infiniteLocalTamagawa_pi_to_mixed (F := F), Measure.map_smul _ hu.measurable.aemeasurable,
    hu.map_eq]

theorem archTamagawaEuclidean_inner_eq (x y : InfiniteAdeleRing F) :
    ⟪archTamagawaEuclideanChart F x, archTamagawaEuclideanFrequency F y⟫ =
      ∑ v, archPlacePairing F v (x v) (y v) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : InfinitePlace F => v.IsReal)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change inner ℝ ((infiniteAdeleHomeomorphMixedSpace F x).1 i)
      ((infiniteAdeleHomeomorphMixedSpace F y).1 i) = _
    rw [Real.inner_apply, archPlacePairing, dite_eq_left i.2]
    rfl
  · let e : C ≃ {w : InfinitePlace F // ¬w.IsReal} :=
      (Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex).symm
    apply Fintype.sum_equiv e
    intro i
    change inner ℝ ((infiniteAdeleHomeomorphMixedSpace F x).2 i)
      ((2 : ℝ) • star ((infiniteAdeleHomeomorphMixedSpace F y).2 i)) = _
    rw [real_inner_smul_right, Complex.inner, archPlacePairing, dite_eq_right (e i).2]
    change 2 * (star ((ringEquivComplexOfIsComplex i.2) (y i)) *
      star ((ringEquivComplexOfIsComplex i.2) (x i))).re =
        2 * ((ringEquivComplexOfIsComplex i.2) (x i) *
          (ringEquivComplexOfIsComplex i.2) (y i)).re
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
    ring

/-- The archimedean Tamagawa Fourier integral is the ordinary Euclidean Fourier
transform with the complex-coordinate frequency adjustment and Haar factor. -/
theorem archTamagawaFourier_eq_euclidean (f : InfiniteAdeleRing F → ℂ)
    (y : InfiniteAdeleRing F) :
    (∫ x : InfiniteAdeleRing F, f x *
      star (sAdeleStandardCharacter F (∅ : Finset (HeightOneSpectrum (𝓞 F))) (x * y, 0) : ℂ)
      ∂Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)) =
        (2 : ℝ) ^ Fintype.card C •
          𝓕 (f ∘ (archTamagawaEuclideanChart F).symm) (archTamagawaEuclideanFrequency F y) := by
  let e := archTamagawaEuclideanChart F
  let w := archTamagawaEuclideanFrequency F y
  let g (z : P) := Real.fourierChar (-⟪z, w⟫) • f (e.symm z)
  have heval (x : InfiniteAdeleRing F) :
      f x * star (sAdeleStandardCharacter F (∅ : Finset (HeightOneSpectrum (𝓞 F)))
        (x * y, 0) : ℂ) = g (e x) := by
    have hc : star (sAdeleStandardCharacter F (∅ : Finset (HeightOneSpectrum (𝓞 F)))
          (x * y, 0) : ℂ) = (Real.fourierChar (-⟪e x, w⟫) : ℂ) := by
      rw [sAdeleStandardCharacter_arch_pair_eq_exp, ← archTamagawaEuclidean_inner_eq F x y]
      rw [Real.fourierChar_apply', mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]
      rfl
    rw [hc]
    simp only [g, e.symm_apply_apply, Circle.smul_def, smul_eq_mul]
    exact mul_comm _ _
  calc
    _ = ∫ x, g (e x) ∂Measure.pi (infiniteLocalAdditiveTamagawaMeasure F) :=
      integral_congr_ae (ae_of_all _ heval)
    _ = ∫ z, g z ∂(Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).map e :=
      (integral_map_equiv e g).symm
    _ = _ := by
      rw [show (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).map e = _ from
        map_archTamagawaEuclideanChart F]
      rw [integral_smul_measure, ENNReal.toReal_pow]
      norm_num
      rw [Real.fourier_eq]
      rfl

local notation "S₀" => (∅ : Finset (HeightOneSpectrum (𝓞 F)))
local instance instArchTamagawaEmptyFiniteCompletionMeasurableSpace (v : S₀) :
    MeasurableSpace (v.val.adicCompletion F) := borel _
local instance instArchTamagawaEmptyFiniteCompletionProbabilityMeasure (v : S₀) :
    IsProbabilityMeasure (finiteLocalAdditiveTamagawaMeasure F v.val) :=
  isEmptyElim v
local instance instArchTamagawaEmptySAdeleMeasurableSpace :
    MeasurableSpace (SAdeleRing F S₀) := instMeasurableSpaceSAdeleRing F S₀

/-- At the empty finite stage the actual Tamagawa transform has the exact
Euclidean coordinate expression. -/
theorem tamagawaFourier_empty_eq_archEuclidean (f : InfiniteAdeleRing F → ℂ)
    (y : InfiniteAdeleRing F) :
    tamagawaFourier (sAdditiveTamagawaMeasure F S₀) (sAdeleStandardCharacter F S₀)
        (fun z => f z.1) (y, 0) =
      (2 : ℝ) ^ Fintype.card C •
        𝓕 (f ∘ (archTamagawaEuclideanChart F).symm) (archTamagawaEuclideanFrequency F y) := by
  let μ : Measure (InfiniteAdeleRing F) :=
    Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)
  let ν := Measure.pi (fun v : S₀ => finiteLocalAdditiveTamagawaMeasure F v.val)
  let g (x : InfiniteAdeleRing F) := f x *
    star (sAdeleStandardCharacter F S₀ (x * y, 0) : ℂ)
  have h (z : SAdeleRing F S₀) : z * (y, 0) = (z.1 * y, 0) :=
    Prod.ext rfl (mul_zero _)
  calc
    _ = ∫ z : SAdeleRing F S₀, g z.1 ∂μ.prod ν := by
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [g, h])
    _ = ∫ x : InfiniteAdeleRing F, g x ∂μ := by
      change (∫ z : InfiniteAdeleRing F × ((v : S₀) → v.val.adicCompletion F),
        g z.1 ∂μ.prod ν) = _
      let : SFinite μ :=
        (inferInstance : SFinite (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)))
      have hfst := integral_fun_fst (μ := μ) (ν := ν) g
      have hν : ν.real Set.univ = 1 := by simp [ν, Measure.real]
      rw [hν, one_smul] at hfst
      exact hfst
    _ = _ := archTamagawaFourier_eq_euclidean F f y

/-- The actual archimedean Tamagawa transform of a compact normalized shell
has simultaneous decay in every place, with the complex measure factor included. -/
theorem tamagawaFourier_empty_scaledArchShell_bound
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (n : ℕ) {f : P → ℂ}
    (hf : ContDiff ℝ (n * Fintype.card I : ℕ) f) (hs : HasCompactSupport f)
    (y : InfiniteAdeleRing F) :
    (∏ i, (1 + (2 * Real.pi * r i * ‖(archTamagawaEuclideanFrequency F y) i‖) ^ n)) *
      ‖tamagawaFourier (sAdditiveTamagawaMeasure F S₀) (sAdeleStandardCharacter F S₀)
        (fun z => f (toLp 2 fun i => (r i)⁻¹ • (archTamagawaEuclideanChart F z.1) i))
        (y, 0)‖ ≤
      (2 : ℝ) ^ Fintype.card C * (∏ i, r i ^ Module.finrank ℝ (V i)) *
        (2 : ℝ) ^ Fintype.card I *
          ((∫ x, ‖f x‖) + ∫ x, ‖iteratedFDeriv ℝ (n * Fintype.card I) f x‖) := by
  let G (x : P) := f (toLp 2 fun i => (r i)⁻¹ • x i)
  let e := archTamagawaEuclideanChart F
  have hcomp : (G ∘ e) ∘ e.symm = G := by
    funext x
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  have hrepr := tamagawaFourier_empty_eq_archEuclidean F (G ∘ e) y
  rw [hcomp] at hrepr
  change _ * ‖tamagawaFourier _ _ (fun z => (G ∘ e) z.1) (y, 0)‖ ≤ _
  rw [hrepr, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ Fintype.card C)]
  rw [mul_left_comm _ ((2 : ℝ) ^ Fintype.card C)]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := prod_one_add_scaled_norm_pow_mul_norm_fourier_piLp_le r hr n hf hs
    (archTamagawaEuclideanFrequency F y)
  simpa only [mul_assoc] using h

end RiemannMasullo
