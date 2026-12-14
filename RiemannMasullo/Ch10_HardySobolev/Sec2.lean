module

public import RiemannMasullo.Ch10_HardySobolev.Sec1
public import RiemannMasullo.AppD_SchwartzBruhat.Sec3b
public import RiemannMasullo.Ch03_IdelicZeta.Sec3
public import RiemannMasullo.Ch04_ThetaZSpaces.Sec1
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Fourier.LpSpace
import RiemannMasullo.Ch02_AdelicTheta.Sec1
import RiemannMasullo.Ch02_AdelicTheta.Sec2a
import RiemannMasullo.Ch02_AdelicTheta.Sec2b
import RiemannMasullo.AppD_SchwartzBruhat.Sec1b
import all RiemannMasullo.AppD_SchwartzBruhat.Sec1d
import RiemannMasullo.ForMathlib.Analysis.Calculus.ContDiff.LineDeriv
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup
import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
import all RiemannMasullo.AppD_SchwartzBruhat.Sec2b
import all RiemannMasullo.AppD_SchwartzBruhat.Sec3a
import all RiemannMasullo.AppD_SchwartzBruhat.Sec3a_part2
import all RiemannMasullo.AppD_SchwartzBruhat.Sec2a
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import RiemannMasullo.ForMathlib.Analysis.Complex.VerticalLineIntegral
import RiemannMasullo.ForMathlib.Analysis.Fourier.AbelLimit
import RiemannMasullo.ForMathlib.Analysis.Fourier.PaleyWiener
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.TensorProduct
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.ChangeVariables
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-!
# Hardy–Sobolev spaces and Paley–Wiener conditions

Masullo, §10.2, p. 555. Scalar functions on the positive reals are represented
in the coordinate `x = log t`, so multiplicative Haar measure becomes Lebesgue measure.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

-- Match the project setting when this module is checked directly by Lean.
set_option linter.unusedSectionVars false

namespace RiemannMasullo


section Idelic

open NumberField
open scoped NumberField.AdeleRing

variable {F : Type*} [Field F] [NumberField F]

local notation "C[" F "]" => IdeleClassGroup (𝓞 F) F
set_option quotPrecheck false in
local notation "m[" F "]" =>
  (continuousIdeleClassNorm F : C[F] →ₜ* ℝ≥0ˣ)
set_option quotPrecheck false in
local notation "hm[" F "]" => (show IsModulation m[F] from
  ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩)

local instance instT2ClassSec2 : T2Space C[F] := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
local instance instLocallyCompactClassSec2 : LocallyCompactSpace C[F] :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
local instance instMeasurableClassSec2 : MeasurableSpace C[F] := borel _
local instance instBorelClassSec2 : BorelSpace C[F] := ⟨rfl⟩

section PolarTheta

local notation "𝕀[" F "]" => IdeleGroup (𝓞 F) F
local notation "classOf" => QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 F) F)

/-- Every sufficiently small finite idele fixes an adelic test under dilation. -/
private theorem theta_finite_stabilizer (f : SchwartzBruhat (Multiplicative 𝔸[F])) :
    ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ x : 𝔸[F],
      f (Multiplicative.ofAdd (x.1, u.val * x.2)) = f (Multiplicative.ofAdd x) := by
  classical
  let V := IsDedekindDomain.HeightOneSpectrum (𝓞 F)
  have hunit : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v : V, u.val v ∈ v.adicCompletionIntegers F ∧ (u⁻¹).val v ∈ v.adicCompletionIntegers F := by
    have ho : IsOpen {z : 𝔸ᶠ[F] | ∀ v, z v ∈ v.adicCompletionIntegers F} :=
      RestrictedProduct.isOpen_forall_mem (fun v ↦ Valued.isOpen_valuationSubring _)
    have h₁ : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v : V, u.val v ∈ v.adicCompletionIntegers F :=
      (ho.preimage Units.continuous_val).mem_nhds (fun v ↦ (v.adicCompletionIntegers F).one_mem)
    have h₂ : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v : V, (u⁻¹).val v ∈ v.adicCompletionIntegers F :=
      (ho.preimage (Units.continuous_val.comp continuous_inv)).mem_nhds (by
        change ∀ v : V, (1 : 𝔸ᶠ[F]ˣ)⁻¹.val v ∈ v.adicCompletionIntegers F
        rw [inv_one]
        exact fun v ↦ (v.adicCompletionIntegers F).one_mem)
    filter_upwards [h₁, h₂] with u hu hv using fun v ↦ ⟨hu v, hv v⟩
  have hlocal (v : V) (S : Set (v.adicCompletion F)) (hS : IsCompact S) (hO : IsOpen S) :
      ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ x : v.adicCompletion F, u.val v * x ∈ S ↔ x ∈ S := by
    let U : Set (𝔸ᶠ[F]ˣ × v.adicCompletion F) := {p | p.1.val v * p.2 ∈ S ∧ p.1⁻¹.val v * p.2 ∈ S}
    have hp : Continuous (fun u : 𝔸ᶠ[F]ˣ ↦ u.val v) := (RestrictedProduct.continuous_eval v).comp Units.continuous_val
    have ho : IsOpen U := (hO.preimage ((hp.comp continuous_fst).mul continuous_snd)).inter
      (hO.preimage ((hp.comp continuous_fst.inv).mul continuous_snd))
    have hsub : ({1} : Set 𝔸ᶠ[F]ˣ) ×ˢ S ⊆ U := by
      rintro ⟨u, x⟩ ⟨hu, hx⟩
      obtain rfl : u = 1 := hu
      change (1 : v.adicCompletion F) * x ∈ S ∧ 1 * x ∈ S
      simpa using hx
    obtain ⟨W, T, hW, _, h1, hT, hWT⟩ := generalized_tube_lemma isCompact_singleton hS ho hsub
    filter_upwards [hW.mem_nhds (h1 (mem_singleton 1))] with u hu
    intro x
    have he (z) (hz : z ∈ S) := hWT (show (u, z) ∈ W ×ˢ T from ⟨hu, hT hz⟩)
    refine ⟨fun hz ↦ ?_, fun hz ↦ (he x hz).1⟩
    have hinv : u⁻¹.val v * u.val v = 1 := congrArg (fun t : 𝔸ᶠ[F] ↦ t v) u.inv_val
    simpa only [← mul_assoc, hinv, one_mul] using (he _ hz).2
  obtain ⟨r, c, φ, K, g, -, hg, rfl⟩ := adeleSchwartz_eq_sum_compactOpen_rectangles F f
  have hrect (i : Fin r) : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v (z : v.adicCompletion F),
      u.val v * z ∈ K i v ↔ z ∈ K i v := by
    let A : Set V := {v | K i v ≠ (v.adicCompletionIntegers F : Set _)}
    have hA : A.Finite := (hg i).2.1
    have hK (v : V) : IsCompact (K i v) ∧ IsOpen (K i v) := by
      obtain ⟨a, H, hc, heq⟩ := (hg i).1 v
      rw [heq]
      exact ⟨(Homeomorph.subRight a).isCompact_preimage.mpr hc,
        H.isOpen.preimage (Homeomorph.subRight a).continuous⟩
    have happ := hA.eventually_all.mpr (fun v _ ↦ hlocal v (K i v) (hK v).1 (hK v).2)
    filter_upwards [happ, hunit] with u hu hu'
    intro v z
    by_cases hv : v ∈ A
    · exact hu _ hv z
    · have he : K i v = (v.adicCompletionIntegers F : Set _) := not_not.mp hv
      rw [he]
      have hinv : u⁻¹.val v * u.val v = 1 := congrArg (fun t : 𝔸ᶠ[F] ↦ t v) u.inv_val
      change u.val v * z ∈ (v.adicCompletionIntegers F).toSubring ↔ z ∈ (v.adicCompletionIntegers F).toSubring
      exact ⟨fun h ↦ by simpa only [← mul_assoc, hinv, one_mul] using
        (v.adicCompletionIntegers F).toSubring.mul_mem (hu' v).2 h, fun h ↦ (v.adicCompletionIntegers F).toSubring.mul_mem (hu' v).1 h⟩
  filter_upwards [eventually_all.mpr hrect] with u hu
  intro x
  change schwartzBruhatEvalCLM (Multiplicative.ofAdd (x.1, u.val * x.2)) (∑ i, c i • g i) =
    schwartzBruhatEvalCLM (Multiplicative.ofAdd x) (∑ i, c i • g i)
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (c i • ·)
  change g i (Multiplicative.ofAdd (x.1, u.val * x.2)) = g i (Multiplicative.ofAdd x)
  rw [(hg i).2.2 (x.1, u.val * x.2), (hg i).2.2 x]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  exact congrArg (fun p : Prop ↦ _ * (if p then (1 : ℂ) else 0)) (propext (forall_congr' fun v ↦ hu i v (x.2 v)))

open scoped Pointwise in
/-- Lift a sufficiently small compact structural kernel through a locally injective
open quotient. Its lifted points can all be chosen inside the prescribed neighborhood. -/
private theorem theta_small_kernel_lift {P X : Type*} [CommGroup P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] (q : P →ₜ* X) (hq : IsOpenMap q)
    (hi : IsLocallyInjective q) {U : Set P} (hU : U ∈ 𝓝 1) :
    ∃ K : Subgroup X, IsCompact (K : Set X) ∧ IsBruhatGoodSubgroup K ∧
      ∃ j : K →* P, (∀ k, j k ∈ U) ∧ ∀ k, q (j k) = k.val := by
  classical
  obtain ⟨V, hV, h1V, hiV⟩ := hi 1
  obtain ⟨W, hW, h1W, hWW⟩ := exists_open_nhds_one_mul_subset (inter_mem (hV.mem_nhds h1V) hU)
  have hWV (x : P) (hx : x ∈ W) : x ∈ V ∩ U := hWW (mul_one x ▸ Set.mul_mem_mul hx h1W)
  obtain ⟨A, hA⟩ := exists_lcaDualAnnihilator_subset_nhds ((hq W hW).mem_nhds
    (show (1 : X) ∈ q '' W from ⟨1, h1W, map_one q⟩))
  let K := lcaDualAnnihilator A.val
  have hkc : IsCompact (K : Set X) := isCompact_lcaDualAnnihilator _ A.property.1
  have hgood : IsBruhatGoodSubgroup K := by
    have he : lcaAnnihilator K = A.val := lcaAnnihilator_dualAnnihilator_of_open _ A.property.1
    exact ⟨hkc.isClosed, he.symm ▸ A.property⟩
  choose j hjW hj using fun k : K ↦ hA k.property
  let J : K →* P :=
    { toFun := j
      map_one' := hiV (hWV _ (hjW 1)).1 h1V ((hj 1).trans q.map_one.symm)
      map_mul' k l := hiV (hWV _ (hjW _)).1 (hWW (Set.mul_mem_mul (hjW k) (hjW l))).1 (by
        rw [map_mul, hj, hj, hj]; rfl) }
  exact ⟨K, hkc, hgood, J, fun k ↦ (hWV _ (hjW k)).2, hj⟩

/-- The archimedean units have an identity neighborhood containing no nontrivial subgroup. -/
private theorem theta_arch_small_powers (F : Type*) [Field F] [NumberField F] :
    ∃ U ∈ 𝓝 (1 : (InfiniteAdeleRing F)ˣ), ∀ g : (InfiniteAdeleRing F)ˣ, (∀ n : ℕ, g ^ n ∈ U) → g = 1 := by
  classical
  let V := mixedEmbedding.mixedSpace F
  let e := Units.mapEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMulEquiv
  let h := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have he : Continuous e := (continuous_ringEquiv_mixedSpace (F := F)).units_map h.toMonoidHom
  let k := Module.finrank ℝ V
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  have hv : IsLocallyEuclidean Vˣ := by
    let E := (L.toHomeomorph.isOpenEmbedding.comp (Units.isOpenEmbedding_val (R := V))).toOpenPartialHomeomorph
    apply isLocallyEuclidean_of_chart_at_one E
    simp [E]
  obtain ⟨U, hU, hpow⟩ := exists_nhds_one_of_isLocallyEuclidean hv
  refine ⟨e ⁻¹' U, he.continuousAt.preimage_mem_nhds (map_one e ▸ hU), fun g hg ↦ e.injective ?_⟩
  rw [map_one]
  exact hpow _ fun n ↦ map_pow e g n ▸ hg n

/-- Choose a compact structural kernel which acts trivially on the theta sum. Its lifts have
trivial archimedean component and stabilize the finite part of the test. -/
private theorem theta_stable_kernel (f : SchwartzBruhat (Multiplicative 𝔸[F])) :
    ∃ K : Subgroup C[F], IsCompact (K : Set C[F]) ∧ IsBruhatGoodSubgroup (G := C[F]) K ∧
      ∀ k : K, ∀ g : C[F], adelicTheta f (k.val * g) = adelicTheta f g := by
  let N := IdeleGroup.principalSubgroup (𝓞 F) F
  let q : 𝕀[F] →ₜ* C[F] := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) 𝔸ᶠ[F]
  obtain ⟨W, hW, hpow⟩ := theta_arch_small_powers F
  let V : Set 𝔸ᶠ[F]ˣ := {u | ∀ x : 𝔸[F], f (Multiplicative.ofAdd (x.1, u.val * x.2)) = f (Multiplicative.ofAdd x)}
  have hV : V ∈ 𝓝 1 := theta_finite_stabilizer f
  have hU : e ⁻¹' (W ×ˢ V) ∈ 𝓝 1 := e.continuous.continuousAt.preimage_mem_nhds (by
    change _ ∈ 𝓝 (e 1); rw [map_one]; exact prod_mem_nhds hW hV)
  have hcov : IsCoveringMap q := (N.isQuotientCoveringMap ((ideleGroup_quotient.{_, 0} F).2.2.1)).isCoveringMap
  obtain ⟨K, hK, hg, j, hj, hq⟩ := theta_small_kernel_lift (P := 𝕀[F]) (X := C[F]) q (QuotientGroup.isOpenMap_coe (N := N)) hcov.isLocalHomeomorph.isLocallyInjective hU
  refine ⟨K, hK, hg, fun k g ↦ ?_⟩
  have ha : (e (j k)).1 = 1 := hpow _ fun n ↦ by
    have hh := (hj (k ^ n)).1
    simpa only [map_pow, Prod.pow_fst] using hh
  have hx (x : 𝔸[F]) : f (Multiplicative.ofAdd ((j k).val * x)) = f (Multiplicative.ofAdd x) := by
    have he : (j k).val.1 = 1 := congrArg Units.val ha
    have hh := (hj k).2 x
    change f (Multiplicative.ofAdd ((j k).val.1 * x.1, (j k).val.2 * x.2)) = _
    rw [he, one_mul]
    exact hh
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← hq k]
  change adelicTheta f (classOf (j k) * classOf a) = adelicTheta f (classOf a)
  rw [← QuotientGroup.mk_mul, adelicTheta_mk, adelicTheta_mk]
  apply tsum_congr
  intro ξ
  rw [Units.val_mul, mul_left_comm]
  apply hx

open Topology in
open scoped ContDiff in
/-- On an elementary quotient, descend just those family members which are constant on the
fibres. Differentiating the invariance identity keeps every derivative in this subfamily.
The same derivative index works across all discrete fibres of the elementary cover. -/
private theorem theta_elementary_family {X I : Type*} [CommGroup X] [TopologicalSpace X]
    {m n r : ℕ} {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (p : X →ₜ* Multiplicative (ElementaryLieGroup m n r B)) (hp : IsQuotientMap p)
    (Φ : I → X → ℂ) (hc : ∀ i, Continuous (Φ i))
    (hdir : ∀ v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      ∃ u : Multiplicative ℝ →ₜ* X,
        (∀ t : ℝ, p (u (Multiplicative.ofAdd t)) = Multiplicative.ofAdd (elementaryCover (t • v) 0 0)) ∧
        ∀ i, ∃ j, ∀ g, HasDerivAt (fun t : ℝ ↦ Φ i (u (Multiplicative.ofAdd t) * g)) (Φ j g) 0)
    (hb : ∀ (i : I) (α : Fin m → ℕ) (δ : Fin r → ℕ), ∃ C : ℝ, ∀ g : X,
      ‖((∏ k, (((p g).toAdd.1 k : ℝ) : ℂ) ^ α k) * (∏ k, (((p g).toAdd.2.2.1 k : ℤ) : ℂ) ^ δ k)) * Φ i g‖ ≤ C)
    (i₀ : I) (hi₀ : ∀ x y, p x = p y → Φ i₀ x = Φ i₀ y) :
    ∃ s : elementarySchwartzSubmodule m n r B, ∀ g : X, s.val (p g).toAdd = Φ i₀ g := by
  classical
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := {i : I // ∀ x y, p x = p y → Φ i x = Φ i y}
  let s (i : J) (z : ElementaryLieGroup m n r B) := Φ i.val (hp.surjective (Multiplicative.ofAdd z)).choose
  have hs (i : J) (g : X) : s i (p g).toAdd = Φ i.val g := i.property _ _ (hp.surjective (p g)).choose_spec
  have hcs (i : J) : Continuous (s i) := by
    change Continuous (fun z : Multiplicative (ElementaryLieGroup m n r B) ↦ s i z.toAdd)
    apply hp.continuous_iff.mpr
    rw [show (fun z : Multiplicative (ElementaryLieGroup m n r B) ↦ s i z.toAdd) ∘ p = Φ i.val from funext (hs i)]
    exact hc i.val
  let φ (i : J) (b : (Fin r → ℤ) × B) (x : E) := s i (elementaryCover x b.1 b.2)
  have hφ (i : J) (b : (Fin r → ℤ) × B) : Continuous (φ i b) := by
    apply (hcs i).comp
    exact continuous_fst.prodMk ((continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)).prodMk continuous_const)
  have hd (v : E) (i : J) : ∃ j : J, ∀ b x,
      HasDerivAt (fun t : ℝ ↦ φ i b (x + t • v)) (φ j b x) 0 := by
    obtain ⟨u, hu, h⟩ := hdir v
    obtain ⟨j, hj⟩ := h i.val
    have hInv : ∀ x y, p x = p y → Φ j x = Φ j y := by
      intro x y he
      have hxy : (fun t : ℝ ↦ Φ i.val (u (Multiplicative.ofAdd t) * x)) = fun t : ℝ ↦ Φ i.val (u (Multiplicative.ofAdd t) * y) :=
        funext fun t ↦ i.property _ _ (by rw [map_mul, map_mul, he])
      exact (hxy ▸ hj x).unique (hj y)
    let d : J := ⟨j, hInv⟩
    refine ⟨d, fun b x ↦ ?_⟩
    obtain ⟨z, hz⟩ := hp.surjective (Multiplicative.ofAdd (elementaryCover x b.1 b.2))
    have heq (t : ℝ) : p (u (Multiplicative.ofAdd t) * z) = Multiplicative.ofAdd (elementaryCover (x + t • v) b.1 b.2) := by
      rw [map_mul, hu, hz]
      change elementaryCover (t • v) 0 0 + elementaryCover x b.1 b.2 = _
      have hcov := map_add (elementaryCoverZeroHom (r := r) (F := B)) (t • v) x
      rw [add_comm x]
      exact Prod.ext rfl (Prod.ext (congrArg (fun w : ElementaryLieGroup m n r B ↦ w.2.1) hcov).symm (zero_add _))
    have hfun (t : ℝ) : φ i b (x + t • v) = Φ i.val (u (Multiplicative.ofAdd t) * z) :=
      (congrArg (fun w : Multiplicative (ElementaryLieGroup m n r B) ↦ s i w.toAdd) (heq t).symm).trans (hs i _)
    have hval : φ d b x = Φ j z :=
      (congrArg (fun w : Multiplicative (ElementaryLieGroup m n r B) ↦ s d w.toAdd) hz.symm).trans (hs d _)
    simpa only [hfun, hval] using hj z
  choose D hD using hd
  obtain ⟨hsm, hder⟩ := contDiff_family_of_hasDerivAt_lines φ D hφ (fun i b x v ↦ hD v i b x)
  let i' : J := ⟨i₀, hi₀⟩
  refine ⟨⟨s i', fun a b ↦ hsm i' (a, b), fun idx ↦ ?_⟩, hs i'⟩
  let directions : List E := (List.ofFn (fun k : Fin m ↦ List.replicate (idx.2.1 k) (EuclideanSpace.single k 1, 0))).flatten ++
    (List.ofFn (fun k : Fin n ↦ List.replicate (idx.2.2.1 k) (0, EuclideanSpace.single k 1))).flatten
  obtain ⟨j, hj⟩ := hder directions.length directions.get i'
  obtain ⟨C, hC⟩ := hb j.val idx.1 idx.2.2.2
  refine lt_of_le_of_lt (iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
  obtain ⟨g, hg⟩ := hp.surjective (Multiplicative.ofAdd (elementaryCover x a b))
  have he : elementaryPartial (s i') idx.2.1 idx.2.2.1 x a b = s j (elementaryCover x a b) := hj (a, b) x
  have hv := hC g
  rw [← hs j g, hg] at hv
  rw [he]
  exact (show (‖_‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖_‖ from (ENNReal.ofReal_eq_coe_nnreal _).symm).trans_le (ENNReal.ofReal_le_ofReal hv)

/-- Each real or integer coordinate on the quotient is a real homomorphism. When they factor
through one logarithmic coordinate, its moment bounds control every coordinate monomial. -/
private theorem theta_coordinate_weights {X I : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    {m n r : ℕ} {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (p : X →ₜ* Multiplicative (ElementaryLieGroup m n r B))
    (l : X →ₜ* Multiplicative ℝ)
    (hfac : ∀ u : X →ₜ* Multiplicative ℝ, ∃ c : ℝ, ∀ x, (u x).toAdd = c * (l x).toAdd)
    (Φ : I → X → ℂ) (hb : ∀ i (k : ℕ), ∃ C : ℝ, ∀ x, |(l x).toAdd| ^ k * ‖Φ i x‖ ≤ C)
    (i : I) (α : Fin m → ℕ) (δ : Fin r → ℕ) : ∃ C : ℝ, ∀ g : X,
      ‖((∏ k, (((p g).toAdd.1 k : ℝ) : ℂ) ^ α k) * (∏ k, (((p g).toAdd.2.2.1 k : ℤ) : ℂ) ^ δ k)) * Φ i g‖ ≤ C := by
  classical
  have hc := continuous_toAdd.comp p.continuous
  let u (k : Fin m) : X →ₜ* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((p x).toAdd.1 k)
      continuous_toFun := (PiLp.continuous_apply 2 _ k).comp hc.fst
      map_one' := by rw [map_one]; rfl
      map_mul' x y := by rw [map_mul]; rfl }
  let v (k : Fin r) : X →ₜ* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (((p x).toAdd.2.2.1 k : ℤ) : ℝ)
      continuous_toFun := (continuous_of_discreteTopology (f := ((↑) : ℤ → ℝ))).comp ((continuous_apply k).comp hc.snd.snd.fst)
      map_one' := by rw [map_one]; exact (Int.cast_zero : ((0 : ℤ) : ℝ) = 0)
      map_mul' x y := by rw [map_mul]; exact (Int.cast_add ((p x).toAdd.2.2.1 k) ((p y).toAdd.2.2.1 k) (R := ℝ)) }
  choose c hcr using fun k ↦ hfac (u k)
  choose d hcd using fun k ↦ hfac (v k)
  let A := (∏ k, (c k : ℂ) ^ α k) * (∏ k, (d k : ℂ) ^ δ k)
  obtain ⟨C, hC⟩ := hb i ((∑ k, α k) + (∑ k, δ k))
  refine ⟨‖A‖*C, fun g ↦ ?_⟩
  have h₁ (k) : (((p g).toAdd.1 k : ℝ) : ℂ) = (c k : ℂ) * ((l g).toAdd : ℂ) := by exact_mod_cast hcr k g
  have h₂ (k) : (((p g).toAdd.2.2.1 k : ℤ) : ℂ) = (d k : ℂ) * ((l g).toAdd : ℂ) := by
    have he := congrArg Complex.ofReal (hcd k g)
    change (((((p g).toAdd.2.2.1 k : ℤ) : ℝ)) : ℂ) = ↑(d k * (l g).toAdd) at he
    exact_mod_cast he
  have he : ((∏ k, (((p g).toAdd.1 k : ℝ) : ℂ) ^ α k) * (∏ k, (((p g).toAdd.2.2.1 k : ℤ) : ℂ) ^ δ k)) =
      A * ((l g).toAdd : ℂ) ^ ((∑ k, α k) + (∑ k, δ k)) := by
    simp only [h₁, h₂, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, A]
    ring
  rw [he, mul_assoc, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact hC g

private theorem theta_continuous_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const

private def theta_cover_line {m n r : ℕ} {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Multiplicative ℝ →ₜ* Multiplicative (ElementaryLieGroup m n r B) :=
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let c := elementaryCoverZeroHom (m := m) (n := n) (r := r) (F := B)
  ⟨(c.comp (LinearMap.toSpanSingleton ℝ E v).toAddMonoidHom).toMultiplicative,
   show Continuous (fun t : ℝ ↦ c (t • v)) from elementaryCoverZeroHom_continuous_isOpenMap.1.comp
     (theta_continuous_line v)⟩

open Topology in
/-- Realize a kernel-invariant function on a single elementary stage of a group split over
the positive reals. Compactness of the norm kernel controls the polynomial weights, and
one - parameter subgroups lift through the compact structural kernel. -/
private theorem theta_on_split_group {X I : Type*} [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] (n : X →* ℝ≥0ˣ) (hn : Continuous n)
    (τ : ℝ≥0ˣ →ₜ* X) (hτ : RightInverse τ n) (hp : IsProperMap n)
    (K : Subgroup X) (hK : IsCompact (K : Set X)) (hgood : IsBruhatGoodSubgroup K)
    (Φ : I → X → ℂ) (hΦ : ∀ i, Continuous (Φ i))
    (hbound : ∀ i (k : ℕ), ∃ C : ℝ, ∀ g, |(logNormHom n hn g).toAdd| ^ k * ‖Φ i g‖ ≤ C)
    (hder : ∀ u : LCATopologicalLie X, ∀ i, ∃ j, ∀ g,
      HasDerivAt (fun t : ℝ ↦ Φ i (u (Multiplicative.ofAdd t) * g)) (Φ j g) 0)
    (i₀ : I) (hinv : ∀ k : K, ∀ g, Φ i₀ (k.val * g) = Φ i₀ g) :
    Φ i₀ ∈ schwartzBruhatSubmodule X := by
  classical
  have hk : IsCompact (n.ker : Set X) := hp.isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ)))
  have hgen := compactlyGenerated_of_split (H := X) n τ hτ hk
  let a := topWithKernel (H := X) hgen K hgood
  let e := Classical.choice a.elementary
  let A := topQuotEquiv (H := X) hgen K hgood
  let Z := ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor
  let E := EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim)
  let q : X →ₜ* X ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  let B : X ⧸ K ≃ₜ* Multiplicative Z := A.symm.trans e.equiv
  let p := (B : X ⧸ K →ₜ* Multiplicative Z).comp q
  have hp : IsQuotientMap p := B.toHomeomorph.isQuotientMap.comp (QuotientGroup.isQuotientMap_mk K)
  have hdir (v : E) : ∃ u : Multiplicative ℝ →ₜ* X,
      (∀ t : ℝ, p (u (Multiplicative.ofAdd t)) = Multiplicative.ofAdd (elementaryCover (t • v) 0 0)) ∧
      ∀ i, ∃ j, ∀ g, HasDerivAt (fun t : ℝ ↦ Φ i (u (Multiplicative.ofAdd t) * g)) (Φ j g) 0 := by
    let L : Multiplicative ℝ →ₜ* Multiplicative Z := theta_cover_line v
    let d := (B.symm : Multiplicative Z →ₜ* X ⧸ K).comp L
    obtain ⟨u, hu⟩ := oneParameterMap_quotient_surjective (X := X) K hK (Additive.ofMul d)
    refine ⟨u.toMul, fun t ↦ ?_, fun i ↦ ?_⟩
    · have hq (t) : q (u.toMul t) = B.symm (L t) := congrArg (fun z : OneParameterSpace (X ⧸ K) ↦ z.toMul t) hu
      change B (q _) = _
      rw [hq, B.apply_symm_apply]
      rfl
    · exact hder u.toMul i
  let r := τ.comp (posExpEquiv : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  have hr : RightInverse r (logNormHom n hn) := fun t ↦ (congrArg posExpEquiv.symm (hτ (posExpEquiv t))).trans (posExpEquiv.symm_apply_apply t)
  have hfac := realHom_factors (G := X) (logNormHom n hn) r hr (logNorm_compact_kernel (X := X) n hn hk)
  have hb := theta_coordinate_weights p (logNormHom n hn) hfac Φ hbound
  have hInv (x y : X) (he : p x = p y) : Φ i₀ x = Φ i₀ y := by
    have hxy : x / y ∈ K := QuotientGroup.eq_iff_div_mem.mp (show q x = q y from B.injective he)
    simpa only [div_mul_cancel] using hinv ⟨x / y, hxy⟩ y
  obtain ⟨s, hs⟩ := theta_elementary_family p hp Φ hΦ hdir hb i₀ hInv
  apply Submodule.mem_iSup_of_mem a
  apply Submodule.mem_iSup_of_mem e
  refine ⟨s, funext fun x ↦ ?_⟩
  let z : a.val.1 := ⟨x, Subgroup.mem_top _⟩
  have hz : A (QuotientGroup.mk z) = q x := rfl
  have he : p x = e.equiv (QuotientGroup.mk z) := by
    change e.equiv (A.symm (q x)) = _
    rw [← hz, A.symm_apply_apply]
  exact (stageRealization_of_mem a e s x (Subgroup.mem_top _)).trans ((congrArg (fun t : Multiplicative Z ↦ s.val t.toAdd) he.symm).trans (hs x))

private theorem hasDerivAt_of_exp_quotient (v : ℝ → ℂ) (d : ℂ)
    (h : Tendsto (fun t : ℝ ↦ (v t - v 0) / ((Real.exp t : ℂ) - 1)) (𝓝[≠] 0) (𝓝 d)) :
    HasDerivAt v d 0 := by
  have hs : Tendsto (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1) / (t : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    have hh := (Complex.continuous_ofReal.tendsto _).comp (Real.hasDerivAt_exp 0).tendsto_slope
    simpa [slope_def_field, Function.comp_def] using hh
  rw [hasDerivAt_iff_tendsto_slope, ← mul_one d]
  apply (h.mul hs).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (Real.exp t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show Real.exp t ≠ 1 by simpa using (show t ≠ 0 from ht)))
  simp only [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- Reparametrize the positive-real theta difference quotient by exponential time. -/
private theorem theta_orbit_derivative (γ : Multiplicative ℝ →ₜ* 𝕀[F])
    (f : SchwartzBruhat (Multiplicative 𝔸[F])) (g : C[F]) :
    HasDerivAt (fun t : ℝ ↦ adelicTheta f (classOf (γ (Multiplicative.ofAdd t)) * g))
      (adelicTheta (adeleDirectionalDeriv (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f) g) 0 := by
  let E (t : ℝ) := posExpEquiv (Multiplicative.ofAdd t)
  have h0 : E 0 = 1 := posExpEquiv.map_one
  have hlim : Tendsto E (𝓝[≠] 0) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h0 ▸ (posExpEquiv.continuous.comp continuous_ofAdd).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun he ↦ hs ((posExpEquiv.injective (he.trans h0.symm)) : s = 0)
  have hθ := (adelicTheta_directionalDeriv (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f g).comp hlim
  apply hasDerivAt_of_exp_quotient
  refine hθ.congr' (.of_forall fun t ↦ ?_)
  have hγ : γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _) (E t) = γ (Multiplicative.ofAdd t) :=
    congrArg γ (posExpEquiv.symm_apply_apply _)
  have hz : classOf (γ (Multiplicative.ofAdd (0 : ℝ))) * g = g := by
    change classOf (γ 1) * g = g
    exact (congrArg (fun x : 𝕀[F] ↦ classOf x * g) γ.map_one).trans (one_mul g)
  simp only [Function.comp_apply, hγ, hz]
  rfl

private def thetaLog (F : Type*) [Field F] [NumberField F] : C[F] →ₜ* Multiplicative ℝ :=
  logNormHom (X := C[F]) (ideleClassNorm F) (isProperMap_ideleClassNorm F).continuous

private theorem thetaLog_apply (g : C[F]) : ((thetaLog F) g).toAdd = Real.log (((ideleClassNorm F g).val : ℝ)) :=
  (Real.log_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F g)))).symm

private def thetaTwist (a : ℝ) (f : SchwartzBruhat (Multiplicative 𝔸[F])) (g : C[F]) : ℂ :=
  (Real.exp (a * ((thetaLog F) g).toAdd) : ℂ) * adelicTheta f g

private theorem thetaTwist_continuous (a : ℝ) (f : SchwartzBruhat (Multiplicative 𝔸[F])) :
    Continuous (thetaTwist a f) :=
  (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_toAdd.comp (thetaLog F).continuous)).rexp)).mul (adelicTheta f).continuous

private theorem hasDerivAt_exp_affine_mul {v : ℝ → ℂ} {d : ℂ} (hv : HasDerivAt v d 0) (c b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.exp (c * t + b) : ℂ) * v t) (↑(Real.exp b) * ((c : ℂ) * v 0 + d)) 0 := by
  have hw : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t + b)) (Real.exp b * c) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul c).add_const b).exp
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hw).mul hv
  convert h using 1
  · rfl
  change ↑(Real.exp b) * ((c : ℂ) * v 0 + d) = (↑(Real.exp b * c) : ℂ) * v 0 + ↑(Real.exp (c * 0 + b)) * d
  rw [mul_zero, zero_add, Complex.ofReal_mul]
  ring

/-- Differentiating the real twist adds a scalar multiple of the original polar test to its
adelic directional derivative. Both terms belong to the polar subspace. -/
private theorem thetaTwist_derivative (a : ℝ) (γ : Multiplicative ℝ →ₜ* 𝕀[F])
    (f : adelePolarSubspace F) : ∃ d : adelePolarSubspace F, ∀ g : C[F],
      HasDerivAt (fun t : ℝ ↦ thetaTwist (F := F) a f.val (classOf (γ (Multiplicative.ofAdd t)) * g)) (thetaTwist (F := F) a d.val g) 0 := by
  let q : 𝕀[F] →ₜ* C[F] := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let u := (thetaLog F).comp (q.comp γ)
  let c := a * (u (Multiplicative.ofAdd 1)).toAdd
  let γ' := γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)
  let d := adeleDirectionalDeriv (F := F) γ' f.val
  have hd : d ∈ adelePolarSubspace F := adeleDirectionalDeriv_preserves_polarSubspace γ' f.property
  refine ⟨⟨(c : ℂ) • f.val + d, (adelePolarSubspace F).add_mem ((adelePolarSubspace F).smul_mem _ f.property) hd⟩, fun g ↦ ?_⟩
  let L := ((thetaLog F) g).toAdd
  let v (t : ℝ) := adelicTheta (F := F) f.val (classOf (γ (Multiplicative.ofAdd t)) * g)
  have hv : HasDerivAt v (adelicTheta (F := F) d g) 0 := theta_orbit_derivative (F := F) γ f.val g
  have h0 : v 0 = adelicTheta (F := F) f.val g := by
    change adelicTheta (F := F) f.val (q (γ 1) * g) = _
    exact congrArg (adelicTheta (F := F) f.val) ((congrArg (fun x : 𝕀[F] ↦ q x * g) γ.map_one).trans
      ((congrArg (fun x : C[F] ↦ x * g) q.map_one).trans (one_mul g)))
  have heq (t : ℝ) : a * ((thetaLog F) (classOf (γ (Multiplicative.ofAdd t)) * g)).toAdd = c * t + a * L := by
    rw [map_mul, toAdd_mul]
    change a * ((u (Multiplicative.ofAdd t)).toAdd + L) = _
    rw [lcaTopologicalLie_real]
    dsimp [c]
    ring
  have ht (t : ℝ) : thetaTwist (F := F) a f.val (classOf (γ (Multiplicative.ofAdd t)) * g) =
      (Real.exp (c * t + a * L) : ℂ) * v t := congrArg (fun r : ℝ ↦ (Real.exp r : ℂ) * v t) (heq t)
  have hθ := adelicTheta_isLinear (F := F)
  have hd' : adelicTheta (F := F) ((c : ℂ) • f.val + d) g = (c : ℂ) * v 0 + adelicTheta (F := F) d g := by
    exact (congrArg (fun h : C(C[F], ℂ) ↦ h g) (hθ.map_add _ _)).trans
      (congrArg (fun h : C(C[F], ℂ) ↦ h g + adelicTheta (F := F) d g) (hθ.map_smul _ _)
        |>.trans (congrArg (fun z : ℂ ↦ (c : ℂ) * z + adelicTheta (F := F) d g) h0.symm))
  exact ((funext ht).symm ▸ (hasDerivAt_exp_affine_mul hv c (a * L))).congr_deriv
    (congrArg (fun z : ℂ ↦ (Real.exp (a * L) : ℂ) * z) hd'.symm)

/-- Lift an idele-class direction through the covering by ideles. -/
private theorem theta_class_derivative (w : ℝ) :
    ∀ u : LCATopologicalLie C[F], ∀ i : adelePolarSubspace F, ∃ j : adelePolarSubspace F, ∀ g : C[F],
      HasDerivAt (fun t : ℝ ↦ thetaTwist (F := F) w i.val (u (Multiplicative.ofAdd t) * g)) (thetaTwist (F := F) w j.val g) 0 := by
  let N := IdeleGroup.principalSubgroup (𝓞 F) F
  let π : 𝕀[F] →ₜ* C[F] := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hcov : IsCoveringMap π := (N.isQuotientCoveringMap ((ideleGroup_quotient.{_, 0} F).2.2.1)).isCoveringMap
  intro u i
  have lift := oneParameterMap_surjective_of_covering (G := 𝕀[F]) (H := C[F]) π hcov (Additive.ofMul u)
  let γ := lift.choose
  have hγ := lift.choose_spec
  have hπ (t) : π (γ.toMul t) = u t := congrArg (fun z : OneParameterSpace C[F] ↦ z.toMul t) hγ
  have deriv := thetaTwist_derivative (F := F) w γ.toMul i
  refine ⟨deriv.choose, fun g ↦ ?_⟩
  have he : (fun t : ℝ ↦ thetaTwist (F := F) w i.val (π (γ.toMul (Multiplicative.ofAdd t)) * g)) =
      (fun t : ℝ ↦ thetaTwist (F := F) w i.val (u (Multiplicative.ofAdd t) * g)) :=
    funext fun t ↦ congrArg (fun z : C[F] ↦ thetaTwist (F := F) w i.val (z * g)) (hπ _)
  exact Eq.mp (congrArg (fun v : ℝ → ℂ ↦ HasDerivAt v (thetaTwist (F := F) w deriv.choose.val g) 0) he) (deriv.choose_spec g)

/-- Two-sided exponential bounds on the tails absorb any real twist and any logarithmic
moment. Properness bounds the remaining compact band. -/
private theorem log_weight_of_all_exp_rates {X : Type*} [TopologicalSpace X]
    (L : X → ℝ) (hL : IsProperMap L) (f : X → ℂ) (hf : Continuous f)
    (h : ∀ N : ℕ, ∃ C T : ℝ, 0 < C ∧ ∀ x, T < |L x| →
      ‖f x‖ ≤ C * Real.exp (-(N : ℝ) * |L x|)) (w : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ x, |L x| ^ k * ‖(Real.exp (w * L x) : ℂ) * f x‖ ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) + |w|)
  obtain ⟨C, T, hC, ht⟩ := h N
  let V (x : X) := |L x| ^ k * ‖(Real.exp (w * L x) : ℂ) * f x‖
  have hc : Continuous V := (hL.continuous.abs.pow k).mul
    (((Complex.continuous_ofReal.comp (continuous_const.mul hL.continuous).rexp).mul hf).norm)
  obtain ⟨B, hB⟩ := (hL.isCompact_preimage (isCompact_Icc (a := -T) (b := T))).bddAbove_image hc.continuousOn
  refine ⟨max C B, fun x ↦ ?_⟩
  by_cases hx : |L x| ≤ T
  · exact (hB (mem_image_of_mem V (show x ∈ L ⁻¹' Icc (-T) T from abs_le.mp hx))).trans (le_max_right _ _)
  have hpow : |L x| ^ k ≤ Real.exp ((k : ℝ) * |L x|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [Real.add_one_le_exp (|L x|)]) _
  have he : w * L x ≤ |w| * |L x| := (le_abs_self _).trans_eq (abs_mul _ _)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  calc
    _ ≤ (Real.exp ((k : ℝ) * |L x|) * Real.exp (w * L x)) * (C * Real.exp (-(N : ℝ) * |L x|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (ht x (lt_of_not_ge hx)) (norm_nonneg _) (by positivity)
    _ = C * Real.exp (((k : ℝ) * |L x| + w * L x) + (-(N : ℝ) * |L x|)) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr hN.le) (abs_nonneg (L x))])) hC.le
    _ ≤ max C B := by simp

private theorem isProperMap_thetaLog (F : Type*) [Field F] [NumberField F] :
    IsProperMap (fun g : C[F] ↦ ((thetaLog F) g).toAdd) :=
  posExpEquiv.symm.toHomeomorph.isProperMap.comp (isProperMap_ideleClassNorm F)

private theorem theta_exp_estimate (f : adelePolarSubspace F) (N : ℕ) :
    ∃ C T : ℝ, 0 < C ∧ ∀ g : C[F], T < |((thetaLog F) g).toAdd| →
      ‖adelicTheta (F := F) f.val g‖ ≤ C * Real.exp (-(N : ℝ) * |((thetaLog F) g).toAdd|) := by
  have hf := (mem_adelePolarSubspace (F := F) f.val).mp f.property
  obtain ⟨C, hC, hdec⟩ := adelicTheta_decay_both (F := F) f.val hf.1 hf.2 N
  refine ⟨C, 1, hC, fun g _ ↦ ?_⟩
  simpa only [thetaLog_apply] using hdec g

private theorem thetaTwist_log_bound (a : ℝ) (f : adelePolarSubspace F) (k : ℕ) :
    ∃ C : ℝ, ∀ g : C[F], |((thetaLog F) g).toAdd| ^ k * ‖thetaTwist (F := F) a f.val g‖ ≤ C :=
  log_weight_of_all_exp_rates _ (isProperMap_thetaLog F) (adelicTheta (F := F) f.val)
    (adelicTheta (F := F) f.val).continuous (theta_exp_estimate f) a k

private theorem thetaTwist_invariant (w : ℝ) (f : SchwartzBruhat (Multiplicative 𝔸[F]))
    (K : Subgroup C[F]) (hK : IsCompact (K : Set C[F])) (hfixed : ∀ k : K, ∀ g : C[F],
      adelicTheta (F := F) f (k.val * g) = adelicTheta (F := F) f g) :
    ∀ k : K, ∀ g : C[F], thetaTwist (F := F) w f (k.val * g) = thetaTwist (F := F) w f g := by
  intro k g
  have hlog : thetaLog F k.val = 1 := compact_killed_by_real (G := C[F]) K hK (thetaLog F) k.property
  have hL : ((thetaLog F) (k.val * g)).toAdd = ((thetaLog F) g).toAdd := congrArg Multiplicative.toAdd
    (((thetaLog F).map_mul _ _).trans ((congrArg (fun z : Multiplicative ℝ ↦ z * thetaLog F g) hlog).trans (one_mul _)))
  exact congrArg₂ (fun t : ℝ ↦ fun z : ℂ ↦ (Real.exp (w * t) : ℂ) * z) hL (hfixed k g)

private theorem theta_norm_section (F : Type*) [Field F] [NumberField F] :
    ∃ τ : ℝ≥0ˣ →ₜ* C[F], RightInverse τ (ideleClassNorm F) := by
  have h := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.2.1
  exact ⟨⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2⟩

private theorem theta_fixed_stage (w : ℝ) (i : adelePolarSubspace F) (K : Subgroup C[F])
    (hK : IsCompact (K : Set C[F])) (hgood : IsBruhatGoodSubgroup (G := C[F]) K)
    (hinv : ∀ k : K, ∀ g : C[F], thetaTwist (F := F) w i.val (k.val * g) = thetaTwist (F := F) w i.val g) :
    thetaTwist (F := F) w i.val ∈ schwartzBruhatSubmodule C[F] := by
  let s := theta_norm_section F
  let Φ (i : adelePolarSubspace F) := thetaTwist (F := F) w i.val
  have hbound (i : adelePolarSubspace F) (k : ℕ) : ∃ C : ℝ, ∀ g : C[F],
      |(logNormHom (X := C[F]) (ideleClassNorm F) (isProperMap_ideleClassNorm F).continuous g).toAdd| ^ k * ‖Φ i g‖ ≤ C := by
    exact thetaTwist_log_bound (F := F) w i k
  with_reducible
    exact theta_on_split_group (X := C[F]) (I := adelePolarSubspace F) (ideleClassNorm F)
      (isProperMap_ideleClassNorm F).continuous s.choose s.choose_spec (isProperMap_ideleClassNorm F)
      K hK hgood Φ (fun i ↦ thetaTwist_continuous (F := F) w i.val) hbound
      (theta_class_derivative (F := F) w) i hinv

open Topology in
private theorem theta_all_twists (f : SchwartzBruhat (Multiplicative 𝔸[F])) (hf : f ∈ adelePolarSubspace F) (w : ℝ) :
    thetaTwist (F := F) w f ∈ schwartzBruhatSubmodule C[F] := by
  classical
  have fixed := theta_stable_kernel (F := F) f
  let K := fixed.choose
  have hK := fixed.choose_spec.1
  have hgood := fixed.choose_spec.2.1
  have hfixed := fixed.choose_spec.2.2
  exact theta_fixed_stage (F := F) w ⟨f, hf⟩ K hK hgood (thetaTwist_invariant (F := F) w f K hK hfixed)

end PolarTheta

/-- Paper: Remark 10.2.0.1, p. 556. Theta sends a polar test into the test space of
the two-sided Fourier–Mellin transform on the idele class group. -/
theorem adelicTheta_mem_modulatedExponentialDecay_of_polar
    (f : SchwartzBruhat (Multiplicative 𝔸[F])) (_hf : f ∈ adelePolarSubspace F) :
    (adelicTheta (F := F) f : C[F] → ℂ) ∈ modulatedExponentialDecaySubmodule m[F] univ := by
  simp only [modulatedExponentialDecaySubmodule, Submodule.mem_iInf, Submodule.mem_comap]
  intro w
  convert theta_all_twists (F := F) f _hf w.val using 1
  ext g
  change ((↑((ideleClassNorm F g).val) ^ w.val : ℝ) : ℂ) * adelicTheta f g = _
  rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _))]
  simp only [thetaTwist, thetaLog_apply, mul_comm]

-- The canonical measure in §D.2 takes second countability as a typeclass argument.
variable [SecondCountableTopology C[F]]

/-- Paper: Remark 10.2.0.1, p. 556. The idele class Tamagawa measure is the canonical
modulated Haar measure times the Tamagawa mass of the norm-one classes. -/
theorem ideleClassTamagawaMeasure_eq_smul_canonical :
    ideleClassTamagawaMeasure F =
      (normOneIdeleClassTamagawaMeasure F) univ • canonicalModulatedHaar m[F] hm[F] := by
  let K := (ideleClassNorm F).ker
  let Q := C[F] ⧸ K
  let μC := ideleClassTamagawaMeasure F
  let μ₁ := normOneIdeleClassTamagawaMeasure F
  have hV := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec
  have hW := hV.2.2.2.2.2.2
  obtain ⟨hKc, hKcpt, hK₂, -⟩ := ideleClassGroup_finiteness F
  have : CompactSpace K := hKcpt
  have : μC.IsHaarMeasure := hV.2.2.1.1
  have : μC.Regular := hV.2.2.1.2.1
  have : μ₁.IsHaarMeasure := hV.2.2.2.1
  have : μ₁.Regular := hV.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hn, hsurj, ⟨s, hs, hsn⟩, -⟩ := ideleGroup_quotient.{_, 0} F
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SFinite (positiveRealHaar : Measure ℝ≥0ˣ) := by unfold positiveRealHaar; infer_instance
  -- The band of norms between 1 and e has `dt/t`-mass one.
  let S : Set ℝ≥0ˣ := {t | ((t.val : ℝ≥0) : ℝ) ∈ Icc 1 (Real.exp 1)}
  have hSm : MeasurableSet S :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable measurableSet_Icc
  have hPRS : positiveRealHaar S = 1 := by
    let T : ℝ≥0ˣ := Units.mk0 (Real.exp 1).toNNReal (by positivity)
    have hT : ((T.val : ℝ≥0) : ℝ) = Real.exp 1 := Real.coe_toNNReal _ (Real.exp_pos 1).le
    have h := positiveRealHaar_interval T (by rw [hT]; exact Real.one_le_exp zero_le_one)
    rw [hT, Real.log_exp, ENNReal.ofReal_one] at h
    exact h
  let B : Set C[F] := ideleClassNorm F ⁻¹' S
  have hBm : MeasurableSet B := (hn.measurable) hSm
  -- The canonical measure gives the band mass one.
  have : CompactSpace m[F].toMonoidHom.ker := isCompact_iff_compactSpace.mp hm[F].isCompact_ker
  obtain ⟨τ', hτ'⟩ := hm[F].exists_section
  let r : ℝ≥0ˣ →ₜ* m[F].toMonoidHom.range :=
    ⟨(MonoidHom.id ℝ≥0ˣ).codRestrict _ fun t ↦ hsurj t, continuous_id.subtype_mk _⟩
  let τ : ℝ≥0ˣ →ₜ* C[F] := τ'.comp r
  have hτ : RightInverse τ m[F] := fun t ↦ hτ' (r t)
  let μ₀ : Measure m[F].toMonoidHom.ker := Measure.haarMeasure ⊤
  have hcan := canonicalModulatedHaar_eq_map_prod m[F] hm[F] τ hτ μ₀ Measure.haarMeasure_self
  have hφ : Continuous fun z : m[F].toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : C[F]) * τ z.2 := by fun_prop
  have hcanB : canonicalModulatedHaar m[F] hm[F] B = 1 := by
    rw [hcan, Measure.map_apply hφ.measurable hBm]
    have hpre : (fun z : m[F].toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : C[F]) * τ z.2) ⁻¹' B =
        univ ×ˢ S := by
      ext ⟨k, t⟩
      have hk : ideleClassNorm F (k : C[F]) = 1 := k.property
      change ideleClassNorm F ((k : C[F]) * τ t) ∈ S ↔ _
      rw [map_mul, hk, one_mul, show ideleClassNorm F (τ t) = t from hτ t]
      simp
    rw [hpre, Measure.prod_prod, show μ₀ univ = 1 from Measure.haarMeasure_self, one_mul, hPRS]
  -- Weil's formula computes the class measure of the band.
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let e₀ := QuotientGroup.quotientKerEquivOfRightInverse (ideleClassNorm F) s hsn
  let e : Q ≃ₜ* ℝ≥0ˣ :=
    { e₀ with
      continuous_toFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr hn
      continuous_invFun := QuotientGroup.continuous_mk.comp hs }
  have he : MeasurableEmbedding (QuotientGroup.kerLift (ideleClassNorm F)) :=
    e.toHomeomorph.measurableEmbedding
  have hkerLift (q : Q) : QuotientGroup.kerLift (ideleClassNorm F) q = ideleClassNorm F q.out := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  have hScpt : IsCompact S := by
    let h := Nonneg.unitsHomeomorphPos ℝ
    have hK : IsCompact {y : {x : ℝ // 0 < x} | y.val ∈ Icc 1 (Real.exp 1)} := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      convert isCompact_Icc (a := (1 : ℝ)) (b := Real.exp 1) using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, by linarith [hx.1]⟩, hx, rfl⟩
    have hSeq : S = h ⁻¹' {y | y.val ∈ Icc 1 (Real.exp 1)} := rfl
    rw [hSeq, ← h.image_symm]
    exact hK.image h.symm.continuous
  have hBcpt : IsCompact B := (isProperMap_ideleClassNorm F).isCompact_preimage hScpt
  let f : C[F] → ℂ := B.indicator fun _ ↦ 1
  have hfint : Integrable f μC :=
    (integrable_indicator_iff hBm).mpr (integrableOn_const hBcpt.measure_lt_top.ne)
  have hL1 := (weilQuotientIntegral_L1 K hKc μC μ₁ _ hW hfint).2.2
  let B' : Set Q := QuotientGroup.kerLift (ideleClassNorm F) ⁻¹' S
  have hB'm : MeasurableSet B' := he.measurable hSm
  have hcoset (q : Q) : lcaCosetIntegral K μ₁ f q = (μ₁.real univ : ℂ) * B'.indicator 1 q := by
    have hf (h : K) : f (q.out * (h : C[F])) = f q.out := by
      have hh : ideleClassNorm F (h : C[F]) = 1 := h.property
      simp only [f, B, indicator, mem_preimage, map_mul, hh, mul_one]
    simp only [lcaCosetIntegral, hf, integral_const, Complex.real_smul, measureReal_def]
    congr 1
    simp only [f, B, B', indicator, mem_preimage, hkerLift, Pi.one_apply]
  have hlhs : ∫ x, f x ∂μC = (μC.real B : ℂ) := by
    simp only [f, integral_indicator hBm, setIntegral_const, Complex.real_smul, mul_one]
  have hrhs : ∫ q, lcaCosetIntegral K μ₁ f q
      ∂(positiveRealHaar.comap (QuotientGroup.kerLift (ideleClassNorm F))) =
        (μ₁.real univ : ℂ) := by
    have hdt : (positiveRealHaar.comap (QuotientGroup.kerLift (ideleClassNorm F))).real B' = 1 := by
      have hsurj' : Surjective (QuotientGroup.kerLift (ideleClassNorm F)) := e.surjective
      rw [measureReal_def, he.comap_apply, show QuotientGroup.kerLift (ideleClassNorm F) '' B' = S
        from image_preimage_eq S hsurj', hPRS, ENNReal.toReal_one]
    simp only [hcoset, integral_const_mul]
    erw [integral_indicator hB'm]
    simp only [Pi.one_apply, setIntegral_const, Complex.real_smul, mul_one, hdt,
      Complex.ofReal_one]
  have hμCB : μC B = μ₁ univ := by
    have h : μC.real B = μ₁.real univ := by exact_mod_cast hlhs.symm.trans (hL1.trans hrhs)
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' hBcpt.measure_lt_top.ne (measure_ne_top _ _)] at h
  -- Compare the two Haar measures on the band.
  have : (canonicalModulatedHaar m[F] hm[F]).IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m[F] hm[F]).exists).1
  have hscale := Measure.isMulLeftInvariant_eq_smul μC (canonicalModulatedHaar m[F] hm[F])
  set c := Measure.haarScalarFactor μC (canonicalModulatedHaar m[F] hm[F])
  have hc : (c : ℝ≥0∞) = μ₁ univ := by
    have h := congrArg (fun ν : Measure C[F] ↦ ν B) hscale
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    rw [← hμCB, h, hcanB, mul_one]
  exact hscale.trans (by rw [ENNReal.smul_def, hc])

/-- Paper: Remark 10.2.0.1, p. 556. On the polar subspace the canonical theta integral
converges at every character and computes the entire global Z-function after rescaling. -/
theorem globalIdelicZFunction_eq_canonical_of_vanishing
    (f : SchwartzBruhat (Multiplicative 𝔸[F])) (hf : f ∈ adelePolarSubspace F)
    (c : QuasiCharacter C[F]) :
    let μ := canonicalModulatedHaar m[F] hm[F]
    let V := (normOneIdeleClassTamagawaMeasure F).real univ
    Integrable (fun g ↦ adelicTheta (F := F) f g * c g) μ ∧
      globalIdelicZFunction f c =
        (V : ℂ) * modulatedFourierMellin m[F] univ hm[F] μ
          ⟨adelicTheta f, adelicTheta_mem_modulatedExponentialDecay_of_polar f hf⟩ ⟨c, mem_univ _⟩ := by
  obtain ⟨h₀, hF₀⟩ := (mem_adelePolarSubspace f).mp hf
  have hμ := ideleClassTamagawaMeasure_eq_smul_canonical (F := F)
  have hI := globalThetaMellinIntegral_integrable_of_vanishing f h₀ hF₀ c
  have hZ := congrFun (globalThetaMellinIntegral_eq_continuation_of_vanishing f h₀ hF₀) c
  let V := normOneIdeleClassTamagawaMeasure F univ
  have hV := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure := hV.2.2.2.1
  let : CompactSpace (ideleClassNorm F).ker := isCompact_iff_compactSpace.mp hm[F].isCompact_ker
  have hpos : V ≠ 0 := ne_of_gt (isOpen_univ.measure_pos _ univ_nonempty)
  have hfin : V ≠ ∞ := measure_ne_top _ _
  rw [hμ] at hI
  refine ⟨(integrable_smul_measure hpos hfin).mp hI, ?_⟩
  rw [← hZ, globalThetaMellinIntegral, hμ, integral_smul_measure]
  simp [modulatedFourierMellin, measureReal_def, Complex.real_smul]

/-- Paper: Remark 10.2.0.1, p. 556. On theta classes of tests with vanishing polar data,
the §4.1 quotient transform is represented by the canonical Mellin integral times the norm-one
Tamagawa mass. -/
theorem globalIdelicMellin_eq_canonical_of_vanishing
    (f : SchwartzBruhat (Multiplicative 𝔸[F])) (hf : f ∈ adelePolarSubspace F) :
    let μ := canonicalModulatedHaar m[F] hm[F]
    let V := (normOneIdeleClassTamagawaMeasure F).real univ
    (globalThetaMellin (F := F) (Submodule.Quotient.mk f)).val =
      Filter.Germ.ofFun (fun c : QuasiCharacter C[F] ↦
        (V : ℂ) * modulatedFourierMellin m[F] univ hm[F] μ
          ⟨adelicTheta f, adelicTheta_mem_modulatedExponentialDecay_of_polar f hf⟩ ⟨c, mem_univ _⟩) := by
  rw [globalThetaMellin_mk, globalIdelicMellin_apply]
  exact congrArg Filter.Germ.ofFun (funext fun c ↦ (globalIdelicZFunction_eq_canonical_of_vanishing f hf c).2)

end Idelic

local notation "verticalPoint" => (fun (b y : ℝ) ↦ (b : ℂ) + (y : ℂ) * Complex.I)
set_option quotPrecheck false in
local notation "logModule" =>
  (fun (m : _ →ₜ* ℝ≥0ˣ) g ↦ Real.log ((m g).val : ℝ))

/-- Paper: Definition 10.2.1.1(1), p. 556. The squared Hilbert norm has weight
exp(2bx) times the binomially weighted sum of the squared logarithmic moments. -/
def lineSobolevDensity (b : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (2 * b * x) * (1 + x ^ 2) ^ N

/-- Paper: Definition 10.2.1.1, p. 556. Expanding the physical weight gives exactly
the binomial coefficient of each squared moment. -/
theorem lineSobolevDensity_binomial (b : ℝ) (N : ℕ) (x : ℝ) :
    lineSobolevDensity b N x = Real.exp (2 * b * x) *
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * x ^ (2 * k) := by
  change Real.exp (2 * b * x) * (1 + x ^ 2) ^ N = _
  rw [add_comm (1 : ℝ), add_pow]
  simp only [one_pow, mul_one, ← pow_mul, mul_comm]

/-- Paper: Definition 10.2.1.1(1), p. 556. With order zero only, the density
is just the squared twist. -/
theorem lineSobolevDensity_order_zero (b x : ℝ) :
    lineSobolevDensity b 0 x = Real.exp (2 * b * x) := by
  simp [lineSobolevDensity]

/-- Paper: Definition 10.2.1.1(1), p. 556. The b-line Sobolev completion in its
weighted L² realization for a logarithmic coordinate and a Haar measure. -/
abbrev LineSobolev {A : Type*} [MeasurableSpace A] (μ : Measure A) (logNorm : A → ℝ)
    (b : ℝ) (N : ℕ) :=
  Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N (logNorm x)))

/-- Paper: Definition 10.2.1.1(1), p. 556. In log radius the scalar completion is
weighted L² for the density exp(2bx)(1+x²)^N against Lebesgue measure. -/
abbrev ScalarLineSobolev (b : ℝ) (N : ℕ) :=
  LineSobolev volume id b N

/-- In weighted L², the squared norm is the integral of the squared modulus against
the density. -/
private theorem weightedL2_norm_eq {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ρ : X → ℝ} (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x)
    (f : Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x))) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * ρ x) ν ∧ ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 * ρ x ∂ν) := by
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ.ennreal_ofReal
  have hflt : ∀ᵐ x ∂ν, ENNReal.ofReal (ρ x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun x ↦ ‖(f : X → ℂ) x‖ ^ 2)
      (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  refine ⟨((integrable_withDensity_iff hdens hflt).1 hint_sq).congr
    (ae_of_all _ fun x ↦ by simp only [ENNReal.toReal_ofReal (hpos x).le]), ?_⟩
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := f)]
  refine congrArg Real.sqrt ?_
  rw [L2.inner_def (f := f) (g := f), ← integral_re (L2.integrable_inner f f)]
  simp_rw [inner_self_eq_norm_sq]
  rw [integral_withDensity_eq_integral_toReal_smul hdens hflt]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hpos x).le, mul_comm]

private theorem scalarDecay_weighted_dense (J : Set ℝ) (c : J) (ρ : ℝ → ℝ)
    (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (T : PositiveRealExponentialDecay J →L[ℂ] SchwartzMap ℝ ℂ)
    (hT : ∀ (f : PositiveRealExponentialDecay J) x, ‖f.val x‖ ^ 2 * ρ x ≤ ‖T f x‖ ^ 2) :
    ∃ j : PositiveRealExponentialDecay J →L[ℂ] Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)),
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : ℝ → ℂ) =ᵐ[volume] f.val := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  have hac : volume ≪ μ := withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  have cont (f : PositiveRealExponentialDecay J) : Continuous f.val := by
    have he : f.val = fun x ↦ (Real.exp (-(c : ℝ) * x) : ℂ) * logExponentialDecayTwist J c f x := by
      funext x
      rw [logExponentialDecayTwist_apply J c f x, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    rw [he]
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (logExponentialDecayTwist J c f).continuous
  have hsq (f : PositiveRealExponentialDecay J) : Integrable (fun x ↦ ‖T f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (T f).continuous.aestronglyMeasurable).1 ((T f).memLp 2)
  have hint (f : PositiveRealExponentialDecay J) :
      Integrable (fun x ↦ ‖f.val x‖ ^ 2 * ρ x) volume :=
    (hsq f).mono' (((cont f).norm.pow 2).mul hρ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le)]; exact hT f x)
  have mem (f : PositiveRealExponentialDecay J) : MemLp f.val 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (cont f).aestronglyMeasurable).2
    apply (integrable_withDensity_iff hρ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (hpos _).le] using hint f
  let L : PositiveRealExponentialDecay J →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun f := (mem f).toLp f.val
      map_add' f g := MemLp.toLp_add (mem f) (mem g)
      map_smul' c f := MemLp.toLp_const_smul c (mem f) }
  have rep (f : PositiveRealExponentialDecay J) : (L f : ℝ → ℂ) =ᵐ[volume] f.val :=
    hac.ae_eq (mem f).coeFn_toLp
  let U := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp T
  have bound (f : PositiveRealExponentialDecay J) : ‖L f‖ ≤ ‖U f‖ := by
    rw [(weightedL2_norm_eq volume hρ.measurable hpos (L f)).2]
    change _ ≤ ‖(T f).toLp 2 volume‖
    rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
    apply Real.rpow_le_rpow (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpos x).le) _ (by positivity)
    refine (integral_congr_ae ?_).le.trans (integral_mono (hint f) (hsq f) (hT f))
    filter_upwards [rep f] with x hx using by rw [hx]
  have hL : Continuous L := by
    apply continuous_of_continuousAt_zero L.toAddMonoidHom
    change Tendsto L (𝓝 0) (𝓝 (L 0))
    rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) bound (by simpa using (U.continuous.tendsto 0).norm)
  refine ⟨⟨L, hL⟩, fun f g h ↦ Subtype.ext (Measure.eq_of_ae_eq
    ((rep f).symm.trans (by change L f = L g at h; rw [h]; exact rep g)) (cont f) (cont g)), ?_, rep⟩
  apply (Lp.dense_hasCompactSupport_contDiff (μ := μ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top).mono
  rintro u ⟨g, hu, hg, hgc⟩
  let f : PositiveRealExponentialDecay J := ⟨g, mem_logExponentialDecaySubmodule_of_hasCompactSupport J hg hgc⟩
  exact ⟨f, Lp.ext ((mem f).coeFn_toLp.trans hu.symm)⟩

private theorem scalarDecay_dense_of_weight_le (J : Set ℝ) (a b : J) (ρ P : ℝ → ℝ)
    (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) (hP : P.HasTemperateGrowth)
    (hle : ∀ x, ρ x ≤ (P x * (Real.exp (a * x) + Real.exp (b * x))) ^ 2) :
    ∃ j : PositiveRealExponentialDecay J →L[ℂ] Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)),
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : ℝ → ℂ) =ᵐ[volume] f.val := by
  let A (d : J) : PositiveRealExponentialDecay J →L[ℂ] SchwartzMap ℝ ℂ :=
    ⟨logExponentialDecayTwist J d, (continuous_apply d).comp
      (positiveRealExponentialDecay_isEmbedding J ⟨a, a.property⟩).continuous⟩
  let T := (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (P x : ℂ))).comp (A a + A b)
  apply scalarDecay_weighted_dense J a ρ hρ hpos T
  intro f x
  change _ ≤ ‖SchwartzMap.smulLeftCLM ℂ (fun x ↦ (P x : ℂ))
    (logExponentialDecayTwist J a f + logExponentialDecayTwist J b f) x‖ ^ 2
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), add_apply,
    logExponentialDecayTwist_apply J a f x, logExponentialDecayTwist_apply J b f x, ← add_mul,
    smul_eq_mul, ← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)

/-- The line density is continuous. -/
private theorem continuous_lineSobolevDensity (b : ℝ) (N : ℕ) :
    Continuous (lineSobolevDensity b N) := by
  unfold lineSobolevDensity
  fun_prop

private theorem lineSobolevPoly_one_le (N : ℕ) (x : ℝ) :
    1 ≤ (1 + x ^ 2) ^ N := one_le_pow₀ (by nlinarith [sq_nonneg x])

private theorem lineSobolevDensity_pos (b : ℝ) (N : ℕ) (x : ℝ) : 0 < lineSobolevDensity b N x :=
  mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (lineSobolevPoly_one_le N x))

/-- Paper: Definition 10.2.1.1(1), p. 556. In the scalar model the weighted integral
gives the norm, and the exponential-decay test profiles have dense image. -/
theorem scalarLineSobolev_dense (b : ℝ) (N : ℕ) :
    ∃ j : PositiveRealExponentialDecay univ →L[ℂ] ScalarLineSobolev b N,
      Injective j ∧ DenseRange j ∧
      ∀ f, (j f : ℝ → ℂ) =ᵐ[volume] f.val ∧
        Integrable (fun x ↦ ‖f.val x‖ ^ 2 * lineSobolevDensity b N x) volume ∧
        ‖j f‖ = Real.sqrt (∫ x, ‖f.val x‖ ^ 2 * lineSobolevDensity b N x) := by
  let P (x : ℝ) := (1 + x ^ 2) ^ N
  have hP (x : ℝ) : 1 ≤ P x := lineSobolevPoly_one_le N x
  obtain ⟨j, hj, hd, hr⟩ := scalarDecay_dense_of_weight_le univ ⟨b, trivial⟩ ⟨b, trivial⟩
    (lineSobolevDensity b N) P (continuous_lineSobolevDensity b N) (lineSobolevDensity_pos b N)
    (by dsimp [P]; fun_prop) (fun x ↦ by
      change Real.exp (2 * b * x) * P x ≤ (P x * (Real.exp (b*x) + Real.exp (b*x))) ^ 2
      rw [show 2 * b * x = b * x + b * x by ring, Real.exp_add]
      have hp := hP x
      nlinarith [mul_nonneg (show 0 ≤ P x * (P x - 1) by positivity)
        (sq_nonneg (Real.exp (b * x))), sq_nonneg (P x * Real.exp (b * x))])
  refine ⟨j, hj, hd, fun f ↦ ⟨hr f, ?_⟩⟩
  have he : (fun x ↦ ‖j f x‖ ^ 2 * lineSobolevDensity b N x) =ᵐ[volume]
      (fun x ↦ ‖f.val x‖ ^ 2 * lineSobolevDensity b N x) := by
    filter_upwards [hr f] with x hx using by rw [hx]
  obtain ⟨hi, hn⟩ := weightedL2_norm_eq volume (continuous_lineSobolevDensity b N).measurable
    (lineSobolevDensity_pos b N) (j f)
  exact ⟨hi.congr he, hn.trans (congrArg Real.sqrt (integral_congr_ae he))⟩

/-- Paper: Definition 10.2.1.1(2), p. 556. The closure of entire Schwartz–Bergman
derivative traces in a Hilbert product. Coordinate k stores the derivative multiplied by
the square root of its binomial coefficient. -/
def hardySobolevTraceClosure {ι : Type*} [Fintype ι] (σ : ι → ℝ) (N : ℕ) (ν : Measure ℝ) :
    Submodule ℂ (PiLp 2 (fun _ : ι ↦ PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 ν))) :=
  (Submodule.span ℂ {u : PiLp 2 (fun _ : ι ↦ PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 ν)) |
    ∃ F : SchwartzBergman (univ : Set ℝ),
    ∀ i (k : Fin (N + 1)), (u i k : ℝ → ℂ) =ᵐ[ν]
      fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) F.val (verticalPoint (σ i) y)}).topologicalClosure

instance instCompleteSpaceHardySobolevTraceClosure {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (N : ℕ) (ν : Measure ℝ) : CompleteSpace (hardySobolevTraceClosure σ N ν) := by
  unfold hardySobolevTraceClosure
  infer_instance

/-- Paper: Definition 10.2.1.1(2), p. 556. The model contains the Gaussian's
vertical derivative traces at any selected abscissas. -/
theorem gaussian_mem_hardySobolevTraceClosure {ι : Type*} [Fintype ι] (σ : ι → ℝ) (N : ℕ) :
    ∃ u : hardySobolevTraceClosure σ N volume,
      ∀ i (k : Fin (N + 1)), (u.val i k : ℝ → ℂ) =ᵐ[volume]
        fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) (fun z : ℂ ↦ Complex.exp (z ^ 2))
          (verticalPoint (σ i) y) := by
  let g (z : ℂ) := Complex.exp (z ^ 2)
  let F : SchwartzBergman (univ : Set ℝ) := ⟨g, by
    simpa [g] using gaussian_mem_schwartzBergmanSubmodule (univ : Set ℝ) isOpen_univ⟩
  have hpoly (k : ℕ) : ∃ p : Polynomial ℂ, iteratedDeriv k g = fun z ↦ p.eval z * g z := by
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.derivative + Polynomial.C 2 * Polynomial.X * p, ?_⟩
      rw [iteratedDeriv_succ, hp]
      funext z
      have hg : HasDerivAt g (g z * (2 * z)) z := by
        simpa [g] using ((hasDerivAt_id z).pow 2).cexp
      refine ((p.hasDerivAt z).mul hg).deriv.trans ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  -- The vertical trace estimate applies to each monomial weight.
  have hweighted (a : ℝ) (p : Polynomial ℂ) :
      MemLp (fun y ↦ p.eval (verticalPoint a y) * g (verticalPoint a y)) 2 volume := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [Polynomial.eval_add, add_mul, Pi.add_def] using hp.add hq
    | monomial n c =>
      have ht := schwartzBergman_trace_memLp univ ⟨a, mem_univ a⟩ 2 (by norm_num) (by norm_num) n F
      simpa only [Polynomial.eval_monomial, weightedVerticalTrace, F, mul_assoc] using ht.const_mul c
  have htrace (i : ι) (k : Fin (N + 1)) :
      MemLp (fun y ↦ iteratedDeriv (k : ℕ) g (verticalPoint (σ i) y)) 2 volume := by
    obtain ⟨p, hp⟩ := hpoly k
    rw [hp]
    exact hweighted (σ i) p
  let u : PiLp 2 (fun _ : ι ↦ PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 (volume : Measure ℝ))) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun k : Fin (N + 1) ↦ (Real.sqrt (N.choose k) : ℂ) • (htrace i k).toLp _
  have hu (i : ι) (k : Fin (N + 1)) : (u i k : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) g (verticalPoint (σ i) y) :=
    (Lp.coeFn_smul (Real.sqrt (N.choose k) : ℂ) _).trans (((htrace i k).coeFn_toLp).mono fun _ h ↦ congrArg (_ * ·) h)
  refine ⟨⟨u, ?_⟩, hu⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, hu⟩)

/-- Paper: Definition 10.2.1.1(2), p. 556. The scalar analytic space uses the
binomial Hilbert norm on the traces of orders zero through N with measure dy/(2π). -/
abbrev ScalarLineHardySobolev (b : ℝ) (N : ℕ) :=
  hardySobolevTraceClosure (fun _ : Unit ↦ b) N
    (ENNReal.ofReal (1 / (2 * Real.pi)) • volume)

/-- Paper: Definition 10.2.1.1(2), p. 556. The zeroth trace of the Gaussian
has the L² norm in (10.2.1.3) with the Plancherel normalization. -/
theorem scalarLineHardySobolev_gaussian (b : ℝ) (N : ℕ) :
    let F := fun y : ℝ ↦ Complex.exp (verticalPoint b y ^ 2)
    ∃ u : ScalarLineHardySobolev b N,
      (u.val () 0 : ℝ → ℂ) =ᵐ[volume] F ∧
      ‖u.val () 0‖ = Real.sqrt ((1 / (2 * Real.pi)) * ∫ y, ‖F y‖ ^ 2) := by
  let c := ENNReal.ofReal (1 / (2 * Real.pi))
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  let g : SchwartzBergman (univ : Set ℝ) := ⟨fun z ↦ Complex.exp (z ^ 2), by
    simpa using gaussian_mem_schwartzBergmanSubmodule (univ : Set ℝ) isOpen_univ⟩
  let trace (k : Fin (N + 1)) (y : ℝ) := (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) g.val (verticalPoint b y)
  obtain ⟨v, hv⟩ := gaussian_mem_hardySobolevTraceClosure (fun _ : Unit ↦ b) N
  have htrace (k : Fin (N + 1)) : MemLp (trace k) 2 (c • volume) :=
    ((Lp.memLp (v.val () k)).ae_eq (hv () k)).smul_measure ENNReal.ofReal_ne_top
  let u := WithLp.toLp 2 fun _ : Unit ↦ WithLp.toLp 2 fun k ↦ (htrace k).toLp (trace k)
  have hu (i : Unit) (k : Fin (N + 1)) : (u i k : ℝ → ℂ) =ᵐ[c • volume] trace k :=
    (htrace k).coeFn_toLp
  refine ⟨⟨u, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, hu⟩)⟩, ?_, ?_⟩
  · simpa only [Measure.ae_ennreal_smul_measure_eq (c := c) (ENNReal.ofReal_pos.mpr hc).ne',
      trace, Fin.val_zero, iteratedDeriv_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul] using hu () 0
  · change ‖(htrace 0).toLp (trace 0)‖ = _
    rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
      (htrace 0), ENNReal.toReal_ofReal (by positivity)]
    have hreal : c.toReal = 1 / (2 * Real.pi) := ENNReal.toReal_ofReal hc.le
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, integral_smul_measure, hreal, smul_eq_mul,
      trace, Fin.val_zero, iteratedDeriv_zero, Nat.choose_zero_right, Nat.cast_one, Complex.ofReal_one, one_mul, g, Real.sqrt_eq_rpow, one_div, Real.one_rpow]

/-- Paper: Theorem 10.2.1.2(1), p. 556. On L² the cutoff by a measurable set
is the class of the product with its indicator. -/
def hardySobolevCutoff {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {U : Set A} (hU : MeasurableSet U) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hU.nullMeasurableSet).toLp (U.indicator (f : A → ℂ))

/-- Paper: Theorem 10.2.1.2(1), p. 556. The cutoff is a continuous linear
idempotent with closed range, and its representative agrees with the pointwise cutoff.
Deviation: State the operator properties for any measurable set in the weighted L² model. -/
theorem hardySobolevCutoff_spec {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {U : Set A} (hU : MeasurableSet U) :
    ∃ P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsClosed (range P) ∧
      ∀ f, P (P f) = P f ∧ P f = hardySobolevCutoff hU f ∧
        (P f : A → ℂ) =ᵐ[μ] U.indicator f := by
  have hae (f : Lp ℂ 2 μ) : (hardySobolevCutoff hU f : A → ℂ) =ᵐ[μ] U.indicator f :=
    MemLp.coeFn_toLp _
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := hardySobolevCutoff hU
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [hae (f + g), hae f, hae g, Lp.coeFn_add f g,
          Lp.coeFn_add (hardySobolevCutoff hU f) (hardySobolevCutoff hU g)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ U
        · simp only [Set.indicator_of_mem hx]
          exact h4
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [hae (c • f), hae f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (hardySobolevCutoff hU f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2]
        by_cases hx : x ∈ U <;> simp [hx, h3] }
  have hbound (f : Lp ℂ 2 μ) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hae f] with x hx
    exact hx ▸ norm_indicator_le_norm_self _ _
  obtain ⟨P, hP⟩ : ∃ P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f, P f = hardySobolevCutoff hU f :=
    ⟨L.mkContinuous 1 hbound, fun _ ↦ rfl⟩
  have hidem (f : Lp ℂ 2 μ) : P (P f) = P f := by
    rw [hP (P f), hP f]
    refine Lp.ext ?_
    filter_upwards [hae (hardySobolevCutoff hU f), hae f] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ U <;> simp [hx, h2]
  refine ⟨P, ?_, fun f ↦ ⟨hidem f, hP f, hP f ▸ hae f⟩⟩
  convert isClosed_eq P.continuous continuous_id using 1
  ext f
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ hidem g, fun h ↦ ⟨f, h⟩⟩

private theorem scalarDecay_cutoff_range (J : Set ℝ) (c : ℝ) (ρ : ℝ → ℝ)
    (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    closure {u : Lp ℂ 2 μ | ∃ f : PositiveRealExponentialDecay J,
      tsupport f.val ⊆ Ioi c ∧ (u : ℝ → ℂ) =ᵐ[volume] f.val} =
      range (hardySobolevCutoff (μ := μ) (U := Ici c) measurableSet_Ici) := by
  intro μ
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  have hw : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hv : volume ≪ μ := withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {u | ∃ f : PositiveRealExponentialDecay J,
          tsupport f.val ⊆ Ioi c ∧ (u : ℝ → ℂ) =ᵐ[volume] f.val}
      zero_mem' := ⟨0, by change tsupport (0 : ℝ → ℂ) ⊆ _; simp, hv.ae_eq (Lp.coeFn_zero ℂ 2 μ)⟩
      add_mem' := by
        rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv'⟩
        exact ⟨f + g, (tsupport_add f.val g.val).trans (union_subset hf hg),
          (hv.ae_eq (Lp.coeFn_add u v)).trans (hu.add hv')⟩
      smul_mem' := by
        rintro d u ⟨f, hf, hu⟩
        exact ⟨d • f, (tsupport_comp_subset (g := fun z : ℂ ↦ d • z) (smul_zero d) f.val).trans hf,
          (hv.ae_eq (Lp.coeFn_smul d u)).trans (hu.const_smul d)⟩ }
  obtain ⟨P, hclosed, hP⟩ := hardySobolevCutoff_spec (μ := μ) (U := Ici c) measurableSet_Ici
  rw [show hardySobolevCutoff (μ := μ) (U := Ici c) measurableSet_Ici = P from
    funext fun u ↦ (hP u).2.1.symm]
  change closure (S : Set (Lp ℂ 2 μ)) = _
  apply le_antisymm
  · apply closure_minimal _ hclosed
    rintro u ⟨f, hf, hu⟩
    refine ⟨u, Lp.ext ?_⟩
    filter_upwards [(hP u).2.2, hw.ae_eq hu] with x hPu hx
    rw [hPu]
    by_cases h : x ∈ Ici c
    · simp [h]
    · rw [indicator_of_notMem h, hx]
      exact (image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hf ht)))).symm
  · rintro _ ⟨u, rfl⟩
    change P u ∈ S.topologicalClosure
    rw [← S.orthogonal_orthogonal_eq_closure]
    intro z hz
    -- Orthogonality to real smooth tests supported in the open ray forces z to vanish there.
    have hz0 : ∀ᵐ x ∂μ, x ∈ Ioi c → z x = 0 := by
      apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((Lp.memLp z).locallyIntegrable one_le_two).locallyIntegrableOn _)
      intro g hgd hgc hg
      let φ := Complex.ofRealCLM ∘ g
      have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.ofRealCLM.contDiff.comp hgd
      have hcφ : HasCompactSupport φ := hgc.comp_left rfl
      have hmem : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
      have ht : hmem.toLp φ ∈ S :=
        ⟨⟨φ, mem_logExponentialDecaySubmodule_of_hasCompactSupport J hcφ hφ⟩,
          (tsupport_comp_subset (g := Complex.ofRealCLM) rfl g).trans hg,
          hv.ae_eq hmem.coeFn_toLp⟩
      refine (integral_congr_ae ?_).trans (show inner ℂ (hmem.toLp φ) z = 0 from hz _ ht)
      filter_upwards [hmem.coeFn_toLp] with x hx
      simp [hx, φ, Complex.real_smul, mul_comm]
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hz0, hw.ae_le (volume.ae_ne c), (hP u).2.2] with x hz' hxc hx
    by_cases h : x ∈ Ici c
    · rw [hz' (mem_Ioi.mpr ((mem_Ici.mp h).lt_of_ne hxc.symm)), inner_zero_left]; rfl
    · simp [hx, indicator_of_notMem h]

/-- Paper: Theorem 10.2.1.2(1), p. 556. The closure of exponential-decay tests
supported strictly above the cutoff is the range of the cutoff projection.
Deviation: Use logarithmic coordinates. -/
theorem scalarLineSobolev_cutoff_closure (a b : ℝ) (_ha : 1 < a) (N : ℕ) :
    closure {u : ScalarLineSobolev b N | ∃ f : PositiveRealExponentialDecay univ,
      tsupport f.val ⊆ Ioi (-Real.log a) ∧ (u : ℝ → ℂ) =ᵐ[volume] f.val} =
    range (hardySobolevCutoff (μ := volume.withDensity fun x ↦
      ENNReal.ofReal (lineSobolevDensity b N x))
      (U := Ici (-Real.log a)) measurableSet_Ici) := by
  exact scalarDecay_cutoff_range univ (-Real.log a) (lineSobolevDensity b N)
    (continuous_lineSobolevDensity b N) (lineSobolevDensity_pos b N)


/-- Paper: Theorem 10.2.1.2(3), p. 556. The entire Paley–Wiener growth bound uses
a single constant on the whole plane and a finite integral also on the imaginary axis. -/
def HasSobolevPaleyWienerGrowth (a : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖F z‖ ≤ C *
    Real.sqrt (∫ x in Icc (-Real.log a) 0, Real.exp (2 * z.re * x))

/-- Paper: Theorem 10.2.1.2(3), p. 556. Hardy–Sobolev membership on a half-plane
requires holomorphy and uniform bounds for the normalized vertical derivative norms. -/
def IsHalfPlaneHardySobolev (D : Set ℝ) (N : ℕ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Complex.re ⁻¹' D) ∧ ∀ k ≤ N, ∃ C : ℝ≥0, ∀ σ ∈ D,
    MemLp (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2 volume ∧
    eLpNorm (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2
      (ENNReal.ofReal (1 / (2 * Real.pi)) • volume) ≤ C

/-- Paper: Theorem 10.2.1.2(3), p. 556. In a measurable logarithmic coordinate
with null splitting level, the supported L² space splits by the two cutoff projections. -/
theorem hardySobolevCutoff_exact {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (x : A → ℝ) (hx : Measurable x) (c : ℝ) (_hc : c ≤ 0)
    (_hzero : μ (x ⁻¹' {0}) = 0) :
    let E := Lp ℂ 2 μ
    let S := fun (U : Set ℝ) ↦ {f : E | (f : A → ℂ) =ᵐ[μ] (x ⁻¹' U).indicator (f : A → ℂ)}
    ∃ (L M R : Submodule ℂ E) (i : L →L[ℂ] M) (p : M →L[ℂ] R),
      (L : Set E) = S (Icc c 0) ∧ (M : Set E) = S (Ici c) ∧ (R : Set E) = S (Ici 0) ∧
      (∀ f, (i f).val = f.val) ∧
      (∀ f, (p f).val = hardySobolevCutoff
        (μ := μ) (hx measurableSet_Ici : MeasurableSet (x ⁻¹' Ici 0)) f.val) ∧
      Injective i ∧ IsClosed (range i) ∧ Exact i p ∧ Surjective p ∧ IsOpenMap p := by
  intro E S
  have key (U : Set ℝ) (hU : MeasurableSet U) :
      ∃ K : Submodule ℂ (Lp ℂ 2 μ), IsClosed (K : Set (Lp ℂ 2 μ)) ∧
        ∀ f : Lp ℂ 2 μ, f ∈ K ↔ (f : A → ℂ) =ᵐ[μ] (x ⁻¹' U).indicator (f : A → ℂ) := by
    obtain ⟨P, -, hP⟩ := hardySobolevCutoff_spec (μ := μ) (hx hU)
    refine ⟨LinearMap.eqLocus (P : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) LinearMap.id, ?_,
      fun f ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · exact isClosed_eq P.continuous continuous_id
    · have h' : P f = f := h
      have h2 := (hP f).2.2
      rw [h'] at h2
      exact h2
    · exact Lp.ext ((hP f).2.2.trans h.symm)
  obtain ⟨L, hLc, hL⟩ := key (Icc c 0) measurableSet_Icc
  obtain ⟨M, -, hM⟩ := key (Ici c) measurableSet_Ici
  obtain ⟨R, -, hR⟩ := key (Ici 0) measurableSet_Ici
  obtain ⟨P, -, hP⟩ := hardySobolevCutoff_spec (μ := μ) (hx (measurableSet_Ici (a := (0 : ℝ))))
  have hnull : ∀ᵐ a ∂μ, a ∉ x ⁻¹' {0} := measure_eq_zero_iff_ae_notMem.1 _hzero
  have hLM : ∀ f : L, f.val ∈ M := by
    intro f
    refine (hM _).2 ?_
    filter_upwards [(hL f.val).1 f.2] with a ha
    by_cases h : a ∈ x ⁻¹' Ici c
    · exact (Set.indicator_of_mem h _).symm
    · have h2 : a ∉ x ⁻¹' Icc c 0 := fun h' ↦ h (show c ≤ x a ∧ x a ≤ 0 from h').1
      exact ha.trans ((Set.indicator_of_notMem h2 _).trans (Set.indicator_of_notMem h _).symm)
  have hRM : ∀ r : R, r.val ∈ M := by
    intro r
    refine (hM _).2 ?_
    filter_upwards [(hR r.val).1 r.2] with a ha
    by_cases h : a ∈ x ⁻¹' Ici c
    · exact (Set.indicator_of_mem h _).symm
    · have h2 : a ∉ x ⁻¹' Ici 0 := fun h' ↦ h (_hc.trans (show 0 ≤ x a from h'))
      exact ha.trans ((Set.indicator_of_notMem h2 _).trans (Set.indicator_of_notMem h _).symm)
  have hPR : ∀ f : M, P f.val ∈ R := by
    intro f
    refine (hR _).2 ?_
    have h1 := (hP (P f.val)).2.2
    rw [(hP f.val).1] at h1
    exact h1
  obtain ⟨i, hi⟩ : ∃ i : L →L[ℂ] M, ∀ f, (i f).val = f.val :=
    ⟨L.subtypeL.codRestrict M hLM, fun _ ↦ rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : M →L[ℂ] R, ∀ f, (p f).val = P f.val :=
    ⟨(P.comp M.subtypeL).codRestrict R hPR, fun _ ↦ rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : R →L[ℂ] M, ∀ r, (j r).val = r.val :=
    ⟨R.subtypeL.codRestrict M hRM, fun _ ↦ rfl⟩
  have hpj : ∀ r : R, p (j r) = r := fun r ↦ Subtype.ext ((hp _).trans
    ((congrArg (fun g ↦ P g) (hj r)).trans
      (Lp.ext ((hP r.val).2.2.trans ((hR r.val).1 r.2).symm))))
  have hinj : Injective i := fun f g h ↦
    Subtype.ext ((hi f).symm.trans ((congrArg (fun m : M ↦ (m : Lp ℂ 2 μ)) h).trans (hi g)))
  have hrange : IsClosed (range i) := by
    have hr : range i = (fun m : M ↦ (m : Lp ℂ 2 μ)) ⁻¹' (L : Set (Lp ℂ 2 μ)) := by
      ext m
      constructor
      · rintro ⟨f, rfl⟩
        have h1 : (i f).val ∈ L := by
          rw [hi]
          exact f.2
        exact h1
      · intro h
        exact ⟨⟨m.val, h⟩, Subtype.ext (hi _)⟩
    rw [hr]
    exact hLc.preimage continuous_subtype_val
  have hexact : Exact i p := by
    intro y
    constructor
    · intro h0
      have h0' : P y.val = 0 := (hp y).symm.trans (congrArg (fun r : R ↦ (r : Lp ℂ 2 μ)) h0)
      have hz : ((P y.val : Lp ℂ 2 μ) : A → ℂ) =ᵐ[μ] 0 := by
        rw [h0']
        exact Lp.coeFn_zero ℂ 2 μ
      have hyL : y.val ∈ L := by
        refine (hL _).2 ?_
        filter_upwards [(hM y.val).1 y.2, (hP y.val).2.2, hz] with a h1 h2 h3
        by_cases ha : a ∈ x ⁻¹' Icc c 0
        · exact (Set.indicator_of_mem ha _).symm
        · refine Eq.trans ?_ (Set.indicator_of_notMem ha _).symm
          by_cases hc' : a ∈ x ⁻¹' Ici c
          · have h0a : 0 ≤ x a := (le_total 0 (x a)).resolve_right
              fun hle ↦ ha (show x a ∈ Icc c 0 from ⟨hc', hle⟩)
            exact (Set.indicator_of_mem (show a ∈ x ⁻¹' Ici 0 from h0a) _).symm.trans
              (h2.symm.trans h3)
          · exact h1.trans (Set.indicator_of_notMem hc' _)
      exact ⟨⟨y.val, hyL⟩, Subtype.ext (hi _)⟩
    · rintro ⟨f, rfl⟩
      have hPf0 : P f.val = 0 := by
        refine Lp.ext ?_
        filter_upwards [(hL f.val).1 f.2, (hP f.val).2.2, hnull, Lp.coeFn_zero ℂ 2 μ]
          with a h1 h2 h3 h4
        refine h2.trans (Eq.trans ?_ h4.symm)
        by_cases ha : a ∈ x ⁻¹' Ici 0
        · have ha' : a ∉ x ⁻¹' Icc c 0 := fun h ↦
            h3 (show x a = 0 from le_antisymm (show c ≤ x a ∧ x a ≤ 0 from h).2 ha)
          exact (Set.indicator_of_mem ha _).trans (h1.trans (Set.indicator_of_notMem ha' _))
        · exact Set.indicator_of_notMem ha _
      exact Subtype.ext ((hp _).trans ((congrArg (fun g ↦ P g) (hi f)).trans hPf0))
  have hopen : IsOpenMap p := by
    refine IsOpenMap.of_sections fun m ↦ ⟨fun r ↦ m + j (r - p m), ?_, ?_, fun r ↦ ?_⟩
    · have hc : Continuous fun r : R ↦ m + j (r - p m) :=
        continuous_const.add (j.continuous.comp (continuous_id.sub continuous_const))
      exact hc.continuousAt
    · show m + j (p m - p m) = m
      rw [sub_self, map_zero, add_zero]
    · show p (m + j (r - p m)) = r
      rw [map_add, hpj, add_sub_cancel]
  exact ⟨L, M, R, i, p, Set.ext hL, Set.ext hM, Set.ext hR, hi,
    fun f ↦ (hp f).trans (hP f.val).2.1, hinj, hrange, hexact, fun r ↦ ⟨j r, hpj r⟩, hopen⟩


/-- A power of `|x|` times a decaying exponential of `|x|` is integrable. -/
private theorem integrable_abs_pow_mul_exp_neg (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ ↦ |x| ^ n * Real.exp (-(δ * |x|))) volume := by
  have hcont : Continuous fun x : ℝ ↦ |x| ^ n * Real.exp (-(δ * |x|)) :=
    (continuous_abs.pow n).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg)
  refine (integrable_inv_one_add_sq.const_mul
    ((n + 2).factorial * Real.exp δ / δ ^ (n + 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  show ‖|x| ^ n * Real.exp (-(δ * |x|))‖ ≤
    (n + 2).factorial * Real.exp δ / δ ^ (n + 2) * (1 + x ^ 2)⁻¹
  have hA : 0 ≤ |x| := abs_nonneg x
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  have h := Real.pow_div_factorial_le_exp (x := δ * (1 + |x|)) (by positivity) (n + 2)
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : |x| ^ n * (1 + x ^ 2) ≤ (1 + |x|) ^ (n + 2) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hA (by linarith) n) (by nlinarith [sq_abs x])
      (by positivity) (by positivity)
  have h2 : δ * (1 + |x|) + -(δ * |x|) = δ := by ring
  calc |x| ^ n * Real.exp (-(δ * |x|)) * (1 + x ^ 2) * δ ^ (n + 2)
      = |x| ^ n * (1 + x ^ 2) * δ ^ (n + 2) * Real.exp (-(δ * |x|)) := by ring
    _ ≤ (1 + |x|) ^ (n + 2) * δ ^ (n + 2) * Real.exp (-(δ * |x|)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
          (Real.exp_pos _).le
    _ = (δ * (1 + |x|)) ^ (n + 2) * Real.exp (-(δ * |x|)) := by rw [mul_pow]; ring
    _ ≤ Real.exp (δ * (1 + |x|)) * (n + 2).factorial * Real.exp (-(δ * |x|)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = (n + 2).factorial * Real.exp δ := by
        rw [mul_right_comm, ← Real.exp_add, h2, mul_comm]

/-- Integration against a kernel whose square is integrable against the reciprocal density
is a continuous functional on a weighted L² space, by the Cauchy–Schwarz inequality. -/
private theorem weightedL2_pairing {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ρ : X → ℝ} (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x) {w : X → ℂ}
    (hw : AEStronglyMeasurable w ν) (hint : Integrable (fun x ↦ ‖w x‖ ^ 2 * (ρ x)⁻¹) ν) :
    ∃ Λ : Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) →L[ℂ] ℂ,
      ∀ f, Integrable (fun x ↦ f x * w x) ν ∧ Λ f = ∫ x, f x * w x ∂ν := by
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ.ennreal_ofReal
  have hflt : ∀ᵐ x ∂ν, ENNReal.ofReal (ρ x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hbase : ν ≪ ν.withDensity fun x ↦ ENNReal.ofReal (ρ x) :=
    withDensity_absolutelyContinuous' hdens.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  let u : X → ℂ := fun x ↦ (((ρ x)⁻¹ : ℝ) : ℂ) * star (w x)
  have hmeas : AEStronglyMeasurable u (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
    (Complex.measurable_ofReal.comp hρ.inv).aestronglyMeasurable.mul
      (hw.mono_ac (withDensity_absolutelyContinuous _ _)).star
  have hmem : MemLp u 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) := by
    apply (memLp_two_iff_integrable_sq_norm hmeas).2
    apply (integrable_withDensity_iff hdens hflt).2
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    change ‖w x‖ ^ 2 * (ρ x)⁻¹ =
      ‖(((ρ x)⁻¹ : ℝ) : ℂ) * star (w x)‖ ^ 2 * (ENNReal.ofReal (ρ x)).toReal
    rw [ENNReal.toReal_ofReal (hpos x).le, norm_mul, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos x))]
    calc ‖w x‖ ^ 2 * (ρ x)⁻¹ = ‖w x‖ ^ 2 * (ρ x)⁻¹ * ((ρ x)⁻¹ * ρ x) := by
          rw [inv_mul_cancel₀ (hpos x).ne', mul_one]
      _ = ((ρ x)⁻¹ * ‖w x‖) ^ 2 * ρ x := by ring
  let g := hmem.toLp u
  have hcoe : (g : X → ℂ) =ᵐ[ν] u := hbase.ae_eq hmem.coeFn_toLp
  refine ⟨innerSL ℂ g, fun f ↦ ?_⟩
  have hprod : (fun x ↦ f x * w x) =ᵐ[ν]
      fun x ↦ (ENNReal.ofReal (ρ x)).toReal • inner ℂ (g x) (f x) := by
    filter_upwards [hcoe] with x hx
    have hne : (ρ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x).ne'
    have hstar : star (((ρ x)⁻¹ : ℝ) : ℂ) = (((ρ x)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hx, ENNReal.toReal_ofReal (hpos x).le, RCLike.inner_apply, starRingEnd_apply]
    change f x * w x = ρ x • (f x * star ((((ρ x)⁻¹ : ℝ) : ℂ) * star (w x)))
    rw [star_mul', hstar, star_star, Complex.real_smul, Complex.ofReal_inv]
    calc f x * w x = (ρ x : ℂ) * (ρ x : ℂ)⁻¹ * (f x * w x) := by
          rw [mul_inv_cancel₀ hne, one_mul]
      _ = (ρ x : ℂ) * (f x * ((ρ x : ℂ)⁻¹ * w x)) := by ring
  refine ⟨((integrable_withDensity_iff_integrable_smul' hdens hflt).1
    (L2.integrable_inner g f)).congr hprod.symm, ?_⟩
  calc innerSL ℂ g f = inner ℂ g f := rfl
    _ = ∫ x, inner ℂ (g x) (f x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
      L2.inner_def g f
    _ = ∫ x, (ENNReal.ofReal (ρ x)).toReal • inner ℂ (g x) (f x) ∂ν :=
      integral_withDensity_eq_integral_toReal_smul hdens hflt _
    _ = ∫ x, f x * w x ∂ν := integral_congr_ae hprod.symm

/-- The moment kernel `x ^ k * exp (z * x)`, cut off to a measurable set on which a
continuous positive density dominates it exponentially, gives a continuous functional on
the weighted L² space of that density. -/
private theorem weightedL2_moment_functional {ρ : ℝ → ℝ} (hρc : Continuous ρ)
    (hpos : ∀ x, 0 < ρ x) (z : ℂ) (k : ℕ) {U : Set ℝ} (hU : MeasurableSet U) {δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K)
    (hlow : ∀ x ∈ U, Real.exp (2 * z.re * x + δ * |x|) ≤ K * ρ x) :
    ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) →L[ℂ] ℂ,
      ∀ f, Integrable (fun x : ℝ ↦ f x *
          U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x) volume ∧
        Λ f = ∫ x : ℝ, f x *
          U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := by
  have hker : Continuous fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) :=
    (Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine weightedL2_pairing volume hρc.measurable hpos
    (hker.measurable.indicator hU).aestronglyMeasurable ?_
  refine ((integrable_abs_pow_mul_exp_neg (2 * k) hδ).const_mul K).mono'
    (((hker.measurable.indicator hU).norm.pow_const 2).mul
      hρc.measurable.inv).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  show ‖‖U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x‖ ^ 2 *
      (ρ x)⁻¹‖ ≤ K * (|x| ^ (2 * k) * Real.exp (-(δ * |x|)))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hpos x).le))]
  by_cases hx : x ∈ U
  · have hre : (z * (x : ℂ)).re = z.re * x := by simp
    rw [Set.indicator_of_mem hx, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, hre]
    have key : Real.exp (z.re * x) ^ 2 * (ρ x)⁻¹ ≤ K * Real.exp (-(δ * |x|)) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (hpos x)]
      calc Real.exp (z.re * x) ^ 2
          = Real.exp (-(δ * |x|)) * Real.exp (2 * z.re * x + δ * |x|) := by
            rw [← Real.exp_add, sq, ← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-(δ * |x|)) * (K * ρ x) :=
            mul_le_mul_of_nonneg_left (hlow x hx) (Real.exp_pos _).le
        _ = K * Real.exp (-(δ * |x|)) * ρ x := by ring
    calc (|x| ^ k * Real.exp (z.re * x)) ^ 2 * (ρ x)⁻¹
        = |x| ^ (2 * k) * (Real.exp (z.re * x) ^ 2 * (ρ x)⁻¹) := by ring
      _ ≤ |x| ^ (2 * k) * (K * Real.exp (-(δ * |x|))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = K * (|x| ^ (2 * k) * Real.exp (-(δ * |x|))) := by ring
  · rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg hK (by positivity)

/-- Differentiation under the integral sign for exponential moments on a measure space: if
every moment of `h` against `exp (σ * ℓ x)` is integrable for `σ` in an open interval, then on
the corresponding vertical strip the integral of `h x * exp (w * ℓ x)` is holomorphic, and its
`k`th derivative is the `k`th moment. -/
private theorem iteratedDeriv_exp_moment_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {h : X → ℂ} {ℓ : X → ℝ} (hℓ : Measurable ℓ) {α β : ℝ}
    (hint : ∀ σ ∈ Ioo α β, ∀ n : ℕ,
      Integrable (fun x ↦ h x * (ℓ x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (ℓ x : ℂ))) μ)
    (k : ℕ) {z : ℂ} (hz : z.re ∈ Ioo α β) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∫ x, h x * Complex.exp (w * (ℓ x : ℂ)) ∂μ) z ∧
      Integrable (fun x ↦ h x * (ℓ x : ℂ) ^ k * Complex.exp (z * (ℓ x : ℂ))) μ ∧
      iteratedDeriv k (fun w : ℂ ↦ ∫ x, h x * Complex.exp (w * (ℓ x : ℂ)) ∂μ) z =
        ∫ x, h x * (ℓ x : ℂ) ^ k * Complex.exp (z * (ℓ x : ℂ)) ∂μ := by
  let F : ℕ → ℂ → X → ℂ := fun n w x ↦ h x * (ℓ x : ℂ) ^ n * Complex.exp (w * (ℓ x : ℂ))
  have hℓc : Measurable fun x ↦ (ℓ x : ℂ) := Complex.measurable_ofReal.comp hℓ
  have hexpc : ∀ w : ℂ, Measurable fun x ↦ Complex.exp (w * (ℓ x : ℂ)) := fun w ↦
    Complex.measurable_exp.comp (hℓc.const_mul w)
  have hm : AEStronglyMeasurable h μ := by
    refine ((hint z.re hz 0).aestronglyMeasurable.mul
      (hexpc (-(z.re : ℂ))).aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
    show h x * (ℓ x : ℂ) ^ 0 * Complex.exp ((z.re : ℂ) * (ℓ x : ℂ)) *
      Complex.exp (-(z.re : ℂ) * (ℓ x : ℂ)) = h x
    rw [pow_zero, mul_one, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, mul_one]
  have hFm : ∀ n w, AEStronglyMeasurable (F n w) μ := fun n w ↦
    (hm.mul (hℓc.pow_const n).aestronglyMeasurable).mul (hexpc w).aestronglyMeasurable
  have hnorm : ∀ n (w : ℂ) (x : X),
      ‖F n w x‖ = ‖h x‖ * |ℓ x| ^ n * Real.exp (w.re * ℓ x) := by
    intro n w x
    have hre : (w * (ℓ x : ℂ)).re = w.re * ℓ x := by simp
    show ‖h x * (ℓ x : ℂ) ^ n * Complex.exp (w * (ℓ x : ℂ))‖ = _
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      hre]
  have hFi : ∀ n (w : ℂ), w.re ∈ Ioo α β → Integrable (F n w) μ := fun n w hw ↦
    (hint w.re hw n).mono (hFm n w) (ae_of_all _ fun x ↦ le_of_eq (by
      show ‖F n w x‖ = ‖F n (w.re : ℂ) x‖
      rw [hnorm, hnorm, Complex.ofReal_re]))
  have hderiv : ∀ n (w : ℂ), w.re ∈ Ioo α β →
      HasDerivAt (fun w ↦ ∫ x, F n w x ∂μ) (∫ x, F (n + 1) w x ∂μ) w := by
    intro n w hw
    obtain ⟨ε, hε, hεa, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ α < w.re - ε ∧ w.re + ε < β := by
      have h0 : 0 < min (w.re - α) (β - w.re) := lt_min (sub_pos.2 hw.1) (sub_pos.2 hw.2)
      have h1 := min_le_left (w.re - α) (β - w.re)
      have h2 := min_le_right (w.re - α) (β - w.re)
      exact ⟨min (w.re - α) (β - w.re) / 2, half_pos h0, by linarith, by linarith⟩
    have hlo : ((w.re - ε : ℝ) : ℂ).re ∈ Ioo α β := by
      rw [Complex.ofReal_re]
      exact ⟨hεa, by linarith⟩
    have hhi : ((w.re + ε : ℝ) : ℂ).re ∈ Ioo α β := by
      rw [Complex.ofReal_re]
      exact ⟨by linarith, hεb⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hε)
      (Eventually.of_forall (hFm n)) (hFi n w hw) (hFm (n + 1) w)
      (ae_of_all _ fun x w' hw' ↦ ?_)
      ((hFi (n + 1) _ hlo).norm.add (hFi (n + 1) _ hhi).norm)
      (ae_of_all _ fun x w' _ ↦ ?_)).2
    · show ‖F (n + 1) w' x‖ ≤
        ‖F (n + 1) ((w.re - ε : ℝ) : ℂ) x‖ + ‖F (n + 1) ((w.re + ε : ℝ) : ℂ) x‖
      rw [hnorm, hnorm, hnorm, Complex.ofReal_re, Complex.ofReal_re]
      have h2 : ‖w' - w‖ < ε := by
        rw [← dist_eq_norm]
        exact hw'
      have h1 := (Complex.abs_re_le_norm (w' - w)).trans_lt h2
      rw [Complex.sub_re] at h1
      obtain ⟨hl, hu⟩ := abs_lt.1 h1
      have hexp : Real.exp (w'.re * ℓ x) ≤
          Real.exp ((w.re - ε) * ℓ x) + Real.exp ((w.re + ε) * ℓ x) := by
        rcases le_total 0 (ℓ x) with hx | hx
        · have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ w.re + ε - w'.re) hx
          exact (Real.exp_le_exp.2 (by nlinarith)).trans
            (le_add_of_nonneg_left (Real.exp_pos _).le)
        · have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ w'.re - w.re + ε) (neg_nonneg.2 hx)
          exact (Real.exp_le_exp.2 (by nlinarith)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
      calc ‖h x‖ * |ℓ x| ^ (n + 1) * Real.exp (w'.re * ℓ x)
          ≤ ‖h x‖ * |ℓ x| ^ (n + 1) *
            (Real.exp ((w.re - ε) * ℓ x) + Real.exp ((w.re + ε) * ℓ x)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := mul_add _ _ _
    · exact (((hasDerivAt_id' w').mul_const (ℓ x : ℂ)).cexp.const_mul
        (h x * (ℓ x : ℂ) ^ n)).congr_deriv (by
          show h x * (ℓ x : ℂ) ^ n * (Complex.exp (w' * (ℓ x : ℂ)) * (1 * (ℓ x : ℂ))) =
            h x * (ℓ x : ℂ) ^ (n + 1) * Complex.exp (w' * (ℓ x : ℂ))
          ring)
  have hS : IsOpen {w : ℂ | w.re ∈ Ioo α β} := isOpen_Ioo.preimage Complex.continuous_re
  have hM : (fun w : ℂ ↦ ∫ x, h x * Complex.exp (w * (ℓ x : ℂ)) ∂μ) =
      fun w ↦ ∫ x, F 0 w x ∂μ := by
    funext w
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    show h x * Complex.exp (w * (ℓ x : ℂ)) = h x * (ℓ x : ℂ) ^ 0 * Complex.exp (w * (ℓ x : ℂ))
    rw [pow_zero, mul_one]
  have hiter : ∀ n (w : ℂ), w.re ∈ Ioo α β →
      iteratedDeriv n (fun w ↦ ∫ x, F 0 w x ∂μ) w = ∫ x, F n w x ∂μ := by
    intro n
    induction n with
    | zero =>
      intro w _
      rw [iteratedDeriv_zero]
    | succ n ih =>
      intro w hw
      have hev : iteratedDeriv n (fun w ↦ ∫ x, F 0 w x ∂μ) =ᶠ[𝓝 w]
          fun w ↦ ∫ x, F n w x ∂μ :=
        (hS.eventually_mem hw).mono fun w' hw' ↦ ih w' hw'
      rw [iteratedDeriv_succ, hev.deriv_eq]
      exact (hderiv n w hw).deriv
  rw [hM]
  exact ⟨DifferentiableOn.analyticAt (s := {w : ℂ | w.re ∈ Ioo α β}) (fun w hw ↦
    (hderiv 0 w hw).differentiableAt.differentiableWithinAt) (hS.mem_nhds hz),
    hFi k z hz, hiter k z hz⟩

/-- Differentiation under the integral sign for exponential moments on the real line with
Lebesgue measure. -/
private theorem iteratedDeriv_exp_moment {h : ℝ → ℂ} {α β : ℝ}
    (hint : ∀ σ ∈ Ioo α β, ∀ n : ℕ,
      Integrable (fun x : ℝ ↦ h x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) volume)
    (k : ℕ) {z : ℂ} (hz : z.re ∈ Ioo α β) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∫ x : ℝ, h x * Complex.exp (w * (x : ℂ))) z ∧
      Integrable (fun x : ℝ ↦ h x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) volume ∧
      iteratedDeriv k (fun w : ℂ ↦ ∫ x : ℝ, h x * Complex.exp (w * (x : ℂ))) z =
        ∫ x : ℝ, h x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) :=
  iteratedDeriv_exp_moment_of_measurable measurable_id hint k hz
/-- The line density dominates its exponential factor. -/
private theorem exp_le_lineSobolevDensity (b : ℝ) (N : ℕ) (x : ℝ) :
    Real.exp (2 * b * x) ≤ lineSobolevDensity b N x := by
  unfold lineSobolevDensity
  refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  exact lineSobolevPoly_one_le N x

/-- To the left of the line, every moment kernel cut off above a point gives a continuous
functional on the line space. -/
private theorem lineSobolev_cutoff_moment_functional (a b : ℝ) (ha : 1 < a) (N k : ℕ)
    (z : ℂ) (hz : z.re < b) :
    ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (lineSobolevDensity b N x)) →L[ℂ] ℂ,
      ∀ f : Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x)),
        Integrable (fun x : ℝ ↦ (Ici (-Real.log a)).indicator (⇑f) x *
          (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) volume ∧
        Λ f = ∫ x : ℝ, (Ici (-Real.log a)).indicator (⇑f) x *
          (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) := by
  have hlogA : 0 < Real.log a := Real.log_pos ha
  have hbz : 0 < b - z.re := sub_pos.2 hz
  obtain ⟨Λ, hΛ⟩ := weightedL2_moment_functional (continuous_lineSobolevDensity b N)
    (fun x ↦ (Real.exp_pos _).trans_le (exp_le_lineSobolevDensity b N x)) z k
    (measurableSet_Ici (a := -Real.log a)) (δ := 2 * (b - z.re))
    (K := Real.exp (4 * (b - z.re) * Real.log a)) (mul_pos two_pos hbz) (Real.exp_pos _).le
    fun x hx ↦ by
      have hx' : -Real.log a ≤ x := hx
      have hle : 2 * z.re * x + 2 * (b - z.re) * |x| ≤
          4 * (b - z.re) * Real.log a + 2 * b * x := by
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0]
          nlinarith [mul_pos hbz hlogA]
        · rw [abs_of_nonpos h0]
          nlinarith [mul_nonneg hbz.le (by linarith : 0 ≤ Real.log a + x)]
      calc Real.exp (2 * z.re * x + 2 * (b - z.re) * |x|)
          ≤ Real.exp (4 * (b - z.re) * Real.log a + 2 * b * x) := Real.exp_le_exp.2 hle
        _ = Real.exp (4 * (b - z.re) * Real.log a) * Real.exp (2 * b * x) := Real.exp_add _ _
        _ ≤ Real.exp (4 * (b - z.re) * Real.log a) * lineSobolevDensity b N x :=
          mul_le_mul_of_nonneg_left (exp_le_lineSobolevDensity b N x) (Real.exp_pos _).le
  refine ⟨Λ, fun f ↦ ?_⟩
  have hfun : (fun x : ℝ ↦ (Ici (-Real.log a)).indicator (⇑f) x *
      (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) = fun x : ℝ ↦ f x *
      (Ici (-Real.log a)).indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := by
    funext x
    by_cases hx : x ∈ Ici (-Real.log a)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_assoc]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, zero_mul, mul_zero]
  rw [hfun]
  exact hΛ f

/-- The Mellin transform of a profile in the logarithmic coordinate is its two-sided
exponential integral. -/
private theorem mellin_comp_log_eq (h : ℝ → ℂ) (s : ℂ) :
    mellin (fun t ↦ h (Real.log t)) s = ∫ x : ℝ, h x * Complex.exp (s * (x : ℂ)) := by
  rw [mellin, ← integral_comp_exp]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  show Real.exp y • (((Real.exp y : ℝ) : ℂ) ^ (s - 1) • h (Real.log (Real.exp y))) =
    h y * Complex.exp (s * (y : ℂ))
  have hexp : (y : ℂ) + (y : ℂ) * (s - 1) = s * (y : ℂ) := by ring
  rw [Real.log_exp, Complex.real_smul, smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add, hexp]
  exact mul_comm _ _

/-- Every exponential moment of an exponential-decay profile is integrable. -/
private theorem integrable_logExponentialDecay_moment (f : logExponentialDecaySubmodule univ)
    (σ : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ f.val x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) volume := by
  have hfun : (fun x : ℝ ↦ f.val x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ (x : ℂ) ^ n * logExponentialDecayTwist univ ⟨σ, mem_univ σ⟩ f x := by
    funext x
    rw [logExponentialDecayTwist_apply]
    show f.val x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ)) =
      (x : ℂ) ^ n * (((Real.exp (σ * x) : ℝ) : ℂ) * f.val x)
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
    ring
  rw [hfun]
  refine (SchwartzMap.integrable_pow_mul volume
    (logExponentialDecayTwist univ ⟨σ, mem_univ σ⟩ f) n).mono'
    ((Complex.continuous_ofReal.pow n).mul (SchwartzMap.continuous _)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ le_of_eq ?_)
  rw [norm_mul, norm_pow, Complex.norm_real]

/-- In logarithmic coordinates the scalar Mellin transform is the bilateral exponential integral. -/
theorem mellin_logProfile (f : ℝ → ℂ) (s : ℂ) :
    mellin (fun t ↦ f (Real.log t)) s = ∫ x : ℝ, f x * Complex.exp (s * x) := by
  rw [mellin, ← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.log_exp, Complex.real_smul, smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
    ← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 1
  ring_nf

private def scalarMomentTwist (J : Set ℝ) (b : J) (k : ℕ) :
    PositiveRealExponentialDecay J →ₗ[ℂ] SchwartzMap ℝ ℂ :=
  (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ k)).toLinearMap.comp
    (logExponentialDecayTwist J b)

private theorem scalarMomentTwist_apply (J : Set ℝ) (b : J) (k : ℕ)
    (f : PositiveRealExponentialDecay J) (x : ℝ) :
    scalarMomentTwist J b k f x = (x : ℂ) ^ k * ((Real.exp (b * x) : ℂ) * f.val x) := by
  change SchwartzMap.smulLeftCLM _ _ _ x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]
  exact congrArg ((x : ℂ) ^ k * ·) (logExponentialDecayTwist_apply J b f x)

private theorem scalarDecay_mellin_deriv {J : Set ℝ} (hJ : IsOpen J)
    (f : PositiveRealExponentialDecay J) (k : ℕ) {z : ℂ} (hz : z.re ∈ J) :
    iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z =
      mellin (fun t ↦ (Real.log t : ℂ) ^ k * f.val (Real.log t)) z := by
  obtain ⟨α, β, hz', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hz)
  have hint (σ : ℝ) (hσ : σ ∈ Ioo α β) (j : ℕ) :
      Integrable (fun x : ℝ ↦ f.val x * (x : ℂ) ^ j * Complex.exp ((σ : ℂ) * x)) := by
    apply (scalarMomentTwist J ⟨σ, hsub hσ⟩ j f).integrable.congr
    filter_upwards with x
    rw [scalarMomentTwist_apply, Complex.ofReal_exp, Complex.ofReal_mul]
    ring
  rw [show mellin (fun t ↦ f.val (Real.log t)) = _ from funext (mellin_logProfile f.val),
    (iteratedDeriv_exp_moment hint k hz').2.2,
    mellin_logProfile (fun x ↦ (x : ℂ) ^ k * f.val x)]
  apply integral_congr_ae
  filter_upwards with x
  ring

private def scalarMomentTrace (J : Set ℝ) (b : J) (k : ℕ) :
    PositiveRealExponentialDecay J →ₗ[ℂ] SchwartzMap ℝ ℂ :=
  let reflect := schwartzChangeVariable ℂ (F := ℂ)
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv
  let scale := schwartzChangeVariable ℂ (F := ℂ)
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi)⁻¹ (by positivity)).toContinuousLinearEquiv
  (reflect.trans ((FourierTransform.fourierCLE ℂ (SchwartzMap ℝ ℂ)).trans scale)).toLinearEquiv.toLinearMap.comp
    (scalarMomentTwist J b k)

open scoped FourierTransform in
private theorem scalarMomentTrace_apply {J : Set ℝ} (hJ : IsOpen J) (b : J) (k : ℕ)
    (f : PositiveRealExponentialDecay J) (y : ℝ) :
    scalarMomentTrace J b k f y = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t)))
      (verticalPoint b y) := by
  have hre : (verticalPoint b y).re = b := by simp
  rw [scalarDecay_mellin_deriv hJ f k (by rw [hre]; exact b.property), mellin_eq_fourier]
  let r := schwartzChangeVariable ℂ (F := ℂ)
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv (scalarMomentTwist J b k f)
  change 𝓕 r ((2 * Real.pi)⁻¹ * y) = _
  rw [SchwartzMap.fourier_coe]
  simp only [hre, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
    zero_add, Real.log_exp, div_eq_inv_mul]
  apply congrArg (fun h : ℝ → ℂ ↦ 𝓕 h ((2 * Real.pi)⁻¹ * y))
  funext x
  change scalarMomentTwist J b k f (-x) = _
  rw [scalarMomentTwist_apply, Complex.real_smul]
  simp only [mul_neg, neg_mul]
  ring

open scoped FourierTransform in
private theorem scalarMomentTrace_energy (J : Set ℝ) (b : J) (k : ℕ)
    (f : PositiveRealExponentialDecay J) :
    ∫ y : ℝ, ‖scalarMomentTrace J b k f y‖ ^ 2 =
      (2 * Real.pi) * ∫ x : ℝ, ‖scalarMomentTwist J b k f x‖ ^ 2 := by
  let r := schwartzChangeVariable ℂ (F := ℂ)
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv (scalarMomentTwist J b k f)
  change (∫ y : ℝ, ‖𝓕 r ((2 * Real.pi)⁻¹ * y)‖ ^ 2) = _
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖𝓕 r y‖ ^ 2),
    inv_inv, abs_of_pos (by positivity), smul_eq_mul, SchwartzMap.integral_norm_sq_fourier]
  congr 1
  exact integral_neg_eq_self (fun x : ℝ ↦ ‖scalarMomentTwist J b k f x‖ ^ 2) volume

private def scalarTraceFamily {ι : Type*} [Fintype ι] (σ : ι → ℝ) (N : ℕ)
    (J : Set ℝ) (hσ : ∀ i, σ i ∈ J) (ν : Measure ℝ) [ν.HasTemperateGrowth] :
    PositiveRealExponentialDecay J →ₗ[ℂ]
      PiLp 2 (fun _ : ι ↦ PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 ν)) :=
  let T (i : ι) (k : Fin (N + 1)) : PositiveRealExponentialDecay J →ₗ[ℂ] Lp ℂ 2 ν :=
    (Real.sqrt (N.choose k) : ℂ) •
      ((SchwartzMap.toLpCLM ℂ ℂ 2 ν).toLinearMap.comp (scalarMomentTrace J ⟨σ i, hσ i⟩ k))
  { toFun f := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun k ↦ T i k f
    map_add' f g := by ext i k : 2; exact (T i k).map_add f g
    map_smul' d f := by ext i k : 2; exact (T i k).map_smul d f }

private theorem scalarTraceFamily_rep {ι : Type*} [Fintype ι] (σ : ι → ℝ) (N : ℕ)
    {J : Set ℝ} (hJ : IsOpen J) (hσ : ∀ i, σ i ∈ J) (ν : Measure ℝ) [ν.HasTemperateGrowth]
    (f : PositiveRealExponentialDecay J) (i : ι) (k : Fin (N + 1)) :
    (scalarTraceFamily σ N J hσ ν f i k : ℝ → ℂ) =ᵐ[ν] fun y ↦
      (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint (σ i) y) :=
  (Lp.coeFn_smul _ _).trans ((((scalarMomentTrace J ⟨σ i, hσ i⟩ k f).coeFn_toLp 2 ν).trans
    (ae_of_all _ fun y ↦ scalarMomentTrace_apply hJ _ _ _ y)).mono fun _ h ↦ congrArg (_ * ·) h)

private theorem scalarTraceFamily_closure {ι : Type*} [Fintype ι] (σ : ι → ℝ) (N : ℕ)
    (ν : Measure ℝ) [ν.HasTemperateGrowth] :
    (scalarTraceFamily σ N univ (fun _ ↦ trivial) ν).range.topologicalClosure =
      hardySobolevTraceClosure σ N ν := by
  let T := scalarTraceFamily σ N univ (fun _ ↦ trivial) ν
  obtain ⟨M, hM, -⟩ := existsUnique_positiveRealFourierMellin univ isOpen_univ
    ordConnected_univ univ_nonempty
  have eqM (f : PositiveRealExponentialDecay univ) :
      (M f).val = mellin (fun t ↦ f.val (Real.log t)) := funext fun z ↦ hM f z trivial
  congr 1
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨M f, by rw [eqM]; exact scalarTraceFamily_rep σ N isOpen_univ _ ν f⟩
  · apply Submodule.span_le.mpr
    rintro u ⟨F, hu⟩
    obtain ⟨f, rfl⟩ := M.surjective F
    refine ⟨f, ?_⟩
    ext i k : 2
    apply Lp.ext
    exact (scalarTraceFamily_rep σ N isOpen_univ _ ν f i k).trans (eqM f ▸ hu i k).symm

private theorem scalarMomentTwist_sum_energy {J : Set ℝ} (b : J) (N : ℕ)
    (f : PositiveRealExponentialDecay J) :
    ∑ k : Fin (N + 1), (N.choose k : ℝ) * ∫ x : ℝ, ‖scalarMomentTwist J b k f x‖ ^ 2 =
      ∫ x : ℝ, ‖f.val x‖ ^ 2 * lineSobolevDensity b N x := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    rw [lineSobolevDensity_binomial, ← Fin.sum_univ_eq_sum_range, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [scalarMomentTwist_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [show 2 * (b : ℝ) * x = b * x + b * x by ring, Real.exp_add,
      pow_mul x 2, ← sq_abs x]
    ring
  · intro k _
    exact (((scalarMomentTwist J b k f).memLp 2 volume).norm.integrable_sq).const_mul _

private theorem scalarTraceFamily_energy {ι : Type*} [Fintype ι] (σ : ι → ℝ) (N : ℕ)
    {J : Set ℝ} (hσ : ∀ i, σ i ∈ J) (ν : Measure ℝ) [ν.HasTemperateGrowth] (c : ℝ)
    (hc : 0 ≤ c) (hν : ν = ENNReal.ofReal c • volume) (f : PositiveRealExponentialDecay J) :
    ‖scalarTraceFamily σ N J hσ ν f‖ ^ 2 =
      ∑ i, (c * (2 * Real.pi)) * ∫ x : ℝ, ‖f.val x‖ ^ 2 * lineSobolevDensity (σ i) N x := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.norm_sq_eq_of_L2, ← scalarMomentTwist_sum_energy ⟨σ i, hσ i⟩ N f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change ‖(Real.sqrt (N.choose k) : ℂ) • (scalarMomentTrace J ⟨σ i, hσ i⟩ k f).toLp 2 ν‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, hν,
    integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, scalarMomentTrace_energy]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Paper: Theorem 10.2.1.2(2), p. 556. The Mellin transform extends to an isometric
isomorphism from the b-line Sobolev space onto the b-line Hardy–Sobolev space. -/
theorem scalarLineSobolev_mellin (b : ℝ) (N : ℕ) :
    ∃ M : ScalarLineSobolev b N ≃ₗᵢ[ℂ] ScalarLineHardySobolev b N,
      ∀ (f : PositiveRealExponentialDecay univ) (u : ScalarLineSobolev b N),
        (u : ℝ → ℂ) =ᵐ[volume] f.val →
        ∀ k : Fin (N + 1), ((M u).val () k : ℝ → ℂ) =ᵐ[volume]
          fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t)))
            (verticalPoint b y) := by
  let c := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let ν := ENNReal.ofReal c • (volume : Measure ℝ)
  let : ν.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  let σ : Unit → ℝ := fun _ ↦ b
  let T := scalarTraceFamily σ N univ (fun _ ↦ trivial) ν
  let H := hardySobolevTraceClosure σ N ν
  have he : T.range.topologicalClosure = H := scalarTraceFamily_closure σ N ν
  let L := T.codRestrict H (fun f ↦ he ▸ T.range.le_topologicalClosure (LinearMap.mem_range_self T f))
  obtain ⟨j, _, hd, hj⟩ := scalarLineSobolev_dense b N
  have norm_eq (f : PositiveRealExponentialDecay univ) : ‖L f‖ = ‖j f‖ := by
    change ‖T f‖ = _
    rw [(hj f).2.2]
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
      (lineSobolevDensity_pos b N x).le)]
    have h := scalarTraceFamily_energy σ N (fun _ ↦ mem_univ _) ν c hc.le rfl f
    have hc' : c * (2 * Real.pi) = 1 := by dsimp [c]; field_simp
    simpa only [Fintype.sum_unique, hc', one_mul] using h
  have hclosed : IsClosed (H : Set (PiLp 2 (fun _ : Unit ↦ PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 ν)))) :=
    he ▸ T.range.isClosed_topologicalClosure
  let : CompleteSpace H := hclosed.completeSpace_coe
  let M := L.extendOfIsometry (e := j.toLinearMap) hd norm_eq
  have hsur : Surjective M := by
    apply (range_eq_univ.mp ?_)
    apply Set.eq_univ_of_forall
    intro v
    let C := range M
    have hC : IsClosed C := M.isometry.isClosedEmbedding.isClosed_range
    have hpre : IsClosed ((Subtype.val : H → _) '' C) :=
      hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hC
    have hsub : (T.range : Set _) ⊆ Subtype.val '' C := by
      rintro _ ⟨f, rfl⟩
      exact ⟨L f, ⟨j f, LinearMap.extendOfIsometry_eq _ hd norm_eq f⟩, rfl⟩
    obtain ⟨u, hu, huv⟩ := closure_minimal hsub hpre (show v.val ∈ T.range.topologicalClosure from he.symm ▸ v.property)
    exact (Subtype.ext huv : u = v) ▸ hu
  refine ⟨LinearIsometryEquiv.ofSurjective M hsur, ?_⟩
  intro f u hu k
  have hμ : (volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x)) ≪ volume :=
    withDensity_absolutelyContinuous _ _
  have huf : u = j f := Lp.ext (hμ.ae_eq (hu.trans (hj f).1.symm))
  subst u
  change ((M (j f)).val () k : ℝ → ℂ) =ᵐ[volume] _
  rw [show M (j f) = L f from LinearMap.extendOfIsometry_eq _ hd norm_eq f]
  have h := scalarTraceFamily_rep σ N isOpen_univ (fun _ ↦ trivial) ν f () k
  have hae : ae ν = ae volume := Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hc).ne' volume
  rw [hae] at h
  exact h

/-- Paper: Theorem 10.2.1.2(3), p. 556. The physical support summand consists of
the weighted L² classes supported over U in the logarithmic coordinate. -/
def lineSobolevSupported {X : Type*} [MeasurableSpace X] (μ : Measure X) (r : X → ℝ)
    (b : ℝ) (N : ℕ) (U : Set ℝ) : Submodule ℂ (LineSobolev μ r b N) :=
  (Submodule.span ℂ {f : LineSobolev μ r b N | (f : X → ℂ) =ᵐ[μ] (r ⁻¹' U).indicator (f : X → ℂ)}).topologicalClosure

instance instCompleteSpaceLineSobolevSupported {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (b : ℝ) (N : ℕ) (U : Set ℝ) :
    CompleteSpace (lineSobolevSupported μ r b N U) := by
  unfold lineSobolevSupported
  infer_instance

/-- Paper: Theorem 10.2.1.2(3), p. 556. The analytic support space is the closure
of the Mellin images of tests supported in the interior of the log support interval. -/
def hardySobolevLineSupported (b : ℝ) (N : ℕ) (U : Set ℝ) :
    Submodule ℂ (ScalarLineHardySobolev b N) :=
  (Submodule.span ℂ {u | ∃ f : PositiveRealExponentialDecay univ, tsupport f.val ⊆ interior U ∧
    ∀ k : Fin (N+1), (u.val () k : ℝ → ℂ) =ᵐ[volume] fun y ↦ (Real.sqrt (N.choose k) : ℂ) *
      iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint b y)}).topologicalClosure

instance instCompleteSpaceHardySobolevLineSupported (b : ℝ) (N : ℕ) (U : Set ℝ) :
    CompleteSpace (hardySobolevLineSupported b N U) := by
  unfold hardySobolevLineSupported
  infer_instance

/-- Paper: Theorem 10.2.1.2(3), p. 556. A half-plane function has boundary jet u
if its vertically restricted derivatives converge in the binomially scaled L² coordinates. -/
def HasHardySobolevLineTrace (b : ℝ) (N : ℕ) (D : Set ℝ) (F : ℂ → ℂ)
    (u : ScalarLineHardySobolev b N) : Prop :=
  ∀ k : Fin (N+1), Tendsto (fun σ : ℝ ↦ eLpNorm
    (fun y : ℝ ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) F (verticalPoint σ y) -
      u.val () k y) 2 volume) (𝓝[D] b) (𝓝 0)

/-- A scalar support summand is the fixed space of its cutoff projection. -/
private theorem mem_scalarLineSobolevSupported (b : ℝ) (N : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) (f : ScalarLineSobolev b N) :
    f ∈ lineSobolevSupported volume id b N U ↔
      (f : ℝ → ℂ) =ᵐ[volume] U.indicator (f : ℝ → ℂ) := by
  let ρ := lineSobolevDensity b N
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvol : volume ≪ μ :=
    withDensity_absolutelyContinuous' (continuous_lineSobolevDensity b N).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N x)).ne')
  obtain ⟨P, -, hP⟩ := hardySobolevCutoff_spec (μ := μ) hU
  let K : Submodule ℂ (ScalarLineSobolev b N) :=
    LinearMap.eqLocus (P : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) LinearMap.id
  have hK (g : ScalarLineSobolev b N) : g ∈ K ↔ (g : ℝ → ℂ) =ᵐ[volume] U.indicator g := by
    change P g = g ↔ _
    constructor
    · intro hg
      have he := (hP g).2.2
      rw [hg] at he
      exact hvol.ae_eq he
    · intro hg
      exact Lp.ext ((hP g).2.2.trans (hμ.ae_eq hg.symm))
  have hc : IsClosed (K : Set (ScalarLineSobolev b N)) := isClosed_eq P.continuous continuous_id
  have hs : {g : ScalarLineSobolev b N | (g : ℝ → ℂ) =ᵐ[volume] U.indicator g} = (K : Set _) :=
    Set.ext fun g ↦ by change _ ↔ g ∈ K; exact (hK g).symm
  change f ∈ (Submodule.span ℂ {g : ScalarLineSobolev b N |
    (g : ℝ → ℂ) =ᵐ[volume] U.indicator g}).topologicalClosure ↔ _
  rw [hs, Submodule.span_eq, hc.submodule_topologicalClosure_eq]
  exact hK f

/-- Tests supported in the interior are dense in a scalar support summand when its boundary
is null. -/
private theorem scalarLineSobolev_supported_dense (b : ℝ) (N : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) (hbd : U ≤ᵐ[volume] interior U) :
    closure {u : ScalarLineSobolev b N | ∃ f : PositiveRealExponentialDecay univ,
      tsupport f.val ⊆ interior U ∧ (u : ℝ → ℂ) =ᵐ[volume] f.val} =
        (lineSobolevSupported volume id b N U : Set (ScalarLineSobolev b N)) := by
  let ρ := lineSobolevDensity b N
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  let : IsLocallyFiniteMeasure μ :=
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_lineSobolevDensity b N)
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvol : volume ≪ μ :=
    withDensity_absolutelyContinuous' (continuous_lineSobolevDensity b N).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N x)).ne')
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {u | ∃ f : PositiveRealExponentialDecay univ,
          tsupport f.val ⊆ interior U ∧ (u : ℝ → ℂ) =ᵐ[volume] f.val}
      zero_mem' := ⟨0, by change tsupport (0 : ℝ → ℂ) ⊆ _; simp, hvol.ae_eq (Lp.coeFn_zero ℂ 2 μ)⟩
      add_mem' := by
        rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
        exact ⟨f + g, (tsupport_add f.val g.val).trans (union_subset hf hg),
          (hvol.ae_eq (Lp.coeFn_add u v)).trans (hu.add hv)⟩
      smul_mem' := by
        rintro d u ⟨f, hf, hu⟩
        exact ⟨d • f, (tsupport_comp_subset (g := fun z : ℂ ↦ d • z) (smul_zero d) f.val).trans hf,
          (hvol.ae_eq (Lp.coeFn_smul d u)).trans (hu.const_smul d)⟩ }
  let W : Submodule ℂ (Lp ℂ 2 μ) := lineSobolevSupported volume id b N U
  change closure (S : Set (Lp ℂ 2 μ)) = (W : Set (Lp ℂ 2 μ))
  apply le_antisymm
  · apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    rintro u ⟨f, hf, hu⟩
    apply (mem_scalarLineSobolevSupported b N hU u).2
    filter_upwards [hu] with x hx
    by_cases hm : x ∈ U
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, hx]
      exact image_eq_zero_of_notMem_tsupport fun ht ↦ hm (interior_subset (hf ht))
  · intro u hu
    change u ∈ S.topologicalClosure
    rw [← S.orthogonal_orthogonal_eq_closure]
    intro z hz
    have hz0 : ∀ᵐ x ∂μ, x ∈ interior U → z x = 0 := by
      apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((Lp.memLp z).locallyIntegrable one_le_two).locallyIntegrableOn _)
      intro g hgd hgc hg
      let φ := Complex.ofRealCLM ∘ g
      have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.ofRealCLM.contDiff.comp hgd
      have hcφ : HasCompactSupport φ := hgc.comp_left rfl
      have hmem : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
      have ht : hmem.toLp φ ∈ S :=
        ⟨⟨φ, mem_logExponentialDecaySubmodule_of_hasCompactSupport univ hcφ hφ⟩,
          (tsupport_comp_subset (g := Complex.ofRealCLM) rfl g).trans hg,
          hvol.ae_eq hmem.coeFn_toLp⟩
      refine (integral_congr_ae ?_).trans (show inner ℂ (hmem.toLp φ) z = 0 from hz _ ht)
      filter_upwards [hmem.coeFn_toLp] with x hx
      simp [hx, φ, Complex.real_smul, mul_comm]
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hz0, hμ.ae_le hbd, hμ.ae_eq ((mem_scalarLineSobolevSupported b N hU u).1 hu)]
      with x hz' hx hu'
    by_cases hm : x ∈ U
    · rw [hz' (hx hm), inner_zero_left]; rfl
    · rw [hu', indicator_of_notMem hm, inner_zero_right]; rfl

section

private theorem restrict_isometry_of_dense_support {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (W : Submodule ℂ E) (A : Set E) (B : Set F)
    (hA : closure A = (W : Set E)) (hB : e '' A = B) :
    ∃ T : W ≃ₗᵢ[ℂ] (Submodule.span ℂ B).topologicalClosure,
      ∀ f, (T f).val = e f.val := by
  let K := W.map (e : E →ₗ[ℂ] F)
  have hK : closure B = (K : Set F) := by
    change closure B = e '' (W : Set E)
    rw [← hB, ← hA]
    exact (e.toContinuousLinearEquiv.image_closure A).symm
  have hEq : K = (Submodule.span ℂ B).topologicalClosure := by
    apply le_antisymm
    · change (K : Set F) ⊆ _
      rw [← hK]
      exact Submodule.closure_subset_topologicalClosure_span B
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
      · rw [← hK]
        exact subset_closure
      · rw [← hK]
        exact isClosed_closure
  exact ⟨(e.submoduleMap W).trans (LinearIsometryEquiv.ofEq _ _ hEq), fun _ ↦ rfl⟩

end

/-- The Mellin isometry identifies the physical support summand with the closure of its
test traces. -/
private theorem scalarLineSobolev_mellin_supported (b : ℝ) (N : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) (hbd : U ≤ᵐ[volume] interior U) :
    ∃ E : lineSobolevSupported volume id b N U ≃ₗᵢ[ℂ] hardySobolevLineSupported b N U,
      ∀ f, (E f).val = (scalarLineSobolev_mellin b N).choose f.val := by
  let W := lineSobolevSupported volume id b N U
  let H := hardySobolevLineSupported b N U
  let M := (scalarLineSobolev_mellin b N).choose
  have hM := (scalarLineSobolev_mellin b N).choose_spec
  let A := {u : ScalarLineSobolev b N | ∃ f : PositiveRealExponentialDecay univ,
    tsupport f.val ⊆ interior U ∧ (u : ℝ → ℂ) =ᵐ[volume] f.val}
  let B := {u : ScalarLineHardySobolev b N | ∃ f : PositiveRealExponentialDecay univ,
    tsupport f.val ⊆ interior U ∧ ∀ k : Fin (N+1), (u.val () k : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ (Real.sqrt (N.choose k) : ℂ) *
        iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint b y)}
  have hAB : M '' A = B := by
    ext u
    constructor
    · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
      exact ⟨f, hf, hM f v hv⟩
    · rintro ⟨f, hf, hu⟩
      obtain ⟨j, _, _, hj⟩ := scalarLineSobolev_dense b N
      have hp : (j f : ℝ → ℂ) =ᵐ[volume] f.val := (hj f).1
      refine ⟨j f, ⟨f, hf, hp⟩, Subtype.ext ?_⟩
      ext i k : 2
      cases i
      apply Lp.ext
      rw [Measure.ae_ennreal_smul_measure_eq (c := ENNReal.ofReal (1 / (2 * Real.pi)))
        (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact (hM f (j f) hp k).trans (hu k).symm
  have hW : closure A = (W : Set _) := scalarLineSobolev_supported_dense b N hU hbd
  exact restrict_isometry_of_dense_support M W A B hW hAB

/-- A pointwise comparison of squared multipliers gives a contraction between weighted
L² spaces, with the stated representatives in the original measure. -/
private theorem weightedL2_multiply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ρ θ : X → ℝ} (hρ : Measurable ρ) (hθ : Measurable θ)
    (hρpos : ∀ x, 0 < ρ x) (hθpos : ∀ x, 0 < θ x) (w : X → ℂ) (hw : Measurable w)
    (hle : ∀ x, ‖w x‖ ^ 2 * θ x ≤ ρ x) :
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    let η := μ.withDensity (fun x ↦ ENNReal.ofReal (θ x))
    ∃ L : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 η, ∀ f, ‖L f‖ ≤ ‖f‖ ∧ (L f : X → ℂ) =ᵐ[μ] (fun x ↦ f x * w x) := by
  intro ν η
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hρ.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')
  have hμη : μ ≪ η := withDensity_absolutelyContinuous' hθ.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hθpos x)).ne')
  have hην : η ≪ ν := (withDensity_absolutelyContinuous _ _).trans hμν
  have hpt (f : Lp ℂ 2 ν) (x : X) : ‖f x * w x‖ ^ 2 * θ x ≤ ‖f x‖ ^ 2 * ρ x := by
    rw [norm_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle x) (sq_nonneg _)
  have hint (f : Lp ℂ 2 ν) : Integrable (fun x ↦ ‖f x * w x‖ ^ 2 * θ x) μ :=
    (weightedL2_norm_eq μ hρ hρpos f).1.mono'
      ((((Lp.aestronglyMeasurable f).mono_ac hμν).mul hw.aestronglyMeasurable).norm.pow 2 |>.mul hθ.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hθpos x).le)).le.trans (hpt f x))
  have mem (f : Lp ℂ 2 ν) : MemLp (fun x ↦ f x * w x) 2 η := by
    apply (memLp_two_iff_integrable_sq_norm (((Lp.aestronglyMeasurable f).mono_ac hην).mul hw.aestronglyMeasurable)).2
    apply (integrable_withDensity_iff hθ.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [Pi.mul_apply, ENNReal.toReal_ofReal (hθpos _).le] using hint f
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 η :=
    { toFun f := (mem f).toLp _
      map_add' f g := by
        apply Lp.ext
        filter_upwards [(mem (f + g)).coeFn_toLp, hην.ae_eq (Lp.coeFn_add f g),
          Lp.coeFn_add ((mem f).toLp _) ((mem g).toLp _), (mem f).coeFn_toLp, (mem g).coeFn_toLp] with x ha hb hc hd he
        simp only [ha, hb, hc, hd, he, Pi.add_apply, add_mul]
      map_smul' d f := by
        apply Lp.ext
        filter_upwards [(mem (d • f)).coeFn_toLp, hην.ae_eq (Lp.coeFn_smul d f),
          Lp.coeFn_smul d ((mem f).toLp _), (mem f).coeFn_toLp] with x ha hb hc hd
        change ((mem (d • f)).toLp _) x = (d • (mem f).toLp _) x
        rw [ha, hb, hc]
        change d * f x * w x = d * (((mem f).toLp _) x)
        rw [hd, mul_assoc] }
  have rep (f : Lp ℂ 2 ν) : (L f : X → ℂ) =ᵐ[μ] (fun x ↦ f x * w x) := hμη.ae_eq (mem f).coeFn_toLp
  have bound (f : Lp ℂ 2 ν) : ‖L f‖ ≤ ‖f‖ := by
    rw [(weightedL2_norm_eq μ hθ hθpos (L f)).2, (weightedL2_norm_eq μ hρ hρpos f).2]
    apply Real.sqrt_le_sqrt
    exact integral_mono_ae (weightedL2_norm_eq μ hθ hθpos (L f)).1 (weightedL2_norm_eq μ hρ hρpos f).1
      ((rep f).mono fun x hx ↦ (congrArg (fun t : ℂ ↦ ‖t‖ ^ 2 * θ x) hx).le.trans (hpt f x))
  exact ⟨L.mkContinuous 1 (by simpa only [one_mul] using bound), fun f ↦ ⟨bound f, rep f⟩⟩

private def boundaryMoment (d : ℝ) (k : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ k * (Real.exp (d * x) : ℂ)

private theorem continuous_boundaryMoment (d : ℝ) (k : ℕ) : Continuous (boundaryMoment d k) :=
  (Complex.continuous_ofReal.pow k).mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Paper: Definition 10.2.1.1, p. 556. Angular frequency has Plancherel measure dy/(2π). -/
def sobolevAngularHaar : Measure ℝ := ENNReal.ofReal (1 / (2 * Real.pi)) • volume

/-- Negating the angular frequency and dividing by 2π gives Mathlib’s Fourier frequency. -/
theorem angularFrequency_preserving :
    MeasurePreserving (fun y : ℝ ↦ (-(2 * Real.pi)⁻¹) * y) sobolevAngularHaar volume := by
  let d := (2 * Real.pi)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨by fun_prop, ?_⟩
  simp only [sobolevAngularHaar, one_div]
  change (ENNReal.ofReal d • (volume : Measure ℝ)).map (fun y ↦ (-d) • y) = volume
  rw [Measure.map_smul, Measure.map_addHaar_smul _ (neg_ne_zero.mpr hd.ne'), Module.finrank_self,
    pow_one, inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hd), smul_smul,
    ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_smul]
  fun_prop

open scoped FourierTransform in
/-- Paper: Definition 10.2.2.3, p. 567. Angular Fourier transform on L² with positive exponential. -/
def angularFourier : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 sobolevAngularHaar :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ angularFrequency_preserving).toContinuousLinearMap.comp
    (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- On an integrable profile the angular L² transform agrees almost everywhere with its integral. -/
theorem angularFourier_apply (f : Lp ℂ 2 (volume : Measure ℝ)) {g : ℝ → ℂ}
    (hg : Integrable g) (hf : (f : ℝ → ℂ) =ᵐ[volume] g) :
    (angularFourier f : ℝ → ℂ) =ᵐ[sobolevAngularHaar] fun y ↦ ∫ x, g x * Complex.exp ((y * x : ℝ) * Complex.I) := by
  open scoped FourierTransform in
  have hF := fourier_L2_coeFn_of_integrable f (hg.congr hf.symm)
  filter_upwards [Lp.coeFn_compMeasurePreserving ((Lp.fourierTransformₗᵢ ℝ ℂ) f) angularFrequency_preserving,
    angularFrequency_preserving.quasiMeasurePreserving.ae hF] with y h₁ h₂
  refine h₁.trans (h₂.trans ?_)
  rw [Real.fourier_eq']
  apply integral_congr_ae (hf.mono fun x hx ↦ ?_)
  rw [hx, smul_eq_mul, mul_comm (g x)]
  congr 2
  rw [real_inner_comm, Real.inner_apply]
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem boundaryMoment_kernel (v : ℂ) (d y x : ℝ) (k : ℕ) :
    v * boundaryMoment d k x * Complex.exp ((y*x : ℝ) * Complex.I) =
      v * (x : ℂ)^k * Complex.exp (verticalPoint d y * (x : ℂ)) := by
  unfold boundaryMoment
  rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [show verticalPoint d y * (x : ℂ) = (d : ℂ)*x + ((y : ℂ)*x)*Complex.I by ring, Complex.exp_add]
  ring

/-- Multiplying by a boundary moment of order at most `N` costs at most the source weight. -/
private theorem lineSobolev_boundaryMoment_sq_le (b : ℝ) (N : ℕ) {k : ℕ} (hk : k ≤ N) (x : ℝ) :
    ‖boundaryMoment b k x‖ ^ 2 ≤ lineSobolevDensity b N x := by
  have hp : (|x| ^ k) ^ 2 ≤ (1 + x ^ 2) ^ N := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith [sq_nonneg x]) hk)
  have he : Real.exp (b * x) ^ 2 = Real.exp (2 * b * x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  change ‖(x : ℂ) ^ k * (Real.exp (b * x) : ℂ)‖ ^ 2 ≤ Real.exp (2 * b * x) * (1 + x ^ 2) ^ N
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, he, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

private theorem lineSobolev_boundaryMoment_operator (b : ℝ) (N : ℕ) (k : Fin (N+1)) :
    ∃ L : ScalarLineSobolev b N →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f, ‖L f‖ ≤ ‖f‖ ∧ (L f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment b k x := by
  have hθ : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
  have h := weightedL2_multiply volume (continuous_lineSobolevDensity b N).measurable hθ.measurable
    (lineSobolevDensity_pos b N) (fun _ ↦ zero_lt_one) (boundaryMoment b k)
    (continuous_boundaryMoment b k).measurable (fun x ↦ by
      rw [mul_one]; exact lineSobolev_boundaryMoment_sq_le b N (Nat.lt_succ_iff.mp k.isLt) x)
  dsimp only at h
  rw [show (volume : Measure ℝ).withDensity (fun _ : ℝ ↦ ENNReal.ofReal 1) = volume from by
    rw [show (fun _ : ℝ ↦ ENNReal.ofReal 1) = (1 : ℝ → ℝ≥0∞) from
      funext fun _ ↦ ENNReal.ofReal_one, withDensity_one]] at h
  exact h

private theorem lineSobolev_mellin_boundaryMoment (b : ℝ) (N : ℕ) (k : Fin (N+1))
    (L : ScalarLineSobolev b N →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hL : ∀ f, (L f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment b k x)
    (f : ScalarLineSobolev b N) :
    ((scalarLineSobolev_mellin b N).choose f).val () k =
      (Real.sqrt (N.choose k) : ℂ) • angularFourier (L f) := by
  let M := (scalarLineSobolev_mellin b N).choose
  have hM := (scalarLineSobolev_mellin b N).choose_spec
  obtain ⟨j, _, hd, hj⟩ := scalarLineSobolev_dense b N
  apply hd.induction_on (p := fun u ↦ (M u).val () k =
    (Real.sqrt (N.choose k) : ℂ) • angularFourier (L u)) f
  · apply isClosed_eq
    · exact (PiLp.continuous_apply 2 _ k).comp
        ((PiLp.continuous_apply 2 _ ()).comp (continuous_subtype_val.comp M.continuous))
    · exact (angularFourier.continuous.comp L.continuous).const_smul (Real.sqrt (N.choose k) : ℂ)
  · intro φ
    have hv : ∀ x, scalarMomentTwist univ ⟨b, trivial⟩ k φ x =
        φ.val x * boundaryMoment b k x := fun x ↦ by
      rw [scalarMomentTwist_apply, boundaryMoment]
      ring
    have hi : Integrable (fun x ↦ φ.val x * boundaryMoment b k x) volume :=
      ((scalarMomentTwist univ ⟨b, trivial⟩ k φ).integrable (μ := volume)).congr (ae_of_all _ hv)
    have hinput := (hL (j φ)).trans ((hj φ).1.mono fun x hx ↦ congrArg (· * boundaryMoment b k x) hx)
    have ha := Measure.ae_ennreal_smul_measure_eq
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' (volume : Measure ℝ)
    apply Lp.ext
    change _ =ᵐ[sobolevAngularHaar] _
    have hφ := hM φ (j φ) (hj φ).1 k
    have hae : ae sobolevAngularHaar = ae (volume : Measure ℝ) := ha
    have hφ' := hae.le hφ
    filter_upwards [hφ', Lp.coeFn_smul (Real.sqrt (N.choose k) : ℂ) (angularFourier (L (j φ))),
      angularFourier_apply _ hi hinput] with y h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [Pi.smul_apply, smul_eq_mul, h₃,
      scalarDecay_mellin_deriv isOpen_univ φ k (mem_univ _),
      mellin_logProfile (fun x : ℝ ↦ (x : ℂ) ^ (k : ℕ) * φ.val x)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      dsimp only
      rw [boundaryMoment_kernel]
      ring

private theorem eNorm_angularFourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖angularFourier f‖ₑ = ‖f‖ₑ := by
  change ‖(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ angularFrequency_preserving)
    ((Lp.fourierTransformₗᵢ ℝ ℂ) f)‖ₑ = ‖f‖ₑ
  rw [LinearIsometry.eNorm_map, LinearIsometryEquiv.eNorm_map]

/-- Exponentiating an interior abscissa shift multiplies the boundary moment by the
corresponding real exponential. -/
private theorem boundaryMoment_shift (b σ : ℝ) (k : ℕ) (x : ℝ) :
    boundaryMoment σ k x = boundaryMoment b k x * (Real.exp ((σ - b) * x) : ℂ) := by
  rw [boundaryMoment, boundaryMoment, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

private theorem memLp_scalarLineSobolev_moment (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    {w : ℝ → ℂ} (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖w x‖ ^ 2 ≤ C * lineSobolevDensity b N x) :
    ∃ h : MemLp (fun x ↦ f x * w x) 2 volume,
      ‖h.toLp (fun x ↦ f x * w x)‖ ≤ Real.sqrt C * ‖f‖ := by
  let ρ := lineSobolevDensity b N
  have hρ := continuous_lineSobolevDensity b N
  have hpos := lineSobolevDensity_pos b N
  have hvol : volume ≪ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
    withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  have hf := (Lp.aestronglyMeasurable f).mono_ac hvol
  have hfm := hf.mul hw.aestronglyMeasurable
  obtain ⟨hi, he⟩ := weightedL2_norm_eq volume hρ.measurable hpos f
  have hle (x : ℝ) : ‖f x * w x‖ ^ 2 ≤ C * (‖f x‖ ^ 2 * ρ x) := by
    rw [norm_mul, mul_pow, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg _)
  have hint := (hi.const_mul C).mono' (hfm.norm.pow 2)
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hle x))
  have h : MemLp (fun x ↦ f x * w x) 2 volume := (memLp_two_iff_integrable_sq_norm hfm).2 hint
  refine ⟨h, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_⟩
  rw [← L2.integral_sq_norm (𝕜 := ℂ), he, mul_pow, Real.sq_sqrt hC,
    Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpos x).le)]
  calc
    _ = ∫ x, ‖f x * w x‖ ^ 2 :=
      integral_congr_ae (h.coeFn_toLp.mono fun x hx ↦ by rw [hx])
    _ ≤ ∫ x, C * (‖f x‖ ^ 2 * ρ x) := integral_mono hint (hi.const_mul C) hle
    _ = _ := integral_const_mul _ _

private theorem cutoffLaplace_integral_indicator {f : ℝ → ℂ} {U : Set ℝ}
    (hU : MeasurableSet U) (z : ℂ) :
    (∫ x in U, f x * Complex.exp (z * (x : ℂ))) =
      ∫ x, U.indicator f x * Complex.exp (z * (x : ℂ)) := by
  rw [← integral_indicator hU]
  congr 1
  funext x
  by_cases hx : x ∈ U <;> simp [hx]

/-- The cutoff Laplace integral is analytic wherever the real-axis moments are integrable. -/
private theorem cutoffLaplace_analytic {f : ℝ → ℂ} {D : Set ℝ} (hD : IsOpen D)
    (hi : ∀ σ ∈ D, ∀ k, Integrable (fun x ↦ f x * boundaryMoment σ k x) volume)
    (k : ℕ) {z : ℂ} (hz : z.re ∈ D) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (w * (x : ℂ))) z ∧
      Integrable (fun x ↦ f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) ∧
      iteratedDeriv k (fun w : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (w * (x : ℂ))) z =
        ∫ x : ℝ, f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) := by
  obtain ⟨α, β, hz', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds hz)
  have h := iteratedDeriv_exp_moment (h := f) (α := α) (β := β) (fun σ hσ n ↦ by
    simpa only [boundaryMoment, Complex.ofReal_exp, Complex.ofReal_mul, mul_assoc] using hi σ (hsub hσ) n)
    k hz'
  exact h

private theorem cutoffLaplace_fourier_ae {f : ℝ → ℂ} {D : Set ℝ} (hD : IsOpen D)
    (hi : ∀ σ ∈ D, ∀ k, Integrable (fun x ↦ f x * boundaryMoment σ k x) volume)
    {σ : ℝ} (hσ : σ ∈ D) (k : ℕ) (v : Lp ℂ 2 (volume : Measure ℝ))
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment σ k x) :
    (angularFourier v : ℝ → ℂ) =ᵐ[sobolevAngularHaar]
      fun y ↦ iteratedDeriv k (fun w : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (w * (x : ℂ)))
        (verticalPoint σ y) := by
  refine (angularFourier_apply v (hi σ hσ k) hv).trans (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [(cutoffLaplace_analytic hD hi k (z := verticalPoint σ y) (by simpa using hσ)).2.2]
  exact integral_congr_ae (ae_of_all _ fun x ↦ boundaryMoment_kernel _ _ _ _ _)

private theorem ae_sobolevAngularHaar : ae sobolevAngularHaar = ae (volume : Measure ℝ) :=
  Measure.ae_ennreal_smul_measure_eq
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' _

private theorem sobolevAngularHaar_scale :
    ENNReal.ofReal (2 * Real.pi) • sobolevAngularHaar = volume := by
  have ht : 0 < 2 * Real.pi := by positivity
  rw [sobolevAngularHaar, smul_smul, ← ENNReal.ofReal_mul ht.le]
  field_simp
  simp

private theorem memLp_angularFourier_volume (v : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (angularFourier v : ℝ → ℂ) 2 volume := by
  exact (Lp.memLp (angularFourier v)).of_measure_le_smul ENNReal.ofReal_ne_top
    sobolevAngularHaar_scale.ge

private theorem eLpNorm_volume_eq_angularHaar {g : ℝ → ℂ} (hg : AEStronglyMeasurable g sobolevAngularHaar) :
    eLpNorm g 2 volume = ENNReal.ofReal (2 * Real.pi) ^ (1 / (2 : ℝ)) * eLpNorm g 2 sobolevAngularHaar := by
  rw [← sobolevAngularHaar_scale, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hg]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

/-- A uniform pointwise bound on the interior twists gives the Hardy bounds for
the cutoff Laplace transform. -/
private theorem cutoffLaplace_isHardy (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    {U D : Set ℝ} (hU : MeasurableSet U) (hD : IsOpen D)
    (hint : ∀ σ ∈ D, ∀ k, Integrable (fun x ↦ U.indicator (⇑f) x * boundaryMoment σ k x))
    (hsgn : ∀ σ ∈ D, ∀ x ∈ U, (σ - b) * x ≤ 0) :
    IsHalfPlaneHardySobolev D N (fun z : ℂ ↦ ∫ x in U, f x * Complex.exp (z * (x : ℂ))) := by
  let g : ℝ → ℂ := U.indicator f
  simp only [cutoffLaplace_integral_indicator hU]
  refine ⟨fun z hz ↦ (cutoffLaplace_analytic hD hint 0 hz).1.differentiableAt.differentiableWithinAt,
    fun k hk ↦ ⟨‖f‖₊, fun σ hσ ↦ ?_⟩⟩
  have hw := (continuous_boundaryMoment σ k).measurable.indicator hU
  obtain ⟨hm, hn⟩ := memLp_scalarLineSobolev_moment b N f hw zero_le_one (C := 1) (by
    intro x
    rw [one_mul]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, boundaryMoment_shift b σ, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans
        (lineSobolev_boundaryMoment_sq_le b N hk x)
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (hsgn σ hσ x hx))
    · simp only [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact (lineSobolevDensity_pos b N x).le)
  let v := hm.toLp _
  have huv : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * boundaryMoment σ k x := by
    refine hm.coeFn_toLp.trans (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ U <;> simp [g, hx]
  have ha := cutoffLaplace_fourier_ae hD hint hσ k v huv
  have ha' := ha
  rw [ae_sobolevAngularHaar] at ha'
  refine ⟨(memLp_angularFourier_volume v).ae_eq ha', ?_⟩
  change eLpNorm _ 2 sobolevAngularHaar ≤ _
  rw [← eLpNorm_congr_ae ha, ← Lp.eNorm_def, eNorm_angularFourier]
  exact_mod_cast (show ‖v‖ ≤ ‖f‖ by simpa only [Real.sqrt_one, one_mul] using hn)

/-- Dominated convergence for the interior exponential twists of a supported moment. -/
private theorem cutoffMoment_tendsto (b : ℝ) {D U : Set ℝ} (g : ℝ → ℂ)
    (hg : MemLp g 2 volume) (hU : g =ᵐ[volume] U.indicator g)
    (v : ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (hv : ∀ σ ∈ D, (v σ : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ g x * (Real.exp ((σ - b) * x) : ℂ))
    {C : ℝ} (hbound : ∀ᶠ σ in 𝓝[D] b, ∀ x ∈ U, Real.exp ((σ - b) * x) ≤ C) :
    Tendsto v (𝓝[D] b) (𝓝 (hg.toLp g)) := by
  let G (σ x : ℝ) := g x * ((Real.exp ((σ - b) * x) : ℂ) - 1)
  have hmeas (σ : ℝ) : AEStronglyMeasurable (G σ) volume :=
    hg.aestronglyMeasurable.mul (by fun_prop)
  have hg₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hconv := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[D] b)
    (F := fun σ x ↦ ‖G σ x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ (C+1)^2 * ‖g x‖ ^ 2) (Eventually.of_forall fun σ ↦ (hmeas σ).norm.pow 2)
    (hbound.mono fun σ hσ ↦ by
      filter_upwards [hU] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hxU : x ∈ U
      · have hn : ‖(Real.exp ((σ-b)*x) : ℂ) - 1‖ ≤ C + 1 :=
          (norm_sub_le _ _).trans (by
            rw [norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact add_le_add_left (hσ x hxU) 1)
        rw [norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _)
      · rw [indicator_of_notMem hxU] at hx
        simp [G, hx])
    (hg₂.const_mul _) (ae_of_all _ fun x ↦ by
      have hc : Continuous fun σ ↦ ‖G σ x‖ ^ 2 := by dsimp [G]; fun_prop
      simpa [G] using (hc.tendsto b).mono_left nhdsWithin_le_nhds)
  have heq : ∀ᶠ σ in 𝓝[D] b, ‖v σ - hg.toLp g‖ ^ 2 = ∫ x, ‖G σ x‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [← L2.integral_sq_norm (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v σ) (hg.toLp g), hg.coeFn_toLp, hv σ hσ] with x h₁ h₂ h₃
    change ‖(v σ - hg.toLp g) x‖ ^ 2 = ‖g x * ((Real.exp ((σ - b) * x) : ℂ) - 1)‖ ^ 2
    rw [h₁, Pi.sub_apply, h₂, h₃, mul_sub, mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp hconv).congr' (heq.mono fun σ hσ ↦ by
    change √(∫ x, ‖G σ x‖ ^ 2) = ‖v σ - hg.toLp g‖
    rw [← hσ, Real.sqrt_sq (norm_nonneg _)])
  simpa only [integral_zero, Real.sqrt_zero] using hlim

/-- The L² limit of the interior Fourier transforms is the Mellin isometry's boundary jet. -/
private theorem cutoffLaplace_hasTrace (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    {U D : Set ℝ} (hD : IsOpen D) (hf : (f : ℝ → ℂ) =ᵐ[volume] U.indicator f)
    (hint : ∀ σ ∈ D, ∀ k, Integrable (fun x ↦ f x * boundaryMoment σ k x) volume)
    (hmem : ∀ σ ∈ D, ∀ k ≤ N, MemLp (fun x ↦ f x * boundaryMoment σ k x) 2 volume)
    {C : ℝ} (hbound : ∀ᶠ σ in 𝓝[D] b, ∀ x ∈ U, Real.exp ((σ - b) * x) ≤ C) :
    HasHardySobolevLineTrace b N D (fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ)))
      ((scalarLineSobolev_mellin b N).choose f) := by
  intro k
  classical
  let c : ℂ := Real.sqrt (N.choose k)
  let G (σ : ℝ) (x : ℝ) := f x * boundaryMoment σ k x
  obtain ⟨L, hL⟩ := lineSobolev_boundaryMoment_operator b N k
  have hg : MemLp (G b) 2 volume := (Lp.memLp (L f)).ae_eq (hL f).2
  let v (σ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
    if h : σ ∈ D then (hmem σ h k (Nat.lt_succ_iff.mp k.isLt)).toLp (G σ) else 0
  have hv (σ : ℝ) (hσ : σ ∈ D) : (v σ : ℝ → ℂ) =ᵐ[volume] G σ := by
    simpa only [v, dite_eq_left hσ] using (hmem σ hσ k (Nat.lt_succ_iff.mp k.isLt)).coeFn_toLp
  have hsupp : G b =ᵐ[volume] U.indicator (G b) := by
    filter_upwards [hf] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hx ⊢
      simp only [G, hx, zero_mul]
  have hconv := cutoffMoment_tendsto b (G b) hg hsupp v (fun σ hσ ↦ (hv σ hσ).mono fun x hx ↦ by
    rw [hx]; simp only [G, boundaryMoment_shift b σ, mul_assoc]) hbound
  have hL' : hg.toLp (G b) = L f := Lp.ext (hg.coeFn_toLp.trans (hL f).2.symm)
  rw [hL'] at hconv
  have htrace := lineSobolev_mellin_boundaryMoment b N k L (fun u ↦ (hL u).2) f
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun σ ↦ c • angularFourier (v σ))
    (c • angularFourier (L f))).mp
      (((angularFourier.continuous.const_smul c).tendsto (L f)).comp hconv)
  rw [← htrace] at hnorm
  let t := ENNReal.ofReal (2 * Real.pi)
  have ht : t ^ (1 / (2 : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have htr := ((ENNReal.continuous_const_mul ht).tendsto 0).comp hnorm
  simp only [mul_zero] at htr
  apply htr.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  let u := ((scalarLineSobolev_mellin b N).choose f).val () k
  have hrep := cutoffLaplace_fourier_ae hD hint hσ k (v σ) (hv σ hσ)
  have he := (Lp.coeFn_smul c (angularFourier (v σ))).trans (hrep.const_smul c)
  let q : ℝ → ℂ := fun y ↦ c *
    iteratedDeriv (k : ℕ) (fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ)))
      (verticalPoint σ y) - u y
  have he' : ((c • angularFourier (v σ) : Lp ℂ 2 sobolevAngularHaar) : ℝ → ℂ) - (u : ℝ → ℂ)
      =ᵐ[sobolevAngularHaar] q := by
    filter_upwards [he] with y hy
    simp only [Pi.sub_apply, hy, Pi.smul_apply, smul_eq_mul, q]
  have hmeas := ((Lp.aestronglyMeasurable (c • angularFourier (v σ))).sub
    (Lp.aestronglyMeasurable u)).congr he'
  change t ^ (1 / (2 : ℝ)) *
    eLpNorm (((c • angularFourier (v σ) : Lp ℂ 2 sobolevAngularHaar) : ℝ → ℂ) - ⇑u)
      2 sobolevAngularHaar = eLpNorm q 2 volume
  rw [eLpNorm_volume_eq_angularHaar hmeas, ← eLpNorm_congr_ae he']

/-- Restricting the scalar source to a compact set preserves unweighted square integrability. -/
private theorem scalarLineSobolev_memLp_restrict_compact (b : ℝ) (N : ℕ)
    (f : ScalarLineSobolev b N) {U : Set ℝ} (hU : IsCompact U) :
    MemLp (f : ℝ → ℂ) 2 (volume.restrict U) := by
  let ρ := lineSobolevDensity b N
  have hρ := continuous_lineSobolevDensity b N
  have hpos := lineSobolevDensity_pos b N
  have hcont : Continuous (fun x ↦ (ρ x)⁻¹) := hρ.inv₀ (fun x ↦ (hpos x).ne')
  obtain ⟨C, hC⟩ := hU.bddAbove_image hcont.continuousOn
  let w := U.indicator (fun _ ↦ (1 : ℂ))
  have hw : Measurable w := measurable_const.indicator hU.measurableSet
  obtain ⟨hm, -⟩ := memLp_scalarLineSobolev_moment b N f hw (le_max_left 0 C) (C := max 0 C) (by
    intro x
    by_cases hx : x ∈ U
    · simp only [w, indicator_of_mem hx, norm_one, one_pow]
      rw [← div_le_iff₀ (hpos x), one_div]
      exact (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · simp only [w, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_left _ _) (hpos x).le)
  refine (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).1
    (hm.ae_eq (ae_of_all _ fun x ↦ ?_))
  by_cases hx : x ∈ U <;> simp [w, hx]

/-- A continuous function on a compact set is square integrable for restricted Lebesgue measure. -/
private theorem memLp_restrict_compact_of_continuous {g : ℝ → ℂ}
    (hg : Continuous g) {U : Set ℝ} (hU : IsCompact U) :
    MemLp g 2 (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hU.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem hU.measurableSet).mono fun x hx ↦ hC ⟨x, hx, rfl⟩)

private theorem cutoffLaplace_compact_integrable {f : ℝ → ℂ} {U K : Set ℝ} (hU : MeasurableSet U)
    (hK : IsCompact K) (hsub : U ⊆ K) (hf : MemLp f 2 (volume.restrict K)) (σ : ℝ) (k : ℕ) :
    Integrable (fun x ↦ U.indicator f x * boundaryMoment σ k x) volume := by
  have hi : IntegrableOn (fun x ↦ f x * boundaryMoment σ k x) K volume :=
    hf.integrable_mul (memLp_restrict_compact_of_continuous (continuous_boundaryMoment σ k) hK)
  refine ((hi.mono_set hsub).integrable_indicator hU).congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ U <;> simp [hx]

private theorem cutoffLaplace_compact_growth (a : ℝ) {f : ℝ → ℂ} {U : Set ℝ}
    (hsub : U ⊆ Icc (-Real.log a) 0) (hf : MemLp f 2 (volume.restrict (Icc (-Real.log a) 0))) :
    HasSobolevPaleyWienerGrowth a (fun z : ℂ ↦ ∫ x in U, f x * Complex.exp (z * (x : ℂ))) := by
  let K := Icc (-Real.log a) 0
  refine ⟨√(∫ x in K, ‖f x‖ ^ 2), Real.sqrt_nonneg _, fun z ↦ ?_⟩
  let E (x : ℝ) := Complex.exp (z * (x : ℂ))
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hE₂ := memLp_restrict_compact_of_continuous hE (isCompact_Icc (a := -Real.log a) (b := 0))
  have hi : Integrable (fun x ↦ ‖f x‖ * ‖E x‖) (volume.restrict K) := hf.norm.integrable_mul hE₂.norm
  have hCS := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two)
    (by simpa only [ENNReal.ofReal_ofNat] using hf : MemLp f (ENNReal.ofReal 2) (volume.restrict K))
    (by simpa only [ENNReal.ofReal_ofNat] using hE₂ : MemLp E (ENNReal.ofReal 2) (volume.restrict K))
  have hsq (x : ℝ) : ‖E x‖ ^ (2 : ℝ) = Real.exp (2 * z.re * x) := by
    rw [Real.rpow_two]
    have hz : (z * (x : ℂ)).re = z.re * x := by simp
    change ‖Complex.exp (z * (x : ℂ))‖ ^ 2 = _
    rw [Complex.norm_exp, hz, sq, ← Real.exp_add]
    congr 1
    ring
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  refine (setIntegral_mono_set hi (ae_of_all _ fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (ae_of_all _ hsub)).trans ?_
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hsq] using hCS

private theorem cutoffLaplace_left_integrable (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (f : ScalarLineSobolev b N) {U : Set ℝ} (hU : MeasurableSet U) (hsub : U ⊆ Ici (-Real.log a))
    {σ : ℝ} (hσ : σ < b) (k : ℕ) :
    Integrable (fun x ↦ U.indicator (⇑f) x * boundaryMoment σ k x) volume := by
  obtain ⟨_, hΛ⟩ := lineSobolev_cutoff_moment_functional a b ha N k (σ : ℂ) (by simpa using hσ)
  refine (((hΛ f).1).indicator hU).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem (hsub hx),
      boundaryMoment, Complex.ofReal_exp, Complex.ofReal_mul, mul_assoc]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- An interior shift suppresses every polynomial moment on a ray bounded below. -/
private theorem exists_bound_pow_exp_of_ge (l : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, l ≤ x → |x| ^ k * Real.exp (-δ * x) ≤ C := by
  let D := (k.factorial : ℝ) / δ ^ k
  refine ⟨D * Real.exp (2 * δ * |l|), by dsimp [D]; positivity, fun x hx ↦ ?_⟩
  have hDP : 0 ≤ D := by dsimp [D]; positivity
  have hpow : |x| ^ k ≤ D * Real.exp (δ * |x|) := by
    have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp (δ * |x|) (mul_nonneg hδ.le (abs_nonneg x)) k)
    rw [mul_pow] at h
    dsimp [D]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ k)]
    simpa only [mul_comm] using h
  calc
    _ ≤ (D * Real.exp (δ * |x|)) * Real.exp (-δ * x) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = D * Real.exp (δ * |x| + -δ * x) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hDP
      have hx' : |x| - x ≤ 2 * |l| := by
        rcases le_total 0 x with hx₀ | hx₀
        · rw [abs_of_nonneg hx₀]
          linarith [abs_nonneg l]
        · rw [abs_of_nonpos hx₀]
          linarith [neg_abs_le l]
      nlinarith [mul_le_mul_of_nonneg_left hx' hδ.le]

private theorem cutoffLaplace_left_memLp (l b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    {σ : ℝ} (hσ : σ < b) (k : ℕ) (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici l).indicator f) :
    MemLp (fun x ↦ f x * boundaryMoment σ k x) 2 volume := by
  obtain ⟨C, hC, hCa⟩ := exists_bound_pow_exp_of_ge l (sub_pos.mpr hσ) k
  have hw := (continuous_boundaryMoment σ k).measurable.indicator (measurableSet_Ici (a := l))
  obtain ⟨hm, -⟩ := memLp_scalarLineSobolev_moment b N f hw (C := C ^ 2) (sq_nonneg _) (by
    intro x
    by_cases hx : x ∈ Ici l
    · rw [indicator_of_mem hx, boundaryMoment, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [show σ * x = -(b-σ) * x + b * x by ring, Real.exp_add, ← mul_assoc, mul_pow]
      have hle := pow_le_pow_left₀ (by positivity) (hCa x hx) 2
      refine (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans ?_
      have he : Real.exp (b * x) ^ 2 = Real.exp (2 * b * x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (exp_le_lineSobolevDensity b N x) (sq_nonneg _)
    · simp only [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (lineSobolevDensity_pos b N x).le)
  refine hm.ae_eq (hf.mono fun x hx ↦ ?_)
  dsimp only
  by_cases hxU : x ∈ Ici l
  · rw [indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU] at hx ⊢
    rw [hx, zero_mul, zero_mul]

private theorem cutoffLaplace_Ici_left_exp_bound (l b : ℝ) :
    ∀ᶠ σ in 𝓝[Iio b] b, ∀ x ∈ Ici l, Real.exp ((σ - b) * x) ≤ Real.exp |l| := by
  have hn : ∀ᶠ σ in 𝓝 b, b-1 < σ := Ioi_mem_nhds (by linarith)
  have hne : ∀ᶠ σ in 𝓝[Iio b] b, b-1 < σ := hn.filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, self_mem_nhdsWithin] with σ h₁ h₂ x hx
  apply Real.exp_le_exp.mpr
  have hs : σ - b ≤ 0 := sub_nonpos.mpr h₂.le
  have hle : (σ-b)*x ≤ (σ-b)*l := mul_le_mul_of_nonpos_left hx hs
  rcases le_total 0 l with hl | hl
  · exact hle.trans ((mul_nonpos_of_nonpos_of_nonneg hs hl).trans (abs_nonneg l))
  · exact hle.trans (by
      rw [abs_of_nonpos hl]
      nlinarith [mul_le_mul_of_nonpos_right (show -1 ≤ σ-b by linarith) hl])

/-- A boundary jet is unique whenever the abscissae accumulate at the boundary. -/
private theorem hardySobolevLineTrace_unique {b : ℝ} {N : ℕ} {D : Set ℝ} {F : ℂ → ℂ}
    [NeBot (𝓝[D] b)] {u v : ScalarLineHardySobolev b N}
    (hu : HasHardySobolevLineTrace b N D F u) (hv : HasHardySobolevLineTrace b N D F v) : u = v := by
  apply Subtype.ext
  ext i k : 2
  cases i
  apply Lp.ext
  apply ae_sobolevAngularHaar.le
  let p : ℝ → ℂ := u.val () k
  let q : ℝ → ℂ := v.val () k
  let G (σ y : ℝ) := (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) F (verticalPoint σ y)
  have hlim : Tendsto (fun σ ↦ eLpNorm (G σ - q) 2 volume + eLpNorm (G σ - p) 2 volume)
      (𝓝[D] b) (𝓝 0) := by
    have hp : Tendsto (fun σ ↦ eLpNorm (G σ - p) 2 volume) (𝓝[D] b) (𝓝 0) := hu k
    have hq : Tendsto (fun σ ↦ eLpNorm (G σ - q) 2 volume) (𝓝[D] b) (𝓝 0) := hv k
    simpa only [add_zero] using hq.add hp
  have hle (σ : ℝ) : eLpNorm (p - q) 2 volume ≤
      eLpNorm (G σ - q) 2 volume + eLpNorm (G σ - p) 2 volume := by
    have he : p - q = (G σ - q) - (G σ - p) := by abel
    rw [he]
    exact eLpNorm_sub_le one_le_two
  have hz : eLpNorm (p - q) 2 volume = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 hz] with y hy
  exact sub_eq_zero.mp hy

private theorem angularFourier_equiv :
    ∃ T : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 sobolevAngularHaar,
      ∀ f, T f = angularFourier f := by
  let a := -(2 * Real.pi)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let e := (LinearEquiv.smulOfNeZero ℝ ℝ a ha).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e sobolevAngularHaar volume := angularFrequency_preserving
  let L := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ e he
  have hsur : Surjective L := by
    intro v
    refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) v, ?_⟩
    change Lp.compMeasurePreserving e he _ = _
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [MeasurableEquiv.symm_comp_self] using Lp.compMeasurePreserving_id_apply v
  exact ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).trans (LinearIsometryEquiv.ofSurjective L hsur), fun _ ↦ rfl⟩

private theorem integral_norm_mul_le_L2 {μ : Measure ℝ} (v w : Lp ℂ 2 μ) :
    (∫ y, ‖v y * w y‖ ∂μ) ≤ ‖v‖ * ‖w‖ := by
  have hv : MemLp (v : ℝ → ℂ) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp v
  have hw : MemLp (w : ℝ → ℂ) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using Lp.memLp w
  simpa only [norm_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, L2.integral_sq_norm (𝕜 := ℂ),
    Real.sqrt_sq (norm_nonneg _)] using integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hv hw

/-- The opposite-sign vertical transform of a real compact test is the conjugate of its
angular Fourier transform after the real exponential twist. -/
private theorem hardy_compact_test_trace (φ : ℝ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (σ : ℝ) :
    ∃ v : Lp ℂ 2 (volume : Measure ℝ),
      (v : ℝ → ℂ) =ᵐ[volume] (fun x ↦ ((φ x * Real.exp (-σ*x) : ℝ) : ℂ)) ∧
      (fun y ↦ star (angularFourier v y)) =ᵐ[sobolevAngularHaar]
        (fun y ↦ ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-(verticalPoint σ y) * (x : ℂ))) := by
  let g (x : ℝ) := ((φ x * Real.exp (-σ*x) : ℝ) : ℂ)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgc : HasCompactSupport g := (hc.mul_right (f' := fun x ↦ Real.exp (-σ*x))).comp_left Complex.ofReal_zero
  have hm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  refine ⟨hm.toLp g, hm.coeFn_toLp, ?_⟩
  have hr := angularFourier_apply (hm.toLp g) (hg.integrable_of_hasCompactSupport hgc) hm.coeFn_toLp
  filter_upwards [hr] with y hy
  rw [hy]
  change (starRingEnd ℂ) (∫ x, g x * Complex.exp ((y*x : ℝ) * Complex.I)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    dsimp only
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [Complex.conj_ofReal]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc,
      ← Complex.exp_add, Complex.ofReal_mul]
    congr 2
    ring

/-- On a bounded range of abscissae the L² norms of the compact test twists are bounded. -/
private theorem hardy_compact_test_norm_bound (φ : ℝ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (T : ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (hT : ∀ σ, (T σ : ℝ → ℂ) =ᵐ[volume] (fun x ↦ ((φ x * Real.exp (-σ*x) : ℝ) : ℂ)))
    (c d : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc c d, ‖T σ‖ ≤ C := by
  obtain ⟨R, hR⟩ := hc.bddAbove_image continuous_abs.continuousOn
  let B := Real.exp ((|c| + |d|) * max R 0)
  let g (x : ℝ) := (φ x : ℂ)
  have hg : MemLp g 2 volume := (Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero)
  let v := hg.toLp g
  refine ⟨B * ‖v‖, mul_nonneg (Real.exp_pos _).le (norm_nonneg _), fun σ hσ ↦ ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hT σ, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx']
  by_cases h : x ∈ tsupport φ
  · have hσ' : |σ| ≤ |c|+|d| := abs_le.2 ⟨by linarith [hσ.1, neg_abs_le c, abs_nonneg d],
      by linarith [hσ.2, le_abs_self d, abs_nonneg c]⟩
    have hxR : |x| ≤ max R 0 := (hR ⟨x, h, rfl⟩).trans (le_max_left _ _)
    have hle : -σ*x ≤ (|c| + |d|) * max R 0 := by
      calc -σ*x ≤ |-σ * x| := le_abs_self _
        _ = |σ| * |x| := by rw [abs_mul, abs_neg]
        _ ≤ _ := mul_le_mul hσ' hxR (abs_nonneg _) (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    change |φ x| * _ ≤ B * ‖(φ x : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (abs_nonneg _)
  · simp [g, image_eq_zero_of_notMem_tsupport h, B]

/-- Equality of the bilinear pairings of the inverse Fourier line and its conjugate test. -/
private theorem hardy_compact_test_pairing
    (E : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 sobolevAngularHaar)
    (hE : ∀ f, E f = angularFourier f) (φ : ℝ → ℝ) (σ : ℝ) (u v : Lp ℂ 2 (volume : Measure ℝ))
    (hv : (v : ℝ → ℂ) =ᵐ[volume] (fun x ↦ ((φ x * Real.exp (-σ*x) : ℝ) : ℂ)))
    (F : ℂ → ℂ) (hu : (angularFourier u : ℝ → ℂ) =ᵐ[sobolevAngularHaar] fun y ↦ F (verticalPoint σ y))
    (hvt : (fun y ↦ star (angularFourier v y)) =ᵐ[sobolevAngularHaar]
      (fun y ↦ ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-(verticalPoint σ y) * (x : ℂ)))) :
    (∫ x, (φ x : ℂ) * (u x * (Real.exp (-σ*x) : ℂ))) =
      ∫ y, F (verticalPoint σ y) *
        (∫ x : ℝ, (φ x : ℂ) * Complex.exp (-(verticalPoint σ y) * (x : ℂ))) ∂sobolevAngularHaar := by
  calc
    _ = inner ℂ v u := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [RCLike.inner_apply, starRingEnd_apply, hx]
      change _ = u x * (starRingEnd ℂ) ((φ x * Real.exp (-σ*x) : ℝ) : ℂ)
      rw [Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    _ = inner ℂ (E v) (E u) := (E.inner_map_map _ _).symm
    _ = _ := by
      rw [hE, hE, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu, hvt] with y hy hz
      rw [RCLike.inner_apply, starRingEnd_apply, hy, hz]

private theorem hardy_twisted_locallyIntegrable (u : Lp ℂ 2 (volume : Measure ℝ)) (σ : ℝ) :
    LocallyIntegrable (fun x : ℝ ↦ u x * (Real.exp (-σ*x) : ℂ)) volume := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  have hu := (Lp.memLp u).mono_measure (Measure.restrict_le_self (s := K))
  have hd : Continuous (fun x : ℝ ↦ (Real.exp (-σ*x) : ℂ)) := by fun_prop
  exact hu.integrable_mul (memLp_restrict_compact_of_continuous hd hK)

/-- Cauchy deformation identifies the untwisted inverse Fourier profiles on any two
interior abscissae. Tests are real since they determine a complex locally integrable function. -/
private theorem hardy_left_line_transport (b : ℝ) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Iio b))
    (E : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 sobolevAngularHaar)
    (hE : ∀ f, E f = angularFourier f)
    (u : Iio b → Lp ℂ 2 (volume : Measure ℝ))
    (hu : ∀ σ, (angularFourier (u σ) : ℝ → ℂ) =ᵐ[sobolevAngularHaar] fun y ↦ F (verticalPoint σ y))
    (C : ℝ) (hC : ∀ σ, ‖u σ‖ ≤ C) (c d : Iio b) (hcd : c.val ≤ d.val) :
    (fun x : ℝ ↦ u c x * (Real.exp (-c.val*x) : ℂ)) =ᵐ[volume]
      fun x ↦ u d x * (Real.exp (-d.val*x) : ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq (hardy_twisted_locallyIntegrable (u c) c)
    (hardy_twisted_locallyIntegrable (u d) d)
  intro φ hφ hφc
  let P (z : ℂ) := ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-z * (x : ℂ))
  let G (z : ℂ) := F z * P z
  have hP : Differentiable ℂ P := by
    let g (x : ℝ) := (φ x : ℂ)
    have hg : Continuous g := Complex.continuous_ofReal.comp hφ.continuous
    have hgc : HasCompactSupport g := hφc.comp_left Complex.ofReal_zero
    have hi (σ : ℝ) (_ : σ ∈ (univ : Set ℝ)) (k : ℕ) :
        Integrable (fun x ↦ g x * boundaryMoment σ k x) :=
      (hg.mul (continuous_boundaryMoment σ k)).integrable_of_hasCompactSupport hgc.mul_right
    have hd : Differentiable ℂ (fun z : ℂ ↦ ∫ x, g x * Complex.exp (z * (x : ℂ))) :=
      fun z ↦ (cutoffLaplace_analytic isOpen_univ hi 0 (mem_univ z.re)).1.differentiableAt
    exact hd.comp differentiable_neg
  have hG : DifferentiableOn ℂ G (Complex.re ⁻¹' Iio b) := hF.mul hP.differentiableOn
  choose T hT hTF using hardy_compact_test_trace φ hφ.continuous hφc
  obtain ⟨B, -, hB⟩ := hardy_compact_test_norm_bound φ hφ.continuous hφc T hT c d
  have hle {σ : ℝ} (hs : σ ∈ Icc c.val d.val) : σ < b := hs.2.trans_lt d.property
  have hrep (σ : Iio b) : (fun y : ℝ ↦ G (verticalPoint σ y)) =ᵐ[sobolevAngularHaar]
      fun y ↦ angularFourier (u σ) y * star (angularFourier (T σ) y) := by
    filter_upwards [hu σ, hTF σ] with y hy hz
    exact congrArg₂ (· * ·) hy.symm hz.symm
  have hV (σ : ℝ) (hs : σ ∈ Icc c.val d.val) : Integrable (fun y : ℝ ↦ G (verticalPoint σ y)) := by
    let v : Iio b := ⟨σ, hle hs⟩
    have hi := (memLp_angularFourier_volume (u v)).integrable_mul
      (memLp_angularFourier_volume (T σ)).star
    exact hi.congr (ae_sobolevAngularHaar.symm.le (hrep v).symm)
  have hVb (σ : ℝ) (hs : σ ∈ Icc c.val d.val) :
      (∫ y : ℝ, ‖G (verticalPoint σ y)‖) ≤ (2*Real.pi) * (C*B) := by
    let v : Iio b := ⟨σ, hle hs⟩
    have hphase : (fun y : ℝ ↦ ‖G (verticalPoint σ y)‖) =ᵐ[sobolevAngularHaar]
        fun y ↦ ‖angularFourier (u v) y * angularFourier (T σ) y‖ := by
      filter_upwards [hrep v] with y hy
      rw [hy, norm_mul, norm_mul, norm_star]
    calc
      _ = (2*Real.pi) * ∫ y : ℝ, ‖G (verticalPoint σ y)‖ ∂sobolevAngularHaar := by
        calc
          _ = ∫ y : ℝ, ‖G (verticalPoint σ y)‖
                ∂(ENNReal.ofReal (2*Real.pi) • sobolevAngularHaar) :=
            (congrArg (fun μ : Measure ℝ ↦ ∫ y : ℝ, ‖G (verticalPoint σ y)‖ ∂μ) sobolevAngularHaar_scale).symm
          _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      _ = (2*Real.pi) * ∫ y, ‖angularFourier (u v) y * angularFourier (T σ) y‖ ∂sobolevAngularHaar := by
        rw [integral_congr_ae hphase]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (integral_norm_mul_le_L2 (angularFourier (u v)) (angularFourier (T σ))).trans ?_
        rw [← hE, ← hE, E.norm_map, E.norm_map]
        exact mul_le_mul (hC v) (hB σ hs) (norm_nonneg _) ((norm_nonneg (u v)).trans (hC v))
  have hσ := integral_vertical_eq_of_strip_L1 hG hcd
    (show Icc c.val d.val ⊆ Iio b from fun σ hσ ↦ hle hσ) hV hVb
  have hσ' : (∫ y : ℝ, G (verticalPoint c y) ∂sobolevAngularHaar) =
      ∫ y : ℝ, G (verticalPoint d y) ∂sobolevAngularHaar := by
    simp only [sobolevAngularHaar, integral_smul_measure, hσ]
  exact (hardy_compact_test_pairing E hE φ c _ _ (hT c) F (hu c) (hTF c)).trans
    (hσ'.trans (hardy_compact_test_pairing E hE φ d _ _ (hT d) F (hu d) (hTF d)).symm)

/-- Uniform square-integrability under increasingly negative real twists forces
the untwisted profile to vanish on the negative half-line. -/
private theorem hardy_left_kernel_supported {w : ℝ → ℂ} (hw : AEStronglyMeasurable w volume)
    (C : ℝ≥0) (v : ℕ → Lp ℂ 2 (volume : Measure ℝ))
    (hrep : ∀ n : ℕ, (v n : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ w x * (Real.exp (-((n : ℝ)+1)*x) : ℂ))
    (hC : ∀ n, ‖v n‖ₑ ≤ C) :
    w =ᵐ[volume] (Ici 0).indicator w := by
  have hh (ε : ℝ) (hε : 0 < ε) : (Iio (-ε)).indicator w =ᵐ[volume] 0 := by
    let q := (Iio (-ε)).indicator w
    have hmeas : AEStronglyMeasurable q volume := hw.indicator measurableSet_Iio
    have hbound (n : ℕ) : eLpNorm q 2 volume ≤ ENNReal.ofReal (Real.exp (-((n : ℝ)+1)*ε)) * C := by
      let t := -((n : ℝ)+1)
      have hle : ∀ᵐ x ∂volume, ‖q x‖ ≤ Real.exp (t * ε) * ‖v n x‖ := by
        filter_upwards [hrep n] with x hx
        change ‖(Iio (-ε)).indicator w x‖ ≤ _
        by_cases hx' : x ∈ Iio (-ε)
        · rw [indicator_of_mem hx', hx, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
          refine le_mul_of_one_le_right (norm_nonneg _) ?_
          rw [← Real.exp_add]
          exact Real.one_le_exp_iff.mpr (by
            have hxt : x < -ε := hx'
            have ht : t ≤ 0 := neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ)+1)
            change 0 ≤ t * ε + t * x
            nlinarith [mul_nonneg_of_nonpos_of_nonpos ht (show ε+x ≤ 0 by linarith)])
        · rw [indicator_of_notMem hx', norm_zero]
          positivity
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hle 2).trans ?_
      rw [← Lp.eNorm_def]
      gcongr; exact hC n
    have ht₀ : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht₁ : Tendsto (fun n : ℕ ↦ -((n : ℝ)+1)*ε) atTop atBot := by
      simpa only [neg_mul, mul_neg] using ht₀.atTop_mul_const_of_neg (neg_lt_zero.mpr hε)
    have hExp := (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp ht₁)
    have hLim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-((n : ℝ)+1)*ε)) * C) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using
        ((ENNReal.continuous_mul_const ENNReal.coe_ne_top).tendsto _).comp hExp
    exact (eLpNorm_eq_zero_iff two_ne_zero).1
      (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hLim hbound) bot_le)
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hLim : Tendsto (fun n ↦ -ε n) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1/((n : ℝ)+1)) atTop (𝓝 0)).neg
  filter_upwards [ae_all_iff.2 (fun n : ℕ ↦ hh (ε n) (hε n))] with x hx
  by_cases hx₀ : 0 ≤ x
  · exact (indicator_of_mem hx₀ _).symm
  · have hn := hLim.eventually (Ioi_mem_nhds (lt_of_not_ge hx₀))
    obtain ⟨n, hxn⟩ := hn.exists
    have hzero := hx n
    change (Iio (-ε n)).indicator w x = 0 at hzero
    rw [indicator_of_mem (show x ∈ Iio (-ε n) from hxn)] at hzero
    rw [indicator_of_notMem (show x ∉ Ici 0 from hx₀)]
    exact hzero

/-- The half-plane L² Paley–Wiener support argument. Untwisting the interior
inverse Fourier profiles gives a single boundary profile. -/
private theorem hardy_left_inverse_profiles (b : ℝ) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Iio b)) (C : ℝ≥0)
    (hC : ∀ σ ∈ Iio b, MemLp (fun y : ℝ ↦ F (verticalPoint σ y)) 2 volume ∧
      eLpNorm (fun y : ℝ ↦ F (verticalPoint σ y)) 2 sobolevAngularHaar ≤ C) :
    ∃ w : ℝ → ℂ, MemLp w 2 volume ∧ w =ᵐ[volume] (Ici 0).indicator w ∧
      ∀ σ : Iio b, ∃ v : Lp ℂ 2 (volume : Measure ℝ),
        (v : ℝ → ℂ) =ᵐ[volume] (fun x ↦ w x * (Real.exp ((σ.val-b)*x) : ℂ)) ∧
        (angularFourier v : ℝ → ℂ) =ᵐ[sobolevAngularHaar] fun y ↦ F (verticalPoint σ y) := by
  obtain ⟨E, hE⟩ := angularFourier_equiv
  let V (σ : Iio b) (y : ℝ) := F (verticalPoint σ y)
  have hVm (σ : Iio b) : MemLp (V σ) 2 sobolevAngularHaar :=
    (hC σ σ.property).1.smul_measure ENNReal.ofReal_ne_top
  let u (σ : Iio b) := E.symm ((hVm σ).toLp (V σ))
  have hu (σ : Iio b) : (angularFourier (u σ) : ℝ → ℂ) =ᵐ[sobolevAngularHaar] V σ := by
    rw [← hE, show E (u σ) = (hVm σ).toLp (V σ) from E.apply_symm_apply _]
    exact (hVm σ).coeFn_toLp
  have hU (σ : Iio b) : ‖u σ‖ₑ ≤ C := by
    rw [← eNorm_angularFourier, Lp.eNorm_def, eLpNorm_congr_ae (hu σ)]
    exact (hC σ σ.property).2
  have hU' (σ : Iio b) : ‖u σ‖ ≤ (C : ℝ) := by exact_mod_cast hU σ
  have he (s t : Iio b) :
      (fun x : ℝ ↦ u s x * (Real.exp (-s.val*x) : ℂ)) =ᵐ[volume]
        fun x ↦ u t x * (Real.exp (-t.val*x) : ℂ) :=
    if h : s.val ≤ t.val then hardy_left_line_transport b F hF E hE u hu C hU' s t h
    else (hardy_left_line_transport b F hF E hE u hu C hU' t s (le_of_not_ge h)).symm
  let d : Iio b := ⟨b - 1, by change b - 1 < b; linarith⟩
  let w (x : ℝ) := u d x * (Real.exp ((b-d.val)*x) : ℂ)
  have hw : AEStronglyMeasurable w volume := (Lp.aestronglyMeasurable (u d)).mul (by fun_prop)
  have htw (s : Iio b) : (u s : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ w x * (Real.exp ((s.val-b)*x) : ℂ) := by
    filter_upwards [he s d] with x hx
    have h := congrArg (· * (Real.exp (s.val*x) : ℂ)) hx
    simp only [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, mul_one] at h
    change u s x = (u d x * (Real.exp ((b-d.val)*x) : ℂ)) * (Real.exp ((s.val-b)*x) : ℂ)
    rw [h, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  let s (n : ℕ) : Iio b := ⟨b - 1 / ((n : ℝ) + 1),
    by change b - 1 / ((n : ℝ) + 1) < b; exact sub_lt_self _ (by positivity)⟩
  have hs : Tendsto (fun n ↦ (s n).val) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub b)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ u (s n) x) atTop (𝓝 (w x)) := by
    filter_upwards [ae_all_iff.2 (fun n : ℕ ↦ htw (s n))] with x hx
    have he' : Continuous (fun σ : ℝ ↦ w x * (Real.exp ((σ-b)*x) : ℂ)) := by fun_prop
    have h := (he'.tendsto b).comp hs
    simp only [sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one] at h
    exact h.congr (fun n ↦ (hx n).symm)
  have hbound : ∀ᶠ n in atTop, eLpNorm (u (s n) : ℝ → ℂ) 2 volume ≤ C :=
    Eventually.of_forall fun n ↦ by rw [← Lp.eNorm_def]; exact hU (s n)
  have hm : MemLp w 2 volume :=
    (Lp.eLpNorm_le_of_ae_tendsto hbound (fun n ↦ Lp.aestronglyMeasurable (u (s n))) hw hlim).trans_lt
      ENNReal.coe_lt_top
  let t (n : ℕ) : Iio b := ⟨b - ((n : ℝ)+1), by
    change b - ((n : ℝ) + 1) < b
    exact sub_lt_self _ (by positivity)⟩
  have hsupp := hardy_left_kernel_supported hw C (u ∘ t) (fun n ↦ (htw (t n)).mono fun x hx ↦ by
    change u (t n) x = _
    rw [hx]
    change w x * (Real.exp ((b - ((n : ℝ)+1)-b)*x) : ℂ) =
      w x * (Real.exp (-((n : ℝ)+1)*x) : ℂ)
    congr 3
    ring) fun n ↦ hU (t n)
  exact ⟨w, hm, hsupp, fun σ ↦ ⟨u σ, htw σ, hu σ⟩⟩

/-- The square-integrable boundary moments assemble into the weighted source class. -/
private theorem scalarLineSobolev_of_boundary_moments (b : ℝ) (N : ℕ) (w : ℝ → ℂ)
    (hw : MemLp w 2 volume) (hs : w =ᵐ[volume] (Ici 0).indicator w)
    (hM : ∀ k ≤ N, MemLp (fun x : ℝ ↦ w x * (x : ℂ)^k) 2 volume) :
    ∃ f : ScalarLineSobolev b N,
      (f : ℝ → ℂ) =ᵐ[volume] (fun x ↦ w x * (Real.exp (-b*x) : ℂ)) ∧
      (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f := by
  let ρ := lineSobolevDensity b N
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  let g (x : ℝ) := w x * (Real.exp (-b*x) : ℂ)
  have hρ := continuous_lineSobolevDensity b N
  have hpos := lineSobolevDensity_pos b N
  have hg : AEStronglyMeasurable g volume := hw.aestronglyMeasurable.mul (by fun_prop)
  have hint : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2 * ρ x) volume := by
    let F (k : ℕ) (x : ℝ) := (N.choose k : ℝ) * ‖w x * (x : ℂ) ^ k‖ ^ 2
    have hFin : Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.range (N+1), F k x) volume := by
      apply integrable_finsetSum
      intro k hk
      exact ((hM k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).norm.integrable_sq).const_mul _
    refine hFin.congr (ae_of_all _ fun x ↦ ?_)
    change ∑ k ∈ Finset.range (N+1), F k x = ‖w x * (Real.exp (-b*x) : ℂ)‖ ^ 2 * lineSobolevDensity b N x
    rw [lineSobolevDensity_binomial, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, ← Real.exp_nat_mul, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
    have hzero : (2 : ℕ) * (-b * x) + 2 * b * x = 0 := by push_cast; ring
    rw [hzero, Real.exp_zero, one_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (N.choose k : ℝ) * ‖w x * (x : ℂ)^k‖ ^ 2 = _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      ← pow_mul, mul_comm k 2, pow_mul, pow_mul x 2, sq_abs]
    ring
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hm : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hg.mono_ac (withDensity_absolutelyContinuous _ _))).2
    apply (integrable_withDensity_iff hρ.measurable.ennreal_ofReal hfin).2
    simpa only [ENNReal.toReal_ofReal (hpos _).le] using hint
  let f := hm.toLp g
  have hvol : volume ≪ μ :=
    withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  have hf : (f : ℝ → ℂ) =ᵐ[volume] g := hvol.ae_eq hm.coeFn_toLp
  refine ⟨f, hf, ?_⟩
  filter_upwards [hf, hs] with x hx hw'
  by_cases hm : x ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm] at hw' ⊢
    rw [hx]
    simp [g, hw']

private theorem cutoffLaplace_Ici_zero_integrable (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f)
    {σ : ℝ} (hσ : σ < b) (k : ℕ) :
    Integrable (fun x ↦ f x * boundaryMoment σ k x) := by
  refine (cutoffLaplace_left_integrable 2 b one_lt_two N f measurableSet_Ici
    (Ici_subset_Ici.mpr (neg_nonpos.mpr (Real.log_pos one_lt_two).le)) hσ k).congr ?_
  exact hf.symm.mono fun x hx ↦ congrArg (· * boundaryMoment σ k x) hx

/-- A physical profile supported on the nonnegative ray produces a left Hardy function. -/
private theorem scalarLineSobolev_leftLaplace (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f) :
    let F := fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))
    IsHalfPlaneHardySobolev (Iio b) N F ∧
      HasHardySobolevLineTrace b N (Iio b) F ((scalarLineSobolev_mellin b N).choose f) := by
  intro F
  have hi (σ : ℝ) (hσ : σ ∈ Iio b) (k : ℕ) : Integrable (fun x ↦ f x * boundaryMoment σ k x) :=
    cutoffLaplace_Ici_zero_integrable b N f hf hσ k
  have he : (fun z : ℂ ↦ ∫ x in Ici (0 : ℝ), f x * Complex.exp (z * (x : ℂ))) = F := by
    funext z
    rw [cutoffLaplace_integral_indicator measurableSet_Ici]
    exact integral_congr_ae (hf.symm.mono fun x hx ↦ congrArg (· * Complex.exp (z * (x : ℂ))) hx)
  have hs (σ : ℝ) (hσ : σ ∈ Iio b) (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : (σ-b)*x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hσ.le) hx
  constructor
  · rw [← he]
    exact cutoffLaplace_isHardy b N f measurableSet_Ici isOpen_Iio
      (fun σ hσ k ↦ (hi σ hσ k).congr (hf.mono fun x hx ↦ congrArg (· * boundaryMoment σ k x) hx)) hs
  · have hnear : ∀ᶠ σ in 𝓝[Iio b] b, σ ∈ Iio b := self_mem_nhdsWithin
    exact cutoffLaplace_hasTrace b N f isOpen_Iio hf hi
      (fun σ hσ k _ ↦ cutoffLaplace_left_memLp 0 b N f hσ k hf)
      (hnear.mono fun σ hσ x hx ↦ Real.exp_le_one_iff.mpr (hs σ hσ x hx))

/-- On an interior line the angular Fourier isometry preserves the norm of the
twisted physical moment. -/
private theorem cutoffLaplace_left_line_eLpNorm (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f)
    (k : ℕ) (σ : Iio b) :
    eLpNorm (fun y : ℝ ↦ iteratedDeriv k (fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ)))
      (verticalPoint σ y)) 2 sobolevAngularHaar =
        eLpNorm (fun x ↦ f x * boundaryMoment σ k x) 2 volume := by
  have hm := cutoffLaplace_left_memLp 0 b N f σ.property k hf
  let v := hm.toLp (fun x ↦ f x * boundaryMoment σ k x)
  have h := cutoffLaplace_fourier_ae isOpen_Iio (fun t ht n ↦
    cutoffLaplace_Ici_zero_integrable b N f hf ht n) σ.property k v hm.coeFn_toLp
  rw [← eLpNorm_congr_ae h, ← Lp.eNorm_def, eNorm_angularFourier,
    Lp.eNorm_def, eLpNorm_congr_ae hm.coeFn_toLp]

/-- Fatou's lemma on abscissae increasing to the boundary recovers the physical moment. -/
private theorem eLpNorm_boundaryMoment_le (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N) (k : ℕ)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f) (C : ℝ≥0∞)
    (hC : ∀ σ : Iio b, eLpNorm (fun x ↦ f x * boundaryMoment σ k x) 2 volume ≤ C) :
    eLpNorm (fun x ↦ f x * boundaryMoment b k x) 2 volume ≤ C := by
  let σ (n : ℕ) : Iio b := ⟨b - 1 / ((n : ℝ) + 1), by
    change b - 1 / ((n : ℝ) + 1) < b
    exact sub_lt_self _ (by positivity)⟩
  have hs : Tendsto (fun n ↦ (σ n).val) atTop (𝓝 b) := by
    simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub b
  have hfg : AEStronglyMeasurable (fun x ↦ f x * boundaryMoment b k x) volume :=
    (Lp.stronglyMeasurable f).aestronglyMeasurable.mul (continuous_boundaryMoment b k).aestronglyMeasurable
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall fun n ↦ hC (σ n))
    (fun n ↦ (cutoffLaplace_left_memLp 0 b N f (σ n).property k hf).aestronglyMeasurable)
    hfg (ae_of_all _ fun x ↦ ?_)
  have hcont : Continuous (fun t ↦ f x * boundaryMoment t k x) := by
    dsimp [boundaryMoment]
    fun_prop
  exact (hcont.tendsto b).comp hs

private theorem verticalPoint_re (σ y : ℝ) : (verticalPoint σ y).re = σ := by simp

/-- The inverse Hardy transform has all the weighted boundary moments and represents
the original function on the open left half-plane. -/
private theorem scalarLineSobolev_of_leftHardy (b : ℝ) (N : ℕ) (F : ℂ → ℂ)
    (hF : IsHalfPlaneHardySobolev (Iio b) N F) :
    ∃ f : ScalarLineSobolev b N, (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f ∧
      EqOn F (fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))) (Complex.re ⁻¹' Iio b) := by
  obtain ⟨C, hC⟩ := hF.2 0 (Nat.zero_le _)
  have hw' := hardy_left_inverse_profiles b F hF.1 C (fun σ hσ ↦ by
    simpa only [iteratedDeriv_zero, sobolevAngularHaar] using hC σ hσ)
  obtain ⟨w, hw, hs, hrep⟩ := hw'
  obtain ⟨f₀, hf₀, hsup₀⟩ := scalarLineSobolev_of_boundary_moments b 0 w hw hs (fun k hk ↦ by
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [h0, pow_zero, mul_one] using hw)
  let H (z : ℂ) := ∫ x : ℝ, f₀ x * Complex.exp (z * (x : ℂ))
  have hMoment (σ : ℝ) (k : ℕ) :
      (fun x : ℝ ↦ f₀ x * boundaryMoment σ k x) =ᵐ[volume]
        (fun x ↦ (w x * (x : ℂ)^k) * (Real.exp ((σ-b)*x) : ℂ)) := by
    filter_upwards [hf₀] with x hx
    rw [hx, boundaryMoment]
    calc
      _ = w x * (x : ℂ)^k * ((Real.exp (-b*x) : ℂ) * (Real.exp (σ*x) : ℂ)) := by ring
      _ = _ := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  have hH : DifferentiableOn ℂ H (Complex.re ⁻¹' Iio b) := fun z hz ↦
    (cutoffLaplace_analytic isOpen_Iio (fun σ hσ k ↦
      cutoffLaplace_Ici_zero_integrable b 0 f₀ hsup₀ hσ k) 0 hz).1.differentiableAt.differentiableWithinAt
  have hEq : EqOn F H (Complex.re ⁻¹' Iio b) := by
    intro z hz
    let t : Iio b := ⟨z.re, hz⟩
    obtain ⟨v, hv, hFv⟩ := hrep t
    have hvm : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ f₀ x * boundaryMoment t 0 x := by
      have he := hMoment t 0
      simp only [pow_zero, mul_one] at he
      exact hv.trans he.symm
    have hHv := cutoffLaplace_fourier_ae isOpen_Iio (fun σ hσ k ↦
      cutoffLaplace_Ici_zero_integrable b 0 f₀ hsup₀ hσ k) t.property 0 v hvm
    have h' : (fun y : ℝ ↦ F (verticalPoint t y)) =ᵐ[volume] fun y ↦ H (verticalPoint t y) :=
      ae_sobolevAngularHaar.symm.le (hFv.symm.trans (by simpa only [iteratedDeriv_zero] using hHv))
    have hmaps : MapsTo (verticalPoint t) univ (Complex.re ⁻¹' Iio b) := by
      intro y _
      change (verticalPoint t y).re ∈ Iio b
      rw [verticalPoint_re]
      exact t.property
    have hc₁ : Continuous (fun y ↦ F (verticalPoint t y)) :=
      continuousOn_univ.1 (hF.1.continuousOn.comp (by fun_prop) hmaps)
    have hc₂ : Continuous (fun y ↦ H (verticalPoint t y)) :=
      continuousOn_univ.1 (hH.continuousOn.comp (by fun_prop) hmaps)
    have hy := congrFun ((Continuous.ae_eq_iff_eq volume hc₁ hc₂).1 h') z.im
    rwa [show verticalPoint t z.im = z from Complex.re_add_im z] at hy
  have hlp (k : ℕ) (hk : k ≤ N) : MemLp (fun x : ℝ ↦ w x * (x : ℂ)^k) 2 volume := by
    obtain ⟨B, hB⟩ := hF.2 k hk
    have hnorm (σ : Iio b) : eLpNorm (fun x ↦ f₀ x * boundaryMoment σ k x) 2 volume ≤ B := by
      rw [← cutoffLaplace_left_line_eLpNorm b 0 f₀ hsup₀ k σ]
      have he : (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) =
          fun y ↦ iteratedDeriv k H (verticalPoint σ y) := funext fun y ↦
        hEq.iteratedDeriv_of_isOpen (isOpen_Iio.preimage Complex.continuous_re) k
          (show (verticalPoint σ y).re ∈ Iio b by rw [verticalPoint_re]; exact σ.property)
      change eLpNorm (fun y : ℝ ↦ iteratedDeriv k H (verticalPoint σ y)) 2 sobolevAngularHaar ≤ B
      rw [← he]
      exact (hB σ σ.property).2
    have he := hMoment b k
    simp only [sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one] at he
    rw [memLp_iff, ← eLpNorm_congr_ae he]
    exact (eLpNorm_boundaryMoment_le b 0 f₀ k hsup₀ B hnorm).trans_lt ENNReal.coe_lt_top
  obtain ⟨f, hf, hsup⟩ := scalarLineSobolev_of_boundary_moments b N w hw hs hlp
  refine ⟨f, hsup, fun z hz ↦ (hEq hz).trans ?_⟩
  exact integral_congr_ae ((hf₀.trans hf.symm).mono fun x hx ↦ congrArg (· * Complex.exp (z * (x : ℂ))) hx)

private theorem hasHardySobolevLineTrace_congr {b : ℝ} {N : ℕ} {D : Set ℝ} {F G : ℂ → ℂ}
    (hD : IsOpen D) {u : ScalarLineHardySobolev b N}
    (hEq : EqOn F G (Complex.re ⁻¹' D))
    (hG : HasHardySobolevLineTrace b N D G u) : HasHardySobolevLineTrace b N D F u := by
  intro k
  apply (hG k).congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  congr 1
  funext y
  rw [hEq.iteratedDeriv_of_isOpen (hD.preimage Complex.continuous_re) k
    (show (verticalPoint σ y).re ∈ D by simpa using hσ)]

private theorem ae_Ici_le_interior (c : ℝ) : (Ici c : Set ℝ) ≤ᵐ[volume] interior (Ici c) := by
  rw [interior_Ici]
  filter_upwards [volume.ae_ne c] with x hx
  exact fun h ↦ lt_of_le_of_ne h hx.symm

/-- Paper: Theorem 10.2.1.2(3), p. 556. Left-half-plane Hardy functions are
exactly the holomorphic functions with boundary traces in the nonnegative support summand. -/
theorem hardySobolevLineSupported_halfPlane (b : ℝ) (N : ℕ) :
    (∀ u : ScalarLineHardySobolev b N, u ∈ hardySobolevLineSupported b N (Ici 0) ↔
      ∃ F, IsHalfPlaneHardySobolev (Iio b) N F ∧ HasHardySobolevLineTrace b N (Iio b) F u) ∧
    ∀ F, IsHalfPlaneHardySobolev (Iio b) N F →
      ∃! u : ScalarLineHardySobolev b N, HasHardySobolevLineTrace b N (Iio b) F u := by
  let U := Ici (0 : ℝ)
  let W := lineSobolevSupported volume id b N U
  let H := hardySobolevLineSupported b N U
  have he := scalarLineSobolev_mellin_supported b N (U := U) measurableSet_Ici (ae_Ici_le_interior 0)
  let E : W ≃ₗᵢ[ℂ] H := he.choose
  have hrev (F : ℂ → ℂ) (hF : IsHalfPlaneHardySobolev (Iio b) N F) :
      ∃ u : H, HasHardySobolevLineTrace b N (Iio b) F u.val := by
    obtain ⟨f, hf, hrep⟩ := scalarLineSobolev_of_leftHardy b N F hF
    let v : W := ⟨f, (mem_scalarLineSobolevSupported b N (U := U) measurableSet_Ici f).2 hf⟩
    have ht := scalarLineSobolev_leftLaplace b N f hf
    dsimp only at ht
    refine ⟨E v, ?_⟩
    rw [he.choose_spec v]
    exact hasHardySobolevLineTrace_congr isOpen_Iio hrep ht.2
  refine ⟨fun u ↦ ⟨?_, ?_⟩, fun F hF ↦ ?_⟩
  · intro hu
    let f := E.symm ⟨u, hu⟩
    have hf := (mem_scalarLineSobolevSupported b N (U := U) measurableSet_Ici f.val).1 f.property
    have hM : (scalarLineSobolev_mellin b N).choose f.val = u :=
      (he.choose_spec f).symm.trans (congrArg Subtype.val (E.apply_symm_apply ⟨u, hu⟩))
    have ht := scalarLineSobolev_leftLaplace b N f.val hf
    dsimp only at ht
    rw [hM] at ht
    exact ⟨_, ht⟩
  · rintro ⟨F, hF, ht⟩
    obtain ⟨v, hv⟩ := hrev F hF
    exact hardySobolevLineTrace_unique ht hv ▸ v.property
  · obtain ⟨u, hu⟩ := hrev F hF
    exact ⟨u.val, hu, fun v hv ↦ hardySobolevLineTrace_unique hv hu⟩

/-- The interior moment norms have supremum equal to the boundary moment norm. -/
private theorem cutoffLaplace_left_iSup_eLpNorm (b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator f) (k : ℕ) :
    (⨆ σ : Iio b, eLpNorm (fun y : ℝ ↦
      iteratedDeriv k (fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))) (verticalPoint σ y))
      2 sobolevAngularHaar) = eLpNorm (fun x ↦ f x * boundaryMoment b k x) 2 volume := by
  simp_rw [cutoffLaplace_left_line_eLpNorm b N f hf k]
  apply le_antisymm
  · apply iSup_le
    intro σ
    refine eLpNorm_mono_ae (cutoffLaplace_left_memLp 0 b N f σ.property k hf).aestronglyMeasurable ?_
    filter_upwards [hf] with x hx
    by_cases hx' : x ∈ Ici (0 : ℝ)
    · rw [boundaryMoment_shift b σ, ← mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr σ.property.le) hx')
    · rw [indicator_of_notMem hx'] at hx
      simp [hx]
  · exact eLpNorm_boundaryMoment_le b N f k hf _ (fun σ ↦
      le_iSup (fun σ : Iio b ↦ eLpNorm (fun x ↦ f x * boundaryMoment σ k x) 2 volume) σ)

/-- Paper: Theorem 10.2.1.2(3), p. 556. The norm of a Hardy boundary trace is
the binomial sum of the squares of the uniform normalized line norms. -/
theorem hardySobolevLineTrace_norm (b : ℝ) (N : ℕ) (F : ℂ → ℂ)
    (hF : IsHalfPlaneHardySobolev (Iio b) N F) (u : ScalarLineHardySobolev b N)
    (hu : HasHardySobolevLineTrace b N (Iio b) F u) :
    ‖u‖ₑ ^ 2 = ∑ k ∈ Finset.range (N+1), (N.choose k : ℝ≥0∞) *
      (⨆ σ : Iio b, eLpNorm (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2
        (ENNReal.ofReal (1 / (2 * Real.pi)) • volume)) ^ 2 := by
  obtain ⟨f, hf, hrep⟩ := scalarLineSobolev_of_leftHardy b N F hF
  have ht := scalarLineSobolev_leftLaplace b N f hf
  dsimp only at ht
  have htr := hasHardySobolevLineTrace_congr isOpen_Iio hrep ht.2
  have heq := hardySobolevLineTrace_unique hu htr
  subst u
  let ν := sobolevAngularHaar
  let u := (scalarLineSobolev_mellin b N).choose f
  have hsum : ‖u‖ ^ 2 = ∑ k : Fin (N+1), ‖u.val () k‖ ^ 2 := by
    change ‖u.val‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, PiLp.norm_sq_eq_of_L2]
  have hs : ‖u‖ₑ ^ 2 = ∑ k : Fin (N+1), ‖u.val () k‖ₑ ^ 2 := by
    have h := congrArg ENNReal.ofReal hsum
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h
  change ‖u‖ₑ ^ 2 = _
  rw [hs, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨L, hL⟩ := lineSobolev_boundaryMoment_operator b N k
  have hL' := lineSobolev_mellin_boundaryMoment b N k L (fun g ↦ (hL g).2) f
  change u.val () k = _ at hL'
  have hs : (⨆ σ : Iio b, eLpNorm (fun y : ℝ ↦ iteratedDeriv (k : ℕ) F (verticalPoint σ y)) 2 ν) =
      ‖L f‖ₑ := by
    have hderiv (σ : Iio b) : (fun y : ℝ ↦ iteratedDeriv (k : ℕ) F (verticalPoint σ y)) =
        fun y ↦ iteratedDeriv (k : ℕ) (fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ)))
          (verticalPoint σ y) := funext fun y ↦
      hrep.iteratedDeriv_of_isOpen (isOpen_Iio.preimage Complex.continuous_re) k
        (show (verticalPoint σ y).re ∈ Iio b by rw [verticalPoint_re]; exact σ.property)
    simp_rw [hderiv]
    change (⨆ σ : Iio b, eLpNorm _ 2 sobolevAngularHaar) = ‖L f‖ₑ
    rw [cutoffLaplace_left_iSup_eLpNorm b N f hf k, Lp.eNorm_def, eLpNorm_congr_ae (hL f).2]
  change ‖u.val () k‖ₑ ^ 2 =
    (N.choose (k : ℕ) : ℝ≥0∞) * (⨆ σ : Iio b, eLpNorm (fun y ↦ iteratedDeriv (k : ℕ) F (verticalPoint σ y)) 2 ν) ^ 2
  rw [hs, hL']
  change ‖((Real.sqrt (N.choose k) : ℂ) • angularFourier (L f) : Lp ℂ 2 sobolevAngularHaar)‖ₑ ^ 2 =
    (N.choose (k : ℕ) : ℝ≥0∞) * ‖L f‖ₑ ^ 2
  rw [eNorm_smul, eNorm_angularFourier, mul_pow]
  congr 1
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_natCast _

private theorem cutoffLaplace_right_memLp (l b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    {σ : ℝ} (hσ : b ≤ σ) {k : ℕ} (hk : k ≤ N)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Icc l 0).indicator f) :
    MemLp (fun x ↦ f x * boundaryMoment σ k x) 2 volume := by
  have hw := (continuous_boundaryMoment σ k).measurable.indicator (measurableSet_Icc (a := l) (b := 0))
  obtain ⟨hm, -⟩ := memLp_scalarLineSobolev_moment b N f hw (C := 1) zero_le_one (by
    intro x
    rw [one_mul]
    by_cases hx : x ∈ Icc l 0
    · rw [indicator_of_mem hx, boundaryMoment_shift b σ, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans
        (lineSobolev_boundaryMoment_sq_le b N hk x)
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ) hx.2))
    · simp only [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact (lineSobolevDensity_pos b N x).le)
  refine hm.ae_eq (hf.mono fun x hx ↦ ?_)
  dsimp only
  by_cases hxU : x ∈ Icc l 0
  · rw [indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU] at hx ⊢
    rw [hx, zero_mul, zero_mul]

/-- The Laplace integral of a compactly supported Sobolev input has the Paley–Wiener
bound and the specified right-hand boundary jet. -/
private theorem scalarLineSobolev_compactLaplace (a b : ℝ) (N : ℕ) (f : ScalarLineSobolev b N)
    (hf : (f : ℝ → ℂ) =ᵐ[volume] (Icc (-Real.log a) 0).indicator f) :
    let F := fun z : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))
    Differentiable ℂ F ∧ IsHalfPlaneHardySobolev (Ioi b) N F ∧
      HasSobolevPaleyWienerGrowth a F ∧
      HasHardySobolevLineTrace b N (Ioi b) F ((scalarLineSobolev_mellin b N).choose f) := by
  intro F
  let K := Icc (-Real.log a) 0
  have hK : MeasurableSet K := measurableSet_Icc
  have hk : MemLp (f : ℝ → ℂ) 2 (volume.restrict K) :=
    scalarLineSobolev_memLp_restrict_compact b N f isCompact_Icc
  have hi (σ : ℝ) (k : ℕ) : Integrable (fun x ↦ K.indicator (⇑f) x * boundaryMoment σ k x) :=
    cutoffLaplace_compact_integrable hK isCompact_Icc Subset.rfl hk σ k
  have hF₁ : ∀ σ ∈ (univ : Set ℝ), ∀ k, Integrable (fun x ↦ f x * boundaryMoment σ k x) :=
    fun σ _ k ↦ (hi σ k).congr (hf.symm.mono fun x hx ↦ congrArg (· * boundaryMoment σ k x) hx)
  have he : (fun z : ℂ ↦ ∫ x in K, f x * Complex.exp (z * (x : ℂ))) = F := by
    funext z
    rw [cutoffLaplace_integral_indicator hK]
    exact integral_congr_ae (hf.symm.mono fun x hx ↦ congrArg (· * Complex.exp (z * (x : ℂ))) hx)
  have hs (σ : ℝ) (hσ : σ ∈ Ioi b) (x : ℝ) (hx : x ∈ K) : (σ-b)*x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ.le) hx.2
  refine ⟨fun z ↦ (cutoffLaplace_analytic isOpen_univ hF₁ 0 (mem_univ z.re)).1.differentiableAt,
    ?_, ?_, ?_⟩
  · rw [← he]
    exact cutoffLaplace_isHardy b N f hK isOpen_Ioi (fun σ _ ↦ hi σ) hs
  · rw [← he]
    exact cutoffLaplace_compact_growth a Subset.rfl hk
  · have hnear : ∀ᶠ σ in 𝓝[Ioi b] b, σ ∈ Ioi b := self_mem_nhdsWithin
    exact cutoffLaplace_hasTrace b N f isOpen_Ioi hf (fun σ _ ↦ hF₁ σ (mem_univ _))
      (fun σ hσ k hk ↦ cutoffLaplace_right_memLp (-Real.log a) b N f hσ.le hk hf)
      (hnear.mono fun σ hσ x hx ↦ Real.exp_le_one_iff.mpr (hs σ hσ x hx))

/-- The boundary of an entire right-half-plane Hardy function is square integrable,
by Fatou's lemma. -/
private theorem memLp_entireHardy_boundary (b : ℝ) (N : ℕ) {F : ℂ → ℂ} (hF : Continuous F)
    (hh : IsHalfPlaneHardySobolev (Ioi b) N F) :
    MemLp (fun y : ℝ ↦ F (verticalPoint b y)) 2 volume := by
  obtain ⟨C, hC⟩ := hh.2 0 (Nat.zero_le _)
  let σ (n : ℕ) := b + 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : σ n ∈ Ioi b := by
    change b < b + 1 / ((n : ℝ) + 1)
    exact lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto σ atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hc (s : ℝ) : Continuous (fun y : ℝ ↦ F (verticalPoint s y)) := hF.comp (by fun_prop)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun y : ℝ ↦ F (verticalPoint (σ n) y)) sobolevAngularHaar :=
    (hc (σ n)).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, eLpNorm (fun y : ℝ ↦ F (verticalPoint (σ n) y)) 2 sobolevAngularHaar ≤ C :=
    Eventually.of_forall fun n ↦ by simpa only [iteratedDeriv_zero, sobolevAngularHaar] using (hC (σ n) (hs n)).2
  have hconv : ∀ᵐ y : ℝ ∂sobolevAngularHaar, Tendsto (fun n ↦ F (verticalPoint (σ n) y)) atTop
      (𝓝 (F (verticalPoint b y))) := ae_of_all _ fun y ↦ by
    have h : Continuous (fun s : ℝ ↦ F (verticalPoint s y)) := hF.comp (by fun_prop)
    exact (h.tendsto b).comp ht
  have hmb := (hc b).aestronglyMeasurable (μ := sobolevAngularHaar)
  have hm : MemLp (fun y : ℝ ↦ F (verticalPoint b y)) 2 sobolevAngularHaar :=
    (Lp.eLpNorm_le_of_ae_tendsto hbound hmeas hmb hconv).trans_lt ENNReal.coe_lt_top
  exact hm.of_measure_le_smul ENNReal.ofReal_ne_top sobolevAngularHaar_scale.ge

/-- Centering the log-support interval converts the growth bound to exponential type. -/
private theorem paleyWiener_centered_growth (a b : ℝ) (ha : 1 < a) {F : ℂ → ℂ}
    (hF : HasSobolevPaleyWienerGrowth a F) :
    let A := Real.log a / 2
    let G := fun z : ℂ ↦ Complex.exp ((A : ℂ) * (z * Complex.I)) * F ((b : ℂ) + z * Complex.I)
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖G z‖ ≤ C * Real.exp (A * ‖z‖) := by
  intro A G
  obtain ⟨C, hC, hC'⟩ := hF
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hA : 0 < A := div_pos hlog two_pos
  have hL : Real.log a = 2 * A := by dsimp [A]; ring
  let K := Icc (-Real.log a) 0
  refine ⟨(C+1) * (Real.sqrt (Real.log a) * Real.exp (2*A*|b|)), by positivity, fun z ↦ ?_⟩
  let w := (b : ℂ) + z * Complex.I
  let s := (z * Complex.I).re
  let p := Real.exp (A*s)
  let q := Real.exp (2*A*|b| + A*‖z‖)
  have hpr : (((A : ℂ) * (z * Complex.I))).re = A*s := by simp [s]
  have hwr : w.re = b+s := by simp [w, s]
  have hs : |s| ≤ ‖z‖ := by
    calc |s| ≤ ‖z * Complex.I‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have hp (x : ℝ) (hx : x ∈ K) : p ^ 2 * Real.exp (2 * w.re * x) ≤ q ^ 2 := by
    have hxC : |x+A| ≤ A := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxB : |x| ≤ 2*A := by
      rw [abs_of_nonpos hx.2]
      linarith [hx.1]
    have h₁ : s * (x + A) ≤ ‖z‖ * A := by
      calc _ ≤ |s * (x+A)| := le_abs_self _
        _ = |s| * |x+A| := abs_mul _ _
        _ ≤ _ := mul_le_mul hs hxC (abs_nonneg _) (norm_nonneg _)
    have h₂ : b * x ≤ |b| * (2*A) := by
      calc _ ≤ |b*x| := le_abs_self _
        _ = |b| * |x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hxB (abs_nonneg _)
    dsimp only [p, q]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, hwr]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith)
  have hI : p * √(∫ x in K, Real.exp (2*w.re*x)) ≤ √(Real.log a) * q := by
    have hint : IntegrableOn (fun x : ℝ ↦ p ^ 2 * Real.exp (2*w.re*x)) K := by
      have hc : Continuous (fun x : ℝ ↦ p ^ 2 * Real.exp (2*w.re*x)) := by fun_prop
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
    have hconst : IntegrableOn (fun _ : ℝ ↦ q ^ 2) K := integrableOn_const isCompact_Icc.measure_lt_top.ne
    calc
      _ = √(∫ x in K, p ^ 2 * Real.exp (2*w.re*x)) := by
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
      _ ≤ √(∫ _ in K, q ^ 2) := Real.sqrt_le_sqrt (setIntegral_mono_on hint hconst measurableSet_Icc hp)
      _ = √(Real.log a) * q := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc, sub_neg_eq_add, zero_add,
          ENNReal.toReal_ofReal (Real.log_pos ha).le, smul_eq_mul, Real.sqrt_mul (Real.log_pos ha).le,
          Real.sqrt_sq (Real.exp_pos _).le]
  have hG : ‖G z‖ = p * ‖F w‖ := by
    change ‖Complex.exp ((A : ℂ) * (z * Complex.I)) * F w‖ = _
    rw [norm_mul, Complex.norm_exp, hpr]
  rw [hG]
  calc
    p * ‖F w‖ ≤ p * (C * √(∫ x in K, Real.exp (2*w.re*x))) :=
      mul_le_mul_of_nonneg_left (hC' w) (Real.exp_pos _).le
    _ = C * (p * √(∫ x in K, Real.exp (2*w.re*x))) := by ring
    _ ≤ C * (√(Real.log a) * q) := mul_le_mul_of_nonneg_left hI hC
    _ ≤ _ := by
      dsimp only [q]
      rw [Real.exp_add]
      calc
        _ = C * (√(Real.log a) * Real.exp (2*A*|b|)) * Real.exp (A*‖z‖) := by ring
        _ ≤ _ := by gcongr; linarith

/-- The translated Paley–Wiener profile is a weighted L² source class, and its
Laplace transform is the original entire function. -/
private theorem scalarLineSobolev_of_centered_interval (a b : ℝ) (N : ℕ)
    (F : ℂ → ℂ) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Ioo (-(Real.log a / 2)) (Real.log a / 2))))
    (hF : ∀ z : ℂ, Complex.exp (((Real.log a / 2 : ℝ) : ℂ) * (z * Complex.I)) *
        F ((b : ℂ) + z * Complex.I) =
        ∫ x in Ioo (-(Real.log a / 2)) (Real.log a / 2), g x * Complex.exp (Complex.I * (x : ℂ) * z)) :
    ∃ f : ScalarLineSobolev b N,
      (f : ℝ → ℂ) =ᵐ[volume] (Icc (-Real.log a) 0).indicator f ∧
      ∀ z : ℂ, F z = ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ)) := by
  let A := Real.log a / 2
  let J := Ioo (-Real.log a) 0
  let K := Icc (-Real.log a) 0
  let ρ := lineSobolevDensity b N
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hρ := continuous_lineSobolevDensity b N
  have hpos := lineSobolevDensity_pos b N
  have hL : Real.log a = 2*A := by dsimp [A]; ring
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight A
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume A
  have hJ : e ⁻¹' Ioo (-A) A = J := by
    ext x
    change -A < x+A ∧ x+A < A ↔ -Real.log a < x ∧ x < 0
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hg' : MemLp (fun x : ℝ ↦ g (x+A)) 2 (volume.restrict J) := by
    have h := hg.comp_measurePreserving
      (he.restrict_preimage_emb e.measurableEmbedding (Ioo (-A) A))
    rwa [hJ] at h
  let p (x : ℝ) := g (x+A) * (Real.exp (-b*x) : ℂ)
  let f := J.indicator p
  have hp : AEStronglyMeasurable p (volume.restrict J) :=
    hg'.aestronglyMeasurable.mul (by fun_prop)
  have hf : AEStronglyMeasurable f volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 hp
  have hs (x : ℝ) : ‖p x‖ ^ 2 * ρ x = ‖g (x+A)‖ ^ 2 * (1+x^2)^N := by
    change ‖g (x+A) * (Real.exp (-b*x) : ℂ)‖ ^ 2 * (Real.exp (2*b*x) * (1+x^2)^N) = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
    rw [show (2 : ℕ) * (-b*x) + 2*b*x = 0 by push_cast; ring, Real.exp_zero, one_mul]
  have hi : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * ρ x) volume := by
    have h₂ := (memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).1 hg'
    have hi' : IntegrableOn (fun x : ℝ ↦ ‖p x‖ ^ 2 * ρ x) J := by
      refine (h₂.const_mul ((1+(Real.log a)^2)^N)).mono'
        ((hp.norm.pow 2).mul hρ.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦ ?_))
      simp only [hs]
      rw [mul_comm ((1 + Real.log a ^ 2) ^ N)]
      have hx' : x ^ 2 ≤ Real.log a ^ 2 := by
        have hx₀ : x ≤ 0 := hx.2.le
        have hxL : -Real.log a ≤ x := hx.1.le
        nlinarith [mul_nonneg (show 0 ≤ Real.log a + x by linarith)
          (show 0 ≤ Real.log a - x by linarith)]
      have hPow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + x^2 by positivity)
        (add_le_add_right hx' 1) N
      rw [Real.norm_of_nonneg (show 0 ≤ ‖g (x+A)‖ ^ 2 * (1+x^2)^N by positivity)]
      exact mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
    refine (hi'.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ J <;> simp [f, hx]
  have hflt : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hmem : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hf.mono_ac (withDensity_absolutelyContinuous _ _))).2
    apply (integrable_withDensity_iff hρ.measurable.ennreal_ofReal hflt).2
    simpa only [ENNReal.toReal_ofReal (hpos _).le] using hi
  have habs : volume ≪ μ :=
    withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  let u : ScalarLineSobolev b N := hmem.toLp f
  have hu : (u : ℝ → ℂ) =ᵐ[volume] f := habs.ae_eq hmem.coeFn_toLp
  refine ⟨u, ?_, fun w ↦ ?_⟩
  · filter_upwards [hu] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx]
      change J.indicator p x = 0
      exact indicator_of_notMem (show x ∉ J from fun h' ↦ h (Ioo_subset_Icc_self h')) _
  · let z := (w - (b : ℂ)) / Complex.I
    have hz : z * Complex.I = w - (b : ℂ) := div_mul_cancel₀ _ Complex.I_ne_zero
    have hw : (b : ℂ) + z * Complex.I = w := by rw [hz]; ring
    have hphase (t : ℝ) : Complex.I * (t : ℂ) * z = (w - (b : ℂ)) * t := by
      rw [← hz]
      ring
    have hG := hF z
    change Complex.exp ((A : ℂ) * (z * Complex.I)) * F ((b : ℂ) + z * Complex.I) = _ at hG
    rw [hw, hz] at hG
    simp_rw [hphase] at hG
    calc
      F w = ∫ x in J, p x * Complex.exp (w * (x : ℂ)) := by
        apply mul_left_cancel₀ (Complex.exp_ne_zero ((A : ℂ)*(w-(b : ℂ))))
        rw [hG, ← integral_const_mul]
        have hchange := he.setIntegral_preimage_emb e.measurableEmbedding
          (fun t : ℝ ↦ g t * Complex.exp ((w - (b : ℂ)) * (t : ℂ))) (Ioo (-A) A)
        rw [hJ] at hchange
        rw [← hchange]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x _
        change g (x+A) * Complex.exp ((w-(b : ℂ))*((x+A : ℝ) : ℂ)) =
          Complex.exp ((A : ℂ)*(w-(b : ℂ))) * (p x * Complex.exp (w*(x : ℂ)))
        change _ = _ * ((g (x+A) * (Real.exp (-b*x) : ℂ)) * _)
        rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add]
        calc _ = g (x+A) * Complex.exp ((A : ℂ)*(w-(b : ℂ)) + (-(b : ℂ)*(x : ℂ) + w*(x : ℂ))) := by
              congr 2
              ring
          _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring
      _ = ∫ x : ℝ, u x * Complex.exp (w * (x : ℂ)) := by
        rw [cutoffLaplace_integral_indicator (U := J) measurableSet_Ioo]
        exact integral_congr_ae (hu.symm.mono fun x hx ↦ congrArg (· * Complex.exp (w * (x : ℂ))) hx)

private theorem ae_Icc_le_interior (a b : ℝ) : (Icc a b : Set ℝ) ≤ᵐ[volume] interior (Icc a b) := by
  rw [interior_Icc]
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with x h₁ h₂
  exact fun h ↦ ⟨lt_of_le_of_ne h.1 h₁.symm, lt_of_le_of_ne h.2 h₂⟩

/-- Paper: Theorem 10.2.1.2(3), p. 556. The finite support summand is precisely
the space of boundary traces of the entire right-half-plane Hardy functions satisfying
the global growth bound. -/
theorem hardySobolevLineSupported_paleyWiener (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (u : ScalarLineHardySobolev b N) :
    u ∈ hardySobolevLineSupported b N (Icc (-Real.log a) 0) ↔ ∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧ IsHalfPlaneHardySobolev (Ioi b) N F ∧
      HasSobolevPaleyWienerGrowth a F ∧ HasHardySobolevLineTrace b N (Ioi b) F u := by
  let K := Icc (-Real.log a) 0
  let W := lineSobolevSupported volume id b N K
  let H := hardySobolevLineSupported b N K
  have he := scalarLineSobolev_mellin_supported b N (U := K)
    measurableSet_Icc (ae_Icc_le_interior (-Real.log a) 0)
  let E : W ≃ₗᵢ[ℂ] H := he.choose
  change u ∈ H ↔ _
  constructor
  · intro hu
    let f := E.symm ⟨u, hu⟩
    have hf := (mem_scalarLineSobolevSupported b N (U := K) measurableSet_Icc f.val).1 f.property
    have hM : (scalarLineSobolev_mellin b N).choose f.val = u :=
      (he.choose_spec f).symm.trans (congrArg Subtype.val (E.apply_symm_apply ⟨u, hu⟩))
    have h := scalarLineSobolev_compactLaplace a b N f.val hf
    dsimp only at h
    rw [hM] at h
    exact ⟨_, h⟩
  · rintro ⟨F, hF, hh, hGrow, hTrace⟩
    let A := Real.log a / 2
    let G (z : ℂ) := Complex.exp ((A : ℂ) * (z * Complex.I)) * F ((b : ℂ) + z * Complex.I)
    have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
    have hFb := memLp_entireHardy_boundary b N hF.continuous hh
    have hm : MemLp (fun x : ℝ ↦ G x) 2 volume := by
      refine hFb.mono (hG.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ le_of_eq ?_)
      change ‖Complex.exp ((A : ℂ) * ((x : ℂ) * Complex.I)) * F (verticalPoint b x)‖ = _
      rw [norm_mul, Complex.norm_exp, show (((A : ℂ) * ((x : ℂ) * Complex.I))).re = 0 by simp,
        Real.exp_zero, one_mul]
    have hGB := paleyWiener_centered_growth a b ha hGrow
    obtain ⟨g, hg, hrep⟩ := (paleyWiener_interval A (div_pos (Real.log_pos ha) two_pos) G hG).2 ⟨hGB, hm⟩
    obtain ⟨f, hf, hEq⟩ := scalarLineSobolev_of_centered_interval a b N F g hg hrep
    have hfW := (mem_scalarLineSobolevSupported b N (U := K) measurableSet_Icc f).2 hf
    let v := E ⟨f, hfW⟩
    have h := scalarLineSobolev_compactLaplace a b N f hf
    dsimp only at h
    have ht := h.2.2.2
    rw [← funext hEq, ← he.choose_spec ⟨f, hfW⟩] at ht
    rw [hardySobolevLineTrace_unique hTrace ht]
    exact v.property

/-- Splitting at zero gives complementary cutoff coordinates on a scalar support summand. -/
private theorem scalarLineSobolev_cutoff_split (b : ℝ) (N : ℕ) {l : ℝ} (hl : l < 0) :
    let W := lineSobolevSupported volume id b N
    ∃ p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0), ∀ u,
      ((p u).1.val : ℝ → ℂ) =ᵐ[volume] (Ico l 0).indicator (u.val : ℝ → ℂ) ∧
      ((p u).2.val : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator (u.val : ℝ → ℂ) := by
  intro W
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x)
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvol : volume ≪ μ :=
    withDensity_absolutelyContinuous' (continuous_lineSobolevDensity b N).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N x)).ne')
  have project {V U : Set ℝ} (hV : MeasurableSet V) (hU : MeasurableSet U) (hsub : V ⊆ U) :
      ∃ P : W (Ici l) →L[ℂ] W U,
        ∀ u, ((P u).val : ℝ → ℂ) =ᵐ[volume] V.indicator (u.val : ℝ → ℂ) := by
    obtain ⟨P, -, hP⟩ := hardySobolevCutoff_spec (μ := μ) hV
    have hs (u : W (Ici l)) : P u.val ∈ W U := by
      apply (mem_scalarLineSobolevSupported b N hU _).2
      filter_upwards [hvol.ae_eq (hP u.val).2.2] with x hx
      by_cases h : x ∈ U
      · rw [indicator_of_mem h]
      · simp only [hx, indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h (hsub h'))]
    exact ⟨(P.comp (W (Ici l)).subtypeL).codRestrict (W U) hs,
      fun u ↦ hvol.ae_eq (hP u.val).2.2⟩
  obtain ⟨A, hA⟩ := project measurableSet_Ico measurableSet_Icc Ico_subset_Icc_self
  obtain ⟨B, hB⟩ := project measurableSet_Ici measurableSet_Ici (Subset.rfl : Ici (0 : ℝ) ⊆ Ici 0)
  let D := A.prod B
  have hsplit (u : W (Ici l)) : (A u).val + (B u).val = u.val := by
    apply Lp.ext
    apply hμ.ae_eq
    filter_upwards [hA u, hB u, hvol.ae_eq (Lp.coeFn_add (A u).val (B u).val),
      (mem_scalarLineSobolevSupported b N measurableSet_Ici u.val).1 u.property] with x h₁ h₂ h₃ h₄
    rw [h₃, Pi.add_apply, h₁, h₂]
    by_cases hx : 0 ≤ x
    · have hn : x ∉ Ico l 0 := fun h ↦ (not_lt_of_ge hx) h.2
      rw [indicator_of_notMem hn, indicator_of_mem hx, zero_add]
    · have hn : x ∉ Ici (0 : ℝ) := hx
      rw [indicator_of_notMem hn, add_zero, h₄]
      by_cases h : l ≤ x
      · have h' : x ∈ Ico l 0 := ⟨h, lt_of_not_ge hx⟩
        rw [indicator_of_mem h', indicator_of_mem h]
      · have hn' : x ∉ Ico l 0 := fun h' ↦ h h'.1
        simp only [indicator_of_notMem hn', indicator_of_notMem (show x ∉ Ici l from h)]
  have hinj : Injective D := by
    intro u v h
    change (A u, B u) = (A v, B v) at h
    apply Subtype.ext
    rw [← hsplit u, ← hsplit v, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have hsur : Surjective D := by
    rintro ⟨f, g⟩
    have hf := (mem_scalarLineSobolevSupported b N measurableSet_Icc _).1 f.property
    have hg := (mem_scalarLineSobolevSupported b N measurableSet_Ici _).1 g.property
    have hsu : f.val + g.val ∈ W (Ici l) := by
      apply (mem_scalarLineSobolevSupported b N measurableSet_Ici _).2
      filter_upwards [hf, hg, hvol.ae_eq (Lp.coeFn_add f.val g.val)] with x h₁ h₂ h₃
      by_cases hx : l ≤ x
      · rw [indicator_of_mem hx]
      · have hL' : x ∉ Icc l 0 := fun h ↦ hx h.1
        have hR' : x ∉ Ici (0 : ℝ) := fun h ↦ hx (hl.le.trans h)
        rw [indicator_of_notMem hx, h₃, Pi.add_apply, h₁, h₂,
          indicator_of_notMem hL', indicator_of_notMem hR', add_zero]
    let u : W (Ici l) := ⟨f.val + g.val, hsu⟩
    refine ⟨u, Prod.ext (Subtype.ext (Lp.ext (hμ.ae_eq ?_))) (Subtype.ext (Lp.ext (hμ.ae_eq ?_)))⟩
    · filter_upwards [hA u, hf, hg, hvol.ae_eq (Lp.coeFn_add f.val g.val), volume.ae_ne (0 : ℝ)]
        with x h₁ h₂ h₃ h₄ h₀
      change (A u).val x = f.val x
      rw [h₁]
      by_cases hx : x ∈ Ico l 0
      · have hn : x ∉ Ici (0 : ℝ) := fun h ↦ hx.2.not_ge h
        rw [indicator_of_mem hx, show u.val x = f.val x + g.val x from h₄,
          h₃, indicator_of_notMem hn, add_zero]
      · have hn : x ∉ Icc l 0 := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 h₀⟩
        rw [indicator_of_notMem hx, h₂, indicator_of_notMem hn]
    · filter_upwards [hB u, hf, hvol.ae_eq (Lp.coeFn_add f.val g.val), volume.ae_ne (0 : ℝ), hg]
        with x h₁ h₂ h₃ h₀ h₄
      change (B u).val x = g.val x
      rw [h₁]
      by_cases hx : x ∈ Ici (0 : ℝ)
      · have hn : x ∉ Icc l 0 := fun h ↦ h₀ (le_antisymm h.2 hx)
        rw [indicator_of_mem hx, show u.val x = f.val x + g.val x from h₃,
          h₂, indicator_of_notMem hn, zero_add]
      · rw [indicator_of_notMem hx, h₄, indicator_of_notMem hx]
  let p := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  exact ⟨p, fun u ↦ ⟨hA u, hB u⟩⟩

section

private theorem exists_transported_cutoff_split {E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    (L : E₁ ≃ₗᵢ[ℂ] F₁) (M : E₂ ≃ₗᵢ[ℂ] F₂) (R : E₃ ≃ₗᵢ[ℂ] F₃)
    (p : E₂ ≃L[ℂ] E₁ × E₃) :
    ∃ q : F₂ ≃L[ℂ] F₁ × F₃, ∀ u, q (M u) = (L (p u).1, R (p u).2) := by
  let q := (M.symm.toContinuousLinearEquiv.trans p).trans
    (L.toContinuousLinearEquiv.prodCongr R.toContinuousLinearEquiv)
  refine ⟨q, fun u ↦ ?_⟩
  change (L (p (M.symm (M u))).1, R (p (M.symm (M u))).2) = _
  rw [M.symm_apply_apply]

end

/-- Paper: Theorem 10.2.1.2(3), p. 556. The two support projections split each
row. The three vertical isometries restrict the full Mellin isometry and commute with
these splittings. The left summand is the Paley–Wiener space and the right is the
left-half-plane Hardy space in boundary coordinates. -/
theorem scalarLineSobolev_cutoff_diagram (a b : ℝ) (ha : 1 < a) (N : ℕ) :
    let l := -Real.log a
    let W := lineSobolevSupported volume id b N
    let H := hardySobolevLineSupported b N
    let M₀ := (scalarLineSobolev_mellin b N).choose
    ∃ (L : W (Icc l 0) ≃ₗᵢ[ℂ] H (Icc l 0)) (M : W (Ici l) ≃ₗᵢ[ℂ] H (Ici l))
      (R : W (Ici 0) ≃ₗᵢ[ℂ] H (Ici 0)) (p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0))
      (q : H (Ici l) ≃L[ℂ] H (Icc l 0) × H (Ici 0)),
      (∀ u, (L u).val = M₀ u.val) ∧ (∀ u, (M u).val = M₀ u.val) ∧
      (∀ u, (R u).val = M₀ u.val) ∧ ∀ u, q (M u) = (L (p u).1, R (p u).2) ∧
        ((p u).1.val : ℝ → ℂ) =ᵐ[volume] (Ico l 0).indicator (u.val : ℝ → ℂ) ∧
        ((p u).2.val : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator (u.val : ℝ → ℂ) := by
  intro l W H M₀
  have hl : l < 0 := neg_neg_of_pos (Real.log_pos ha)
  have hleft := scalarLineSobolev_mellin_supported b N (U := Icc l 0) measurableSet_Icc (ae_Icc_le_interior l 0)
  have hmid := scalarLineSobolev_mellin_supported b N (U := Ici l) measurableSet_Ici (ae_Ici_le_interior l)
  have hright := scalarLineSobolev_mellin_supported b N (U := Ici 0) measurableSet_Ici (ae_Ici_le_interior 0)
  let L : W (Icc l 0) ≃ₗᵢ[ℂ] H (Icc l 0) := hleft.choose
  let M : W (Ici l) ≃ₗᵢ[ℂ] H (Ici l) := hmid.choose
  let R : W (Ici 0) ≃ₗᵢ[ℂ] H (Ici 0) := hright.choose
  have hsplit := scalarLineSobolev_cutoff_split b N hl
  let p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0) := hsplit.choose
  have htransport := exists_transported_cutoff_split L M R p
  let q : H (Ici l) ≃L[ℂ] H (Icc l 0) × H (Ici 0) := htransport.choose
  refine ⟨L, M, R, p, q, ?_, ?_, ?_, ?_⟩
  · exact hleft.choose_spec
  · exact hmid.choose_spec
  · exact hright.choose_spec
  · exact fun u ↦ ⟨htransport.choose_spec u, hsplit.choose_spec u⟩

/-- Paper: Corollary 10.2.1.3, p. 559. The supported Mellin integral has the Mellin
isometry's image of the input as its boundary jet. All derivatives are square integrable
on each interior line. Splitting at log radius zero gives the Hardy and Paley–Wiener parts. -/
theorem scalarLineSobolev_cutoff_decomposition (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (f : ScalarLineSobolev b N) (hf : (f : ℝ → ℂ) =ᵐ[volume] (Ici (-Real.log a)).indicator f) :
    let M := fun (U : Set ℝ) (z : ℂ) ↦ ∫ x in U, f x * Complex.exp (z * (x : ℂ))
    let F := M univ
    let H := M (Ici 0)
    let P := M (Ico (-Real.log a) 0)
    DifferentiableOn ℂ F (Complex.re ⁻¹' Iio b) ∧
      (∀ σ < b, ∀ k : ℕ, MemLp (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2 volume) ∧
      IsHalfPlaneHardySobolev (Iio b) N H ∧ Differentiable ℂ P ∧
      IsHalfPlaneHardySobolev (Ioi b) N P ∧ HasSobolevPaleyWienerGrowth a P ∧
      HasHardySobolevLineTrace b N (Iio b) F ((scalarLineSobolev_mellin b N).choose f) ∧
      ∀ z : ℂ, z.re < b → F z = H z + P z := by
  intro M F H P
  let l := -Real.log a
  let J := Ico l 0
  let K := Icc l 0
  have hl : l < 0 := neg_neg_of_pos (Real.log_pos ha)
  let g : ℝ → ℂ := (Ici (0 : ℝ)).indicator f
  let p : ℝ → ℂ := J.indicator f
  have hk : MemLp (f : ℝ → ℂ) 2 (volume.restrict K) :=
    scalarLineSobolev_memLp_restrict_compact b N f isCompact_Icc
  have hP₁ : ∀ σ ∈ (univ : Set ℝ), ∀ k, Integrable (fun x ↦ p x * boundaryMoment σ k x) :=
    fun σ _ k ↦ cutoffLaplace_compact_integrable measurableSet_Ico isCompact_Icc Ico_subset_Icc_self hk σ k
  have hH₁ : ∀ σ ∈ Iio b, ∀ k, Integrable (fun x ↦ g x * boundaryMoment σ k x) :=
    fun σ hσ k ↦ cutoffLaplace_left_integrable a b ha N f measurableSet_Ici (Ici_subset_Ici.mpr hl.le) hσ k
  have hF₁ : ∀ σ ∈ Iio b, ∀ k, Integrable (fun x ↦ f x * boundaryMoment σ k x) := by
    intro σ hσ k
    refine (cutoffLaplace_left_integrable a b ha N f measurableSet_Ici Subset.rfl hσ k).congr ?_
    exact hf.symm.mono fun x hx ↦ congrArg (· * boundaryMoment σ k x) hx
  have hF₂ : ∀ σ ∈ Iio b, ∀ k, MemLp (fun x ↦ f x * boundaryMoment σ k x) 2 volume :=
    fun σ hσ k ↦ cutoffLaplace_left_memLp l b N f hσ k hf
  have hF' : F = fun z : ℂ ↦ ∫ x, f x * Complex.exp (z * (x : ℂ)) := by
    funext z
    exact setIntegral_univ
  have hH' : H = fun z : ℂ ↦ ∫ x, g x * Complex.exp (z * (x : ℂ)) := by
    exact funext (cutoffLaplace_integral_indicator measurableSet_Ici)
  have hP' : P = fun z : ℂ ↦ ∫ x, p x * Complex.exp (z * (x : ℂ)) := by
    exact funext (cutoffLaplace_integral_indicator measurableSet_Ico)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF']
    exact fun z hz ↦ (cutoffLaplace_analytic isOpen_Iio hF₁ 0 hz).1.differentiableAt.differentiableWithinAt
  · intro σ hσ k
    rw [hF']
    let v := (hF₂ σ hσ k).toLp (fun x ↦ f x * boundaryMoment σ k x)
    have hv := cutoffLaplace_fourier_ae isOpen_Iio hF₁ hσ k v (hF₂ σ hσ k).coeFn_toLp
    rw [ae_sobolevAngularHaar] at hv
    exact (memLp_angularFourier_volume v).ae_eq hv
  · exact cutoffLaplace_isHardy b N f measurableSet_Ici isOpen_Iio hH₁ fun σ hσ x hx ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hσ.le) hx
  · rw [hP']
    exact fun z ↦ (cutoffLaplace_analytic isOpen_univ hP₁ 0 (mem_univ z.re)).1.differentiableAt
  · exact cutoffLaplace_isHardy b N f measurableSet_Ico isOpen_Ioi (fun σ _ k ↦ hP₁ σ (mem_univ σ) k)
      fun σ hσ x hx ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ.le) hx.2.le
  · exact cutoffLaplace_compact_growth a Ico_subset_Icc_self hk
  · rw [hF']
    exact cutoffLaplace_hasTrace b N f isOpen_Iio hf hF₁ (fun σ hs k _ ↦ hF₂ σ hs k)
      (cutoffLaplace_Ici_left_exp_bound l b)
  · intro z hz
    rw [hF', hH', hP']
    have hi₁ : Integrable (fun x : ℝ ↦ g x * Complex.exp (z * (x : ℂ))) := by
      simpa only [pow_zero, mul_one] using (cutoffLaplace_analytic isOpen_Iio hH₁ 0 hz).2.1
    have hi₂ : Integrable (fun x : ℝ ↦ p x * Complex.exp (z * (x : ℂ))) := by
      simpa only [pow_zero, mul_one] using (cutoffLaplace_analytic isOpen_univ hP₁ 0 (mem_univ z.re)).2.1
    rw [← integral_add hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    simp only [← add_mul]
    congr 1
    by_cases hx₀ : 0 ≤ x
    · have hnot : x ∉ J := fun h ↦ hx₀.not_gt h.2
      simp only [g, p, indicator_of_mem (show x ∈ Ici 0 from hx₀), indicator_of_notMem hnot, add_zero]
    · have hn : x ∉ Ici (0 : ℝ) := hx₀
      simp only [g, indicator_of_notMem hn, zero_add, p]
      rw [hx]
      by_cases h : x ∈ Ici l
      · rw [indicator_of_mem h, indicator_of_mem (show x ∈ J from ⟨h, lt_of_not_ge hx₀⟩)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ J from fun hh ↦ h hh.1)]

/-- Paper: Corollary 10.2.1.4, p. 560. In the left half-plane each indicated derivative
evaluation is bounded on the part supported above the cutoff and is given by the moment integral.

Deviation: The functional is extended to the full source by precomposing with the support
projection. On supported tests it gives the derivative of the Mellin transform. -/
theorem scalarLineSobolev_cutoff_eval (a b : ℝ) (_ha : 1 < a)
    (N k : ℕ) (z : ℂ) (_hz : z.re < b) :
    ∃ Λ : ScalarLineSobolev b N →L[ℂ] ℂ,
      (∀ (f : ScalarLineSobolev b N), Integrable (fun x : ℝ ↦ (Ici (-Real.log a)).indicator (⇑f) x *
          (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) volume ∧
        Λ f = ∫ x : ℝ, (Ici (-Real.log a)).indicator (⇑f) x *
          (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) ∧
      ∀ (f : PositiveRealExponentialDecay univ) (u : ScalarLineSobolev b N),
        tsupport f.val ⊆ Ioi (-Real.log a) → (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z := by
  obtain ⟨Λ, hΛ⟩ := lineSobolev_cutoff_moment_functional a b _ha N k z _hz
  refine ⟨Λ, hΛ, fun f u hsupp hu ↦ ?_⟩
  have hint : ∀ σ ∈ Ioo (z.re - 1) (z.re + 1), ∀ n : ℕ, Integrable
      (fun x : ℝ ↦ f.val x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) volume :=
    fun σ _ n ↦ integrable_logExponentialDecay_moment f σ n
  have hmel : mellin (fun t ↦ f.val (Real.log t)) =
      fun w : ℂ ↦ ∫ x : ℝ, f.val x * Complex.exp (w * (x : ℂ)) :=
    funext fun w ↦ mellin_comp_log_eq f.val w
  rw [hmel, (iteratedDeriv_exp_moment hint k ⟨by linarith, by linarith⟩).2.2]
  refine (hΛ u).2.trans (integral_congr_ae ?_)
  filter_upwards [hu] with x hx
  by_cases hmem : x ∈ Ici (-Real.log a)
  · rw [Set.indicator_of_mem hmem, hx]
  · have h0 : f.val x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hmem (Ioi_subset_Ici_self (hsupp h))
    rw [Set.indicator_of_notMem hmem, h0]

/-- Paper: Corollary 10.2.1.4, p. 560. The cutoff Mellin integral is holomorphic to
the left of the line and has the stated derivatives for every completed source class.
Deviation: As in `scalarLineSobolev_cutoff_eval`, apply the indicator to the source. -/
theorem scalarLineSobolev_cutoff_iteratedDeriv_mellin (a b : ℝ) (_ha : 1 < a)
    (N k : ℕ) (f : ScalarLineSobolev b N) (z : ℂ) (_hz : z.re < b) :
    let u := (Ici (-Real.log a)).indicator (f : ℝ → ℂ)
    let M := fun w : ℂ ↦ ∫ x : ℝ, u x * Complex.exp (w * (x : ℂ))
    AnalyticAt ℂ M z ∧ iteratedDeriv k M z =
      ∫ x : ℝ, u x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) := by
  intro u M
  have h := iteratedDeriv_exp_moment (h := u) (α := z.re - 1) (β := b) (fun σ hσ n ↦ by
    obtain ⟨_, hΛ⟩ := lineSobolev_cutoff_moment_functional a b _ha N n (σ : ℂ)
      (by rw [Complex.ofReal_re]; exact hσ.2)
    exact (hΛ f).1) k ⟨by linarith, _hz⟩
  exact ⟨h.1, h.2.2⟩

/-- The boundary moment kernel with its exponential weight cancelled. -/
private theorem sq_lineSobolev_boundary_kernel (b : ℝ) (N k : ℕ) (z : ℂ) (hz : z.re = b)
    (x : ℝ) : ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 * (lineSobolevDensity b N x)⁻¹ =
      x ^ (2 * k) * ((1 + x ^ 2) ^ N)⁻¹ := by
  have hre : (z * (x : ℂ)).re = b * x := by simp [hz]
  have he : Real.exp (b * x) ^ 2 = Real.exp (2 * b * x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hp : (|x| ^ k) ^ 2 = x ^ (2 * k) := by
    rw [← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]
  change _ * (Real.exp (2 * b * x) * (1 + x ^ 2) ^ N)⁻¹ = _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre,
    mul_pow, hp, he, mul_inv, mul_assoc, ← mul_assoc (Real.exp _),
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- Below the critical order, the squared reciprocal-weight moment is integrable. -/
private theorem scalarLineSobolev_boundary_pairing (a b : ℝ) (N k : ℕ) (hk : k < N)
    (z : ℂ) (hz : z.re = b) :
    ∃ Λ : ScalarLineSobolev b N →L[ℂ] ℂ, ∀ f : ScalarLineSobolev b N,
      let g := (Ici (-Real.log a)).indicator (f : ℝ → ℂ)
      Integrable (fun x : ℝ ↦ g x * (x : ℂ)^k * Complex.exp (z * x)) ∧
      Λ f = ∫ x : ℝ, g x * (x : ℂ)^k * Complex.exp (z * x) := by
  let U := Ici (-Real.log a)
  let K (x : ℝ) := (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hρ := continuous_lineSobolevDensity b N
  obtain ⟨Λ, hΛ⟩ := weightedL2_pairing volume hρ.measurable (lineSobolevDensity_pos b N)
    (hK.measurable.indicator (measurableSet_Ici (a := -Real.log a))).aestronglyMeasurable (w := U.indicator K) (by
      refine integrable_inv_one_add_sq.mono'
        (((hK.measurable.indicator (measurableSet_Ici (a := -Real.log a))).norm.pow_const 2).mul
          hρ.measurable.inv).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (lineSobolevDensity_pos b N x).le))]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, sq_lineSobolev_boundary_kernel b N k z hz x]
        have ht : (0 : ℝ) < 1 + x ^ 2 := by positivity
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos ht N), inv_mul_eq_div, le_div_iff₀ ht]
        rw [pow_mul]
        have hpow : (x ^ 2) ^ k ≤ (1 + x ^ 2) ^ k := by gcongr; linarith
        refine (mul_le_mul_of_nonneg_right hpow ht.le).trans ?_
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith [sq_nonneg x]) (Nat.succ_le_of_lt hk)
      · rw [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul]
        positivity)
  refine ⟨Λ, fun f ↦ ?_⟩
  have hmul : (fun x : ℝ ↦ U.indicator (⇑f) x * (x : ℂ) ^ k * Complex.exp (z * x)) =
      fun x : ℝ ↦ f x * U.indicator K x := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_assoc]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, zero_mul, mul_zero]
  change Integrable (fun x : ℝ ↦ U.indicator (⇑f) x * (x : ℂ) ^ k * Complex.exp (z * x)) volume ∧
    Λ f = ∫ x : ℝ, U.indicator (⇑f) x * (x : ℂ) ^ k * Complex.exp (z * x)
  rw [hmul]
  exact hΛ f

/-- The Mellin derivative of an exponential-decay test is its moment integral. -/
private theorem scalarDecay_mellin_deriv_integral (f : PositiveRealExponentialDecay univ)
    (k : ℕ) (z : ℂ) :
    iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z =
      ∫ x : ℝ, f.val x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) := by
  rw [scalarDecay_mellin_deriv isOpen_univ f k (mem_univ z.re),
    mellin_logProfile (fun x : ℝ ↦ (x : ℂ) ^ k * f.val x) z]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by dsimp only; rw [mul_comm ((x : ℂ) ^ k)]

/-- A bounded evaluation on compactly supported smooth tests forces the local moment
kernel to coincide with its Riesz representative after dividing by the weight. -/
private theorem scalarLineSobolev_boundary_kernel_integrable (b : ℝ) (N k : ℕ) (z : ℂ)
    {U : Set ℝ} (hU : IsOpen U) (Λ : ScalarLineSobolev b N →L[ℂ] ℂ)
    (hΛ : ∀ (f : PositiveRealExponentialDecay univ) (u : ScalarLineSobolev b N),
      HasCompactSupport f.val → tsupport f.val ⊆ U → (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z) :
    IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 *
      (lineSobolevDensity b N x)⁻¹) U := by
  let ρ := lineSobolevDensity b N
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hρ := continuous_lineSobolevDensity b N
  have hρpos := lineSobolevDensity_pos b N
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  have hvol : volume ≪ μ :=
    withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')
  let K (x : ℝ) := (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))
  let w (x : ℝ) := ((ρ x)⁻¹ : ℝ) • K x
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hw : Continuous w := (hρ.inv₀ (fun x ↦ (hρpos x).ne')).smul hK
  let v := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm Λ
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ.measurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hvloc : LocallyIntegrable (fun x : ℝ ↦ star (v x)) μ :=
    ((Lp.memLp v).locallyIntegrable one_le_two).mono (Lp.aestronglyMeasurable v).star
      (ae_of_all _ fun x ↦ (norm_star (v x)).le)
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ star (v x) - w x) U μ :=
    (hvloc.sub hw.locallyIntegrable).locallyIntegrableOn U
  have hvw : ∀ᵐ x ∂μ, x ∈ U → star (v x) = w x := by
    apply Filter.Eventually.mono (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_)
    · exact fun x hx hxU ↦ sub_eq_zero.mp (hx hxU)
    intro g hg hgc hgU
    let φ := Complex.ofRealCLM ∘ g
    have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := Complex.ofRealCLM.contDiff.comp hg
    have hcφ : HasCompactSupport φ := hgc.comp_left rfl
    let test : PositiveRealExponentialDecay univ :=
      ⟨φ, mem_logExponentialDecaySubmodule_of_hasCompactSupport univ hcφ hφ⟩
    have hmem : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
    let u := hmem.toLp φ
    have hu : (u : ℝ → ℂ) =ᵐ[volume] φ := hvol.ae_eq hmem.coeFn_toLp
    have htest := hΛ test u hcφ ((tsupport_comp_subset (g := Complex.ofRealCLM) rfl g).trans hgU) hu
    have he₁ : (fun x ↦ g x • star (v x)) =ᵐ[μ] fun x ↦ inner ℂ (v x) (u x) := by
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply]
      rfl
    have he₂ : (∫ x, g x • w x ∂μ) = ∫ x, φ x * K x := by
      rw [integral_withDensity_eq_integral_toReal_smul hdens hfin]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change (ENNReal.ofReal (ρ x)).toReal • (g x • ((ρ x)⁻¹ • K x)) = (g x : ℂ) * K x
        rw [ENNReal.toReal_ofReal (hρpos x).le, smul_smul, smul_smul, mul_right_comm,
          mul_inv_cancel₀ (hρpos x).ne', one_mul, Complex.real_smul]
    have hi₂ : Integrable (fun x ↦ g x • w x) μ :=
      (hg.continuous.smul hw).integrable_of_hasCompactSupport hgc.smul_right
    have he : (∫ x, g x • star (v x) ∂μ) = ∫ x, g x • w x ∂μ := by
      rw [integral_congr_ae he₁, ← L2.inner_def,
        show inner ℂ v u = Λ u from InnerProductSpace.toDual_symm_apply,
        htest, scalarDecay_mellin_deriv_integral, he₂]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [test, K]; rw [mul_assoc])
    simp only [smul_sub]
    rw [integral_sub ((L2.integrable_inner v u).congr he₁.symm) hi₂, he, sub_self]
  have hi := (weightedL2_norm_eq volume hρ.measurable hρpos v).1
  refine hi.integrableOn.congr ((ae_restrict_iff' hU.measurableSet).2 ?_)
  filter_upwards [hvol.ae_le hvw] with x hx hxU
  have hvn : ‖v x‖ = ‖w x‖ := by simpa only [norm_star] using congrArg norm (hx hxU)
  change ‖v x‖ ^ 2 * ρ x = ‖K x‖ ^ 2 * (ρ x)⁻¹
  rw [hvn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hρpos x).le), mul_pow]
  change (ρ x)⁻¹ ^ 2 * ‖K x‖ ^ 2 * ρ x = ‖K x‖ ^ 2 * (ρ x)⁻¹
  have hn : ρ x ≠ 0 := (hρpos x).ne'
  field_simp [hn]

/-- At or above the critical order, the boundary moment dominates a positive constant
on the right-hand tail. -/
private theorem scalarLineSobolev_boundary_critical {N k : ℕ}
    (h : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * ((1 + x ^ 2) ^ N)⁻¹) (Ioi 1)) :
    k < N := by
  by_contra! hk
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 1) := by
    refine (Integrable.const_mul h ((2 : ℝ)^N)).mono' aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_))
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hp : 1 ≤ x ^ 2 := by nlinarith
    rw [norm_one, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, pow_mul]
    calc
      (1 + x ^ 2) ^ N ≤ (2 * x ^ 2) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ (2 : ℝ) ^ N * (x ^ 2) ^ k := by rw [mul_pow]; gcongr
  have hf := (integrableOn_const_iff (C := (1 : ℝ))).1 hconst
  simp only [eNorm_one, one_ne_zero, Real.volume_Ioi, lt_self_iff_false, or_self] at hf

/-- Paper: Corollary 10.2.1.4, p. 560. On the boundary the kth derivative on
smooth compactly supported tests in the open support region extends exactly when k<N. -/
theorem scalarLineSobolev_cutoff_eval_boundary_iff (a b : ℝ) (ha : 1 < a) (N k : ℕ)
    (z : ℂ) (hz : z.re = b) :
    (∃ Λ : ScalarLineSobolev b N →L[ℂ] ℂ, ∀ (f : PositiveRealExponentialDecay univ)
        (u : ScalarLineSobolev b N), HasCompactSupport f.val →
        tsupport f.val ⊆ Ioi (-Real.log a) → (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z) ↔ k < N := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    have hi := scalarLineSobolev_boundary_kernel_integrable b N k z isOpen_Ioi Λ hΛ
    have hsub : Ioi (1 : ℝ) ⊆ Ioi (-Real.log a) := by
      apply Ioi_subset_Ioi
      linarith [Real.log_pos ha]
    refine scalarLineSobolev_boundary_critical ((hi.mono_set hsub).congr ?_)
    exact ae_of_all _ (sq_lineSobolev_boundary_kernel b N k z hz)
  · intro hk
    obtain ⟨Λ, hΛ⟩ := scalarLineSobolev_boundary_pairing a b N k hk z hz
    refine ⟨Λ, fun f u _ hs hu ↦ (hΛ u).2.trans ?_⟩
    rw [scalarDecay_mellin_deriv_integral]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hm : x ∈ Ici (-Real.log a)
    · rw [indicator_of_mem hm, hx]
    · have hzero : f.val x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht ↦ hm (Ioi_subset_Ici_self (hs ht)))
      rw [indicator_of_notMem hm, hzero]

/-- Paper: Corollary 10.2.1.4, p. 560. Each admitted boundary jet is integration
against the log-moment kernel after the support projection. -/
theorem scalarLineSobolev_cutoff_eval_boundary (a b : ℝ) (ha : 1 < a) (N k : ℕ) (hk : k < N)
    (z : ℂ) (hz : z.re = b) :
    ∃ Λ : ScalarLineSobolev b N →L[ℂ] ℂ, ∀ f : ScalarLineSobolev b N,
      let g := (Ici (-Real.log a)).indicator (f : ℝ → ℂ)
      Integrable (fun x : ℝ ↦ g x * (x : ℂ)^k * Complex.exp (z * x)) ∧
      Λ f = ∫ x : ℝ, g x * (x : ℂ)^k * Complex.exp (z * x) := by
  exact scalarLineSobolev_boundary_pairing a b N k hk z hz

/-- Below the abscissa `b`, the squared moment kernel divided by a number that dominates
`exp (2 * b * x)` decays exponentially on a half-line that is bounded below. -/
private theorem sq_moment_div_le {b σ L : ℝ} (hσ : σ < b) (hL : 0 ≤ L) (k : ℕ) {x r : ℝ}
    (hx : -L ≤ x) (hr : Real.exp (2 * b * x) ≤ r) :
    (|x| ^ k * Real.exp (σ * x)) ^ 2 * r⁻¹ ≤
      ((2 * k).factorial : ℝ) / (b - σ) ^ (2 * k) * Real.exp (2 * (b - σ) * L) *
        Real.exp (-((b - σ) * x)) := by
  have hη : 0 < b - σ := sub_pos.2 hσ
  have hrpos : 0 < r := (Real.exp_pos _).trans_le hr
  have hinv : r⁻¹ ≤ Real.exp (-(2 * b * x)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hr
  have hfact : ((b - σ) * |x|) ^ (2 * k) ≤
      Real.exp ((b - σ) * |x|) * ((2 * k).factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos _))).1
      (Real.pow_div_factorial_le_exp _ (mul_nonneg hη.le (abs_nonneg x)) (2 * k))
  have hηk : 0 < (b - σ) ^ (2 * k) := pow_pos hη _
  have habs : |x| ^ (2 * k) ≤
      ((2 * k).factorial : ℝ) / (b - σ) ^ (2 * k) * Real.exp ((b - σ) * |x|) := by
    rw [mul_pow] at hfact
    rw [div_mul_eq_mul_div, le_div_iff₀ hηk]
    linarith
  have habsle : |x| ≤ x + 2 * L := abs_le.2 ⟨by linarith, by linarith⟩
  have hexp : Real.exp ((b - σ) * |x|) ≤ Real.exp ((b - σ) * (x + 2 * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habsle hη.le)
  have he : Real.exp (σ * x) ^ 2 = Real.exp (2 * σ * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcomb : Real.exp ((b - σ) * (x + 2 * L)) *
      (Real.exp (2 * σ * x) * Real.exp (-(2 * b * x))) =
      Real.exp (2 * (b - σ) * L) * Real.exp (-((b - σ) * x)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (|x| ^ k * Real.exp (σ * x)) ^ 2 * r⁻¹
      = |x| ^ (2 * k) * (Real.exp (2 * σ * x) * r⁻¹) := by
        rw [mul_pow, he, ← pow_mul, mul_comm k 2, mul_assoc]
    _ ≤ ((2 * k).factorial : ℝ) / (b - σ) ^ (2 * k) * Real.exp ((b - σ) * (x + 2 * L)) *
          (Real.exp (2 * σ * x) * Real.exp (-(2 * b * x))) :=
        mul_le_mul (habs.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
          (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 hrpos.le)) (by positivity)
    _ = ((2 * k).factorial : ℝ) / (b - σ) ^ (2 * k) * Real.exp (2 * (b - σ) * L) *
          Real.exp (-((b - σ) * x)) := by
        rw [mul_assoc, hcomb]
        exact (mul_assoc _ _ _).symm

/-- The norm twist of a quasi-character is the quasi-character times the exponential of the
logarithmic module. -/
private theorem quasiCharacterNormTwist_eq_exp {G : Type*} [CommGroup G] [TopologicalSpace G]
    (m : G →ₜ* ℝ≥0ˣ) (χ : QuasiCharacter G) (w : ℂ) (g : G) :
    quasiCharacterNormTwist m.toMonoidHom m.continuous χ w g =
      χ g * Complex.exp (w * (logModule m g : ℂ)) := by
  have hpos : 0 < ((m g).val : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero (m g).ne_zero)
  change χ g * ((((m g : ℝ≥0) : ℝ) : ℂ)) ^ w =
    χ g * Complex.exp (w * (Real.log ((m g).val : ℝ) : ℂ))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm w]

/-- Differentiation under the integral sign for the norm twists of a quasi-character: if
every logarithmic moment against the real twists in an open interval is integrable, then the
twisted integral is holomorphic on the strip, and its `k`th derivative is the `k`th moment. -/
private theorem iteratedDeriv_normTwist_moment {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (μ : Measure G)
    (χ : QuasiCharacter G) {u : G → ℂ} {α β : ℝ}
    (hint : ∀ σ ∈ Ioo α β, ∀ n : ℕ, Integrable (fun g ↦ u g * (logModule m g : ℂ) ^ n *
      quasiCharacterNormTwist m.toMonoidHom m.continuous χ (σ : ℂ) g) μ)
    (k : ℕ) {z : ℂ} (hz : z.re ∈ Ioo α β) :
    AnalyticAt ℂ (fun w : ℂ ↦
        ∫ g, u g * quasiCharacterNormTwist m.toMonoidHom m.continuous χ w g ∂μ) z ∧
      Integrable (fun g ↦ u g * (logModule m g : ℂ) ^ k *
        quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g) μ ∧
      iteratedDeriv k (fun w : ℂ ↦
          ∫ g, u g * quasiCharacterNormTwist m.toMonoidHom m.continuous χ w g ∂μ) z =
        ∫ g, u g * (logModule m g : ℂ) ^ k *
          quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g ∂μ := by
  have hlog : Measurable (fun g ↦ Real.log ((m g).val : ℝ)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log
  have hmom (n : ℕ) (w : ℂ) : (fun g ↦ u g * (logModule m g : ℂ) ^ n *
      quasiCharacterNormTwist m.toMonoidHom m.continuous χ w g) =
      fun g ↦ u g * χ g * (logModule m g : ℂ) ^ n * Complex.exp (w * (logModule m g : ℂ)) := by
    funext g
    rw [quasiCharacterNormTwist_eq_exp]
    ring
  have hM : (fun w : ℂ ↦
      ∫ g, u g * quasiCharacterNormTwist m.toMonoidHom m.continuous χ w g ∂μ) =
      fun w ↦ ∫ g, u g * χ g * Complex.exp (w * (logModule m g : ℂ)) ∂μ := by
    funext w
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    show u g * quasiCharacterNormTwist m.toMonoidHom m.continuous χ w g = _
    rw [quasiCharacterNormTwist_eq_exp, ← mul_assoc]
  have key := iteratedDeriv_exp_moment_of_measurable (μ := μ) (h := fun g ↦ u g * χ g) hlog
    (fun σ hσ n ↦ (hmom n (σ : ℂ)) ▸ hint σ hσ n) k hz
  rw [hM, hmom k z]
  exact key

section ModulatedLine

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (m : G →ₜ* ℝ≥0ˣ)

/-- For a Haar measure, a decaying exponential of the logarithmic module is integrable on
the part of the group where the logarithmic module is bounded below: translation by an
element of nontrivial module moves one compact band onto the next. -/
private theorem integrableOn_exp_neg_logModule (hm : IsModulation m) (μ : Measure G)
    [μ.IsHaarMeasure] {η : ℝ} (hη : 0 < η) (c : ℝ) :
    IntegrableOn (fun g ↦ Real.exp (-(η * logModule m g))) (logModule m ⁻¹' Ici c) μ := by
  let f (g : G) := Real.log ((m g).val : ℝ)
  have hpos (g : G) : 0 < ((m g).val : ℝ) :=
    NNReal.coe_pos.mpr (pos_of_ne_zero (m g).ne_zero)
  have hmul (g h : G) : f (g * h) = f g + f h := by
    simp only [f, map_mul, Units.val_mul, NNReal.coe_mul]
    exact Real.log_mul (hpos g).ne' (hpos h).ne'
  have hone : f 1 = 0 := by simp [f]
  have hproper : IsProperMap f := by
    let e : ℝ≥0ˣ ≃ₜ ℝ :=
      (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.symm.toHomeomorph
    have he : (e ∘ m) = f := funext fun g ↦ (Real.log_of_pos (hpos g)).symm
    exact he ▸ e.isProperMap.comp hm.1
  have hfm : Measurable f := hproper.continuous.measurable
  obtain ⟨u, hu⟩ : ∃ u : G, 0 < f u := by
    obtain ⟨g, hg⟩ := hm.2
    have hn : f g ≠ 0 := by
      intro hz
      apply hg
      apply Units.ext
      apply NNReal.eq
      change ((m g).val : ℝ) = 1
      calc ((m g).val : ℝ) = Real.exp (f g) := (Real.exp_log (hpos g)).symm
        _ = 1 := by rw [hz, Real.exp_zero]
    rcases hn.lt_or_gt with h | h
    · refine ⟨g⁻¹, ?_⟩
      have hsum := hmul g⁻¹ g
      rw [inv_mul_cancel, hone] at hsum
      linarith
    · exact ⟨g, h⟩
  have hpow (j : ℕ) (g : G) : f (u ^ j * g) = j * f u + f g := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, hmul, ih]
      push_cast
      ring
  let B (j : ℕ) : Set G := f ⁻¹' Icc (c + j * f u) (c + (j + 1) * f u)
  have hB0 : μ (f ⁻¹' Icc c (c + f u)) < ⊤ :=
    (hproper.isCompact_preimage isCompact_Icc).measure_lt_top
  have hBj (j : ℕ) : μ (B j) = μ (f ⁻¹' Icc c (c + f u)) := by
    rw [← measure_preimage_mul μ (u ^ j) (B j)]
    congr 1
    ext g
    simp only [B, mem_preimage, mem_Icc, hpow]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcover : f ⁻¹' Ici c ⊆ ⋃ j, B j := by
    intro g hg
    have hg' : c ≤ f g := hg
    have h0 : 0 ≤ (f g - c) / f u := div_nonneg (sub_nonneg.2 hg') hu.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((f g - c) / f u)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    have hmem : f g ∈ Icc (c + (⌊(f g - c) / f u⌋₊ : ℝ) * f u)
        (c + ((⌊(f g - c) / f u⌋₊ : ℝ) + 1) * f u) := ⟨by linarith, by linarith⟩
    exact mem_iUnion.2 ⟨_, hmem⟩
  have hr : Real.exp (-(η * f u)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hη hu))
  have hsum : Summable fun j : ℕ ↦ Real.exp (-(η * (c + j * f u))) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-(η * c)))).congr fun j ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hfin : ∫⁻ g in f ⁻¹' Ici c, ENNReal.ofReal (Real.exp (-(η * f g))) ∂μ < ⊤ :=
    calc ∫⁻ g in f ⁻¹' Ici c, ENNReal.ofReal (Real.exp (-(η * f g))) ∂μ
        ≤ ∫⁻ g in ⋃ j, B j, ENNReal.ofReal (Real.exp (-(η * f g))) ∂μ :=
          lintegral_mono_set hcover
      _ ≤ ∑' j, ∫⁻ g in B j, ENNReal.ofReal (Real.exp (-(η * f g))) ∂μ :=
          lintegral_iUnion_le B _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(η * (c + j * f u)))) *
            μ (f ⁻¹' Icc c (c + f u)) := by
          refine tsum_le_tsum fun j ↦ ?_
          rw [← hBj j, ← setLIntegral_const]
          refine setLIntegral_mono' (hfm measurableSet_Icc) fun g hg ↦ ?_
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
            (neg_le_neg (mul_le_mul_of_nonneg_left hg.1 hη.le)))
      _ < ⊤ := by
          rw [ENNReal.tsum_mul_right]
          exact ENNReal.mul_lt_top hsum.tsum_ofReal_ne_top.lt_top hB0
  have hint : Integrable (fun g ↦ Real.exp (-(η * f g))) (μ.restrict (f ⁻¹' Ici c)) :=
    ⟨(Real.measurable_exp.comp (hfm.const_mul η).neg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g ↦ (Real.exp_pos _).le)).2 hfin⟩
  exact hint

/-- Above a cutoff of the logarithmic module, the moment kernel of a unitary quasi-character
twisted to an abscissa below `b` gives a continuous functional on the weighted L² space of a
Haar measure, for every density that dominates `exp (2 * b * x)`. -/
private theorem modulated_cutoff_moment_functional (hm : IsModulation m) (μ : Measure G)
    [μ.IsHaarMeasure] {ρ : ℝ → ℝ} (hρ : Measurable ρ) {b : ℝ}
    (hρge : ∀ x, Real.exp (2 * b * x) ≤ ρ x) {A : ℝ} (hA : 1 < A) (z : ℂ) (hz : z.re < b)
    (k : ℕ) (χ : QuasiCharacter G) (hχ : ∀ g, ‖χ g‖ = 1) :
    ∃ Λ : Lp ℂ 2 (μ.withDensity fun g ↦ ENNReal.ofReal (ρ (logModule m g))) →L[ℂ] ℂ,
      ∀ f : Lp ℂ 2 (μ.withDensity fun g ↦ ENNReal.ofReal (ρ (logModule m g))),
        Integrable (fun g ↦ (logModule m ⁻¹' Ici (-Real.log A)).indicator (⇑f) g *
          (logModule m g : ℂ) ^ k *
          quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g) μ ∧
        Λ f = ∫ g, (logModule m ⁻¹' Ici (-Real.log A)).indicator (⇑f) g *
          (logModule m g : ℂ) ^ k *
          quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g ∂μ := by
  have hρpos (x : ℝ) : 0 < ρ x := (Real.exp_pos _).trans_le (hρge x)
  have hlog : Measurable (fun g ↦ Real.log ((m g).val : ℝ)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log
  have hρm : Measurable fun g ↦ ρ (logModule m g) := hρ.comp hlog
  have hU : MeasurableSet (logModule m ⁻¹' Ici (-Real.log A)) := hlog measurableSet_Ici
  have hker : Measurable fun g ↦ (logModule m g : ℂ) ^ k *
      quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g :=
    ((Complex.measurable_ofReal.comp hlog).pow_const k).mul (map_continuous _).measurable
  have hη : 0 < b - z.re := sub_pos.2 hz
  have hint : Integrable (fun g ↦ ‖(logModule m ⁻¹' Ici (-Real.log A)).indicator
      (fun g ↦ (logModule m g : ℂ) ^ k *
        quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g) g‖ ^ 2 *
      (ρ (logModule m g))⁻¹) μ := by
    refine ((integrable_indicator_iff hU).2 (Integrable.const_mul
      (integrableOn_exp_neg_logModule m hm μ hη (-Real.log A))
      (((2 * k).factorial : ℝ) / (b - z.re) ^ (2 * k) *
        Real.exp (2 * (b - z.re) * Real.log A)))).mono'
      (((hker.indicator hU).norm.pow_const 2).mul hρm.inv).aestronglyMeasurable
      (Eventually.of_forall fun g ↦ ?_)
    beta_reduce
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hρpos _).le))]
    by_cases hg : g ∈ logModule m ⁻¹' Ici (-Real.log A)
    · have hc : ‖quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g‖ =
          Real.exp (z.re * logModule m g) := by
        rw [quasiCharacterNormTwist_eq_exp, norm_mul, hχ g, one_mul, Complex.norm_exp]
        simp
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, hc]
      exact sq_moment_div_le hz (Real.log_pos hA).le k
        (show -Real.log A ≤ logModule m g from hg) (hρge _)
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, norm_zero]
      simp
  obtain ⟨Λ, hΛ⟩ := weightedL2_pairing μ hρm (fun g ↦ hρpos _)
    (hker.indicator hU).aestronglyMeasurable hint
  refine ⟨Λ, fun f ↦ ?_⟩
  have hfun : (fun g ↦ (logModule m ⁻¹' Ici (-Real.log A)).indicator (⇑f) g *
      (logModule m g : ℂ) ^ k * quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g) =
      fun g ↦ f g * (logModule m ⁻¹' Ici (-Real.log A)).indicator (fun g ↦
        (logModule m g : ℂ) ^ k *
          quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g) g := by
    funext g
    by_cases hg : g ∈ logModule m ⁻¹' Ici (-Real.log A)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, mul_assoc]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul, zero_mul, mul_zero]
  rw [hfun]
  exact hΛ f

section

private def sobolevLogEquiv : ℝ ≃ₜ ℝ≥0ˣ :=
  Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm

private theorem sobolevLogEquiv_log (x : ℝ) : Real.log (((sobolevLogEquiv x).val : ℝ≥0) : ℝ) = x := by
  change Real.log (Real.exp x) = x
  exact Real.log_exp x

private theorem sobolevLogEquiv_preserving : MeasurePreserving sobolevLogEquiv volume positiveRealHaar := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  refine ⟨sobolevLogEquiv.continuous.measurable, ?_⟩
  unfold positiveRealHaar
  congr 1
  funext x
  apply Units.ext
  exact Subtype.ext (Real.coe_toNNReal _ (Real.exp_pos x).le).symm

private theorem sobolevLog_ae {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ t ∂positiveRealHaar, p (Real.log (t.val : ℝ)) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let e := sobolevLogEquiv.toMeasurableEquiv
  have he : MeasurePreserving e volume positiveRealHaar := sobolevLogEquiv_preserving
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hp] with t ht
  obtain ⟨x, rfl⟩ := e.surjective t
  change p (Real.log ((sobolevLogEquiv x).val : ℝ))
  rw [sobolevLogEquiv_log]
  simpa only [e.symm_apply_apply] using ht

private def sobolevSplitEquiv (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) :
    m.toMonoidHom.ker × ℝ≥0ˣ ≃ₜ G where
  toFun p := (p.1 : G) * τ p.2
  invFun x := (⟨x / τ (m x), by change m (x / τ (m x)) = 1; simp [map_div, hτ _]⟩, m x)
  left_inv p := by
    have hk : m (p.1 : G) = 1 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      change (p.1 : G) * τ p.2 / τ (m ((p.1 : G) * τ p.2)) = p.1
      rw [map_mul, hk, one_mul, hτ, mul_div_cancel_right]
    · change m ((p.1 : G) * τ p.2) = p.2
      rw [map_mul, hk, one_mul, hτ]
  right_inv x := by change x / τ (m x) * τ (m x) = x; simp [div_eq_mul_inv, mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by simp only [div_eq_mul_inv]; fun_prop

private theorem sobolev_log_proper (hm : IsModulation m) : IsProperMap (logModule m) := by
  let e : ℝ≥0ˣ ≃ₜ ℝ := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.symm.toHomeomorph
  have he : (e ∘ m) = logModule m := funext fun g ↦
    (Real.log_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (m g)))).symm
  exact he ▸ e.isProperMap.comp hm.1

/-- Cut off a Schwartz–Bruhat test in the log coordinate. Every real twist of the resulting
function is again Schwartz–Bruhat. -/
private theorem modulatedDecay_local (hm : IsModulation m) (J A : Set ℝ) (hA : IsOpen A)
    (x : G) (hx : logModule m x ∈ A) :
    ∃ f : ModulatedExponentialDecay m J, Continuous f.val ∧ HasCompactSupport f.val ∧
      tsupport f.val ⊆ (logModule m) ⁻¹' A ∧ f.val x ≠ 0 := by
  classical
  obtain ⟨δ, hδ, hv, _⟩ := schwartzBruhat_dirac_support x
  obtain ⟨F, hF⟩ : ∃ F : SchwartzBruhat G, F x ≠ 0 := by
    by_contra! h
    have hmem : x ∈ schwartzBruhatVanishingLocus δ :=
      Set.mem_sUnion.mpr ⟨univ, ⟨isOpen_univ, fun f _ ↦ (hδ f).trans (h f)⟩, trivial⟩
    simp only [hv, mem_compl_iff, mem_singleton_iff, not_true_eq_false] at hmem
  obtain ⟨φ, hφA, hcφ, hφ, _, hφx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hA.mem_nhds hx)
  let ψ := Complex.ofRealCLM ∘ φ
  have hcψ : HasCompactSupport ψ := hcφ.comp_left rfl
  have hsψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := Complex.ofRealCLM.contDiff.comp hφ
  let l := logModule m
  let f (g : G) := ψ (l g) * F g
  have hf : f ∈ modulatedExponentialDecaySubmodule m J := by
    apply (Submodule.mem_iInf _).2
    intro b
    let v (y : ℝ) : ℂ := Real.exp (y * (b : ℝ))
    have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) v := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))
    have hd' := hd.mul hsψ
    have hc : HasCompactSupport (v * ψ) := hcψ.mul_left
    have hb (k : ℕ) := (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous (hd'.continuous_iteratedFDeriv (by simp))
    have hh := logModulation_mul_mem_schwartzBruhat m hd' hb F.property
    change modulationWeight m b f ∈ schwartzBruhatSubmodule G
    convert hh using 1
    funext g
    change (((((m g).val : ℝ) ^ (b : ℝ)) : ℝ) : ℂ) * (ψ (l g) * F g) =
      ((Real.exp (l g * (b : ℝ)) : ℂ) * ψ (l g)) * F g
    rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (m g))), mul_assoc]
  have hp := sobolev_log_proper m hm
  have hsup : tsupport f ⊆ l ⁻¹' tsupport ψ :=
    tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage ψ hp.continuous)
  refine ⟨⟨f, hf⟩, (hsψ.continuous.comp hp.continuous).mul (continuous_schwartzBruhat F),
    (hp.isCompact_preimage hcψ).of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans (preimage_mono ((tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ).trans hφA)), ?_⟩
  change (φ (logModule m x) : ℂ) * F x ≠ 0
  simpa only [hφx, Complex.ofReal_one, one_mul] using hF

/-- Local tests and their character multiples determine the supported part of weighted L². -/
private theorem modulatedDecay_supported_closure (J : Set ℝ) {μ ν : Measure G} [ν.Regular]
    (hμ : μ ≪ ν) (hν : ν ≪ μ) (U V : Set G) (hUV : U ⊆ V) (hV : MeasurableSet V)
    (hboundary : ∀ᵐ x ∂ν, x ∈ V → x ∈ U)
    (hlocal : ∀ x ∈ U, ∃ f : ModulatedExponentialDecay m J,
      Continuous f.val ∧ MemLp f.val 2 ν ∧ tsupport f.val ⊆ U ∧ f.val x ≠ 0) :
    closure {u : Lp ℂ 2 ν | ∃ f : ModulatedExponentialDecay m J,
      tsupport f.val ⊆ U ∧ (u : G → ℂ) =ᵐ[μ] f.val} =
        {u : Lp ℂ 2 ν | (u : G → ℂ) =ᵐ[μ] V.indicator (u : G → ℂ)} := by
  classical
  let S : Submodule ℂ (Lp ℂ 2 ν) :=
    { carrier := {u | ∃ f : ModulatedExponentialDecay m J,
          tsupport f.val ⊆ U ∧ (u : G → ℂ) =ᵐ[μ] f.val}
      zero_mem' := ⟨0, by change tsupport (0 : G → ℂ) ⊆ _; simp, hμ.ae_eq (Lp.coeFn_zero ℂ 2 ν)⟩
      add_mem' := by
        rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
        exact ⟨f + g, (tsupport_add f.val g.val).trans (union_subset hf hg),
          (hμ.ae_eq (Lp.coeFn_add u v)).trans (hu.add hv)⟩
      smul_mem' := by
        rintro d u ⟨f, hf, hu⟩
        exact ⟨d • f, (tsupport_comp_subset (g := fun z : ℂ ↦ d • z) (smul_zero d) f.val).trans hf,
          (hμ.ae_eq (Lp.coeFn_smul d u)).trans (hu.const_smul d)⟩ }
  obtain ⟨P, _, hP⟩ := hardySobolevCutoff_spec (μ := ν) hV
  have hfix (u : Lp ℂ 2 ν) : P u = u ↔ (u : G → ℂ) =ᵐ[μ] V.indicator u := by
    constructor
    · intro h; simpa only [h] using hμ.ae_eq (hP u).2.2
    · intro h; exact Lp.ext ((hP u).2.2.trans (hν.ae_eq h).symm)
  change closure (S : Set (Lp ℂ 2 ν)) = _
  apply le_antisymm
  · apply closure_minimal
    · rintro u ⟨f, hf, hu⟩
      filter_upwards [hu] with x hx
      by_cases h : x ∈ V
      · simp [h]
      · rw [Set.indicator_of_notMem h, hx]
        exact image_eq_zero_of_notMem_tsupport (fun ht ↦ h (hUV (hf ht)))
    · simpa only [id_eq, ← hfix] using isClosed_eq P.continuous continuous_id
  · intro u hu
    change u ∈ S.topologicalClosure
    rw [← S.orthogonal_orthogonal_eq_closure]
    intro z hz
    choose f hc hm₂ hs hn using fun x : U ↦ hlocal x x.property
    have hzero (i : U) : ∀ᵐ x ∂ν, (f i).val x ≠ 0 → z x = 0 := by
      let t := (hm₂ i).toLp _
      have hi : Integrable (fun x ↦ z x * star ((f i).val x)) ν :=
        (L2.integrable_inner (𝕜 := ℂ) t z).congr ((hm₂ i).coeFn_toLp.mono fun x hx ↦ by
          simp only [RCLike.inner_apply, t, hx, Complex.star_def])
      apply (ae_eq_zero_of_lcaFourier_eq_zero ν hi ?_).mono
      · intro x hx hf
        exact (mul_eq_zero.mp (show z x * star ((f i).val x) = 0 from hx)).resolve_right (by simpa using hf)
      · intro χ
        let χf (x : G) := (χ x : ℂ) * (f i).val x
        have hχ : Continuous (fun x ↦ (χ x : ℂ)) := continuous_subtype_val.comp χ.continuous
        have hχ₂ : MemLp χf 2 ν := (hm₂ i).mono (hχ.mul (hc i)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by simp [χf])
        have hχf : χf ∈ modulatedExponentialDecaySubmodule m J := by
          apply (Submodule.mem_iInf _).2
          intro b
          obtain ⟨M, hM⟩ := schwartzBruhat_mul_unitaryCharacter χ
          let F := modulatedExponentialDecayTwist m J b (f i)
          have h : (M F).val = modulationWeight m b χf := by
            funext x
            rw [show (M F).val x = _ from hM F x]
            change (χ x : ℂ) * ((((m x).val : ℝ) ^ (b : ℝ) : ℝ) * (f i).val x) =
              ((((m x).val : ℝ) ^ (b : ℝ) : ℝ) : ℂ) * ((χ x : ℂ) * (f i).val x)
            ring
          change modulationWeight m b χf ∈ schwartzBruhatSubmodule G
          rw [← h]
          exact (M F).property
        have ht : hχ₂.toLp χf ∈ S := ⟨⟨χf, hχf⟩, tsupport_mul_subset_right.trans (hs i),
          hμ.ae_eq hχ₂.coeFn_toLp⟩
        refine (integral_congr_ae ?_).trans (show inner ℂ (hχ₂.toLp χf) z = 0 from hz _ ht)
        filter_upwards [hχ₂.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, hx, χf, Complex.star_def, map_mul]
        ring
    obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i : U ↦ Function.support (f i).val)
      (fun i ↦ isOpen_ne_fun (hc i) continuous_const)
    have hall := (ae_ball_iff hT).2 (fun i _ ↦ hzero i)
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hall, hboundary, hν.ae_eq (show (u : G → ℂ) =ᵐ[μ] V.indicator u from hu)] with x hx hb hp
    by_cases hv : x ∈ V
    · let i : U := ⟨x, hb hv⟩
      have hmem : x ∈ ⋃ i ∈ T, Function.support (f i).val := hcover.symm ▸ mem_iUnion.mpr ⟨i, hn i⟩
      obtain ⟨i, hi, hfx⟩ := mem_iUnion₂.mp hmem
      rw [hx i hi hfx, inner_zero_left]; rfl
    · rw [Set.indicator_of_notMem hv] at hp
      rw [hp, inner_zero_right]; rfl

private theorem sobolev_log_preserving (hm : IsModulation m) (hsurj : Surjective m) :
    MeasurePreserving (logModule m) (canonicalModulatedHaar m hm) volume := by
  obtain ⟨τ, hτ⟩ := exists_section_of_surjective hm.1 hsurj
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let μ₁ : Measure m.toMonoidHom.ker := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ₁ := ⟨Measure.haarMeasure_self⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let e := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  have he : MeasurePreserving e (μ₁.prod positiveRealHaar) (canonicalModulatedHaar m hm) :=
    ⟨e.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ Measure.haarMeasure_self).symm⟩
  let d := sobolevLogEquiv.toMeasurableEquiv
  have hd : MeasurePreserving d volume positiveRealHaar := sobolevLogEquiv_preserving
  have h := ((hd.symm d).comp (measurePreserving_snd (μ := μ₁) (ν := positiveRealHaar))).comp (he.symm e)
  convert h using 1
  funext x
  change Real.log ((m x).val : ℝ) = d.symm (m x)
  obtain ⟨t, ht⟩ := d.surjective (m x)
  rw [← ht, d.symm_apply_apply]
  exact sobolevLogEquiv_log t

private theorem modulatedDecay_cutoff (hm : IsModulation m) (hsurj : Surjective m) (c : ℝ)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hpos : ∀ t, 0 < ρ t) :
    let l := logModule m
    let μ := canonicalModulatedHaar m hm
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (ρ (l x))
    closure {u : Lp ℂ 2 ν | ∃ f : ModulatedExponentialDecay m univ,
      tsupport f.val ⊆ l ⁻¹' Ioi c ∧ (u : G → ℂ) =ᵐ[μ] f.val} =
        {u : Lp ℂ 2 ν | (u : G → ℂ) =ᵐ[μ] (l ⁻¹' Ici c).indicator (u : G → ℂ)} := by
  intro l μ ν
  let : μ.IsHaarMeasure := (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hlog := (sobolev_log_proper m hm).continuous
  let : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal (hρ.comp hlog)
  have hw : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hv : μ ≪ ν := withDensity_absolutelyContinuous' (hρ.comp hlog).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos _)).ne')
  apply modulatedDecay_supported_closure m univ hv hw _ _ (preimage_mono Ioi_subset_Ici_self)
    (hlog.measurable measurableSet_Ici)
  · filter_upwards [hw.ae_le ((sobolev_log_preserving m hm hsurj).quasiMeasurePreserving.ae (volume.ae_ne c))] with x hx
    exact fun h ↦ (mem_Ici.mp h).lt_of_ne hx.symm
  · intro x hx
    obtain ⟨f, hf, hc, hs, hn⟩ := modulatedDecay_local m hm univ _ isOpen_Ioi x hx
    exact ⟨f, hf, hf.memLp_of_hasCompactSupport hc, hs, hn⟩

end

section

private theorem sobolev_stage_bound {A : Type*} [CommGroup A] [TopologicalSpace A]
    (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient)
    (f : SchwartzBruhatStage e) (x : A) :
    ‖schwartzBruhatStageRealization a e f x‖ ≤ elementarySchwartzSeminorm (0, 0, 0, 0) f := by
  classical
  rw [schwartzBruhatStageRealization_apply]
  split_ifs with hx
  · let y := Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨x, hx⟩))
    change (‖f.val y‖₊ : ENNReal).toReal ≤ (elementarySchwartzBound f.val (0, 0, 0, 0)).toReal
    apply ENNReal.toReal_mono (f.property.2 _).ne
    rw [elementarySchwartzBound_zero]
    exact le_iSup (fun z ↦ (‖f.val z‖₊ : ENNReal)) _
  · exact norm_zero.le.trans (apply_nonneg _ _)

private theorem sobolev_bruhat_uniform {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] :
    ∃ q : Seminorm ℂ (SchwartzBruhat A), Continuous q ∧
      (∀ f x, ‖f x‖ ≤ q f) ∧ (∀ f C, 0 ≤ C → (∀ x, ‖f x‖ ≤ C) → q f ≤ C) := by
  have hbound (f : SchwartzBruhat A) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    obtain ⟨a, e, v, hv⟩ := (mem_schwartzBruhatSubmodule_iff _).mp f.property
    exact ⟨_, fun x ↦ congrFun hv x ▸ sobolev_stage_bound a e v x⟩
  let L : SchwartzBruhat A →ₗ[ℂ] BoundedContinuousFunction A ℂ :=
    { toFun f := BoundedContinuousFunction.ofNormedAddCommGroup f.val (continuous_schwartzBruhat f)
        (hbound f).choose (hbound f).choose_spec
      map_add' f g := by ext; rfl
      map_smul' c f := by ext; rfl }
  let q := (normSeminorm ℂ (BoundedContinuousFunction A ℂ)).comp L
  have hq (f : SchwartzBruhat A) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : q f ≤ C :=
    (BoundedContinuousFunction.norm_le (f := L f) hC).mpr h
  refine ⟨q, ?_, fun f x ↦ (L f).norm_coe_le_norm x, hq⟩
  apply (withGeneratingSeminorms_spec _ _).continuous_seminorm
    (⟨q, ?_⟩ : {p : Seminorm ℂ (schwartzBruhatSubmodule A) //
      ∀ a e, Continuous (p ∘ schwartzBruhatStageInclusion a e)})
  intro a e
  change Continuous (q.comp (schwartzBruhatStageInclusion a e) : Seminorm ℂ (SchwartzBruhatStage e))
  let Q : Seminorm ℂ (SchwartzBruhatStage e) := elementarySchwartzSeminorm (0, 0, 0, 0)
  have hQ : Continuous Q := elementarySchwartz_withSeminorms.continuous_seminorm _
  exact Seminorm.continuous_of_le (E := SchwartzBruhatStage e) hQ
    (fun f ↦ hq _ _ (apply_nonneg Q _) (sobolev_stage_bound a e f))

/-- Each fixed twist has a continuous uniform bound. At a compact-quotient stage the
bound follows from the corresponding Schwartz–Bruhat seminorm on the quotient. -/
private theorem sobolev_twist_seminorm (J : Set ℝ) (b : J) :
    ∃ p : Seminorm ℂ (ModulatedExponentialDecay m J), Continuous p ∧
      ∀ f g, Real.exp ((b : ℝ) * logModule m g) * ‖f.val g‖ ≤ p f := by
  refine (sobolev_bruhat_uniform (A := G)).elim fun q H ↦ ?_
  have hle := H.2.1
  have hq := H.2.2
  let p : Seminorm ℂ (ModulatedExponentialDecay m J) := q.comp (modulatedExponentialDecayTwist m J b)
  let K := {k : Subgroup G // IsCompact (k : Set G) ∧ IsCompactlyGeneratedGroup (lcaAnnihilator k)}
  have hp (k : K) : Continuous (p ∘ modulatedExponentialDecayStageInclusion m J k) := by
    let : IsClosed (k.val : Set G) := k.property.1.isClosed
    let : T1Space (G ⧸ k.val) := QuotientGroup.t1Space_iff.mpr k.property.1.isClosed
    let n := quotientModulation m k.val k.property.1
    refine (sobolev_bruhat_uniform (A := G ⧸ k.val)).elim fun q' H' ↦ ?_
    have hc' := H'.1
    have hle' := H'.2.1
    let Q : Seminorm ℂ (ModulatedExponentialDecayStage m J k) := q'.comp (modulatedExponentialDecayTwist n J b)
    have hQ : Continuous Q :=
      (withGeneratingSeminorms_spec _ _).continuous_seminorm (b, (⟨q', hc'⟩ : {p : Seminorm ℂ (SchwartzBruhat (G ⧸ k.val)) // Continuous p}))
    let P : Seminorm ℂ (ModulatedExponentialDecayStage m J k) := p.comp (modulatedExponentialDecayStageInclusion m J k)
    change Continuous P
    refine Seminorm.continuous_of_le (E := ModulatedExponentialDecayStage m J k) hQ (p := P) ?_
    intro f
    exact hq (modulatedExponentialDecayTwist m J b (modulatedExponentialDecayStageInclusion m J k f))
      (Q f) (apply_nonneg Q f) (fun x ↦ hle' (modulatedExponentialDecayTwist n J b f) (x : G ⧸ k.val))
  refine ⟨p, (withGeneratingSeminorms_spec _ _).continuous_seminorm
    (⟨p, hp⟩ : {q : Seminorm ℂ (modulatedExponentialDecaySubmodule m J) //
      ∀ k : K, Continuous (q ∘ modulatedExponentialDecayStageInclusion m J k)}), fun f g ↦ ?_⟩
  have hval := congrArg norm (modulatedExponentialDecayTwist_apply m J b f g)
  have hpos := NNReal.coe_pos.mpr (Units.zero_lt (m g))
  have hreal : ‖(((((m g).val : ℝ) ^ (b : ℝ)) : ℝ) : ℂ) * f.val g‖ =
      Real.exp ((b : ℝ) * logModule m g) * ‖f.val g‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
      Real.rpow_def_of_pos hpos, mul_comm (Real.log _) _]
  exact (hval.trans hreal).symm.le.trans (hle (modulatedExponentialDecayTwist m J b f) g)

/-- A nontrivial modulus tiles the log axis by translates of one compact band. -/
private theorem modulated_integrable_exp_neg_abs (hm : IsModulation m) (μ : Measure G) [μ.IsHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) : Integrable (fun x : G ↦ Real.exp (-δ * |logModule m x|)) μ := by
  let l := logModule m
  have hp := sobolev_log_proper m hm
  have hpos (g : G) : 0 < ((m g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hmul (g h : G) : l (g * h) = l g + l h := by
    simp only [l, map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul (hpos g).ne' (hpos h).ne']
  have hone : l 1 = 0 := by simp [l]
  obtain ⟨u, hu⟩ : ∃ u : G, 0 < l u := by
    obtain ⟨g, hg⟩ := hm.2
    have hne : l g ≠ 0 := by
      intro h
      apply hg
      apply Units.ext
      apply NNReal.eq
      change ((m g).val : ℝ) = 1
      rw [← Real.exp_log (hpos g), show Real.log ((m g).val : ℝ) = 0 from h, Real.exp_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨g⁻¹, by have hh := hmul g⁻¹ g; rw [inv_mul_cancel, hone] at hh; linarith⟩
    · exact ⟨g, h⟩
  let a := l u
  have ha : 0 < a := hu
  let s (k : ℤ) := l ⁻¹' Ico ((k : ℝ) * a) ((k : ℝ) * a + a)
  let f (g : G) := Real.exp (-δ * |l g|)
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul hp.continuous.abs)
  have hsm (k : ℤ) : MeasurableSet (s k) := hp.continuous.measurable measurableSet_Ico
  have hsc (k : ℤ) : IntegrableOn f (s k) μ :=
    (hf.continuousOn.integrableOn_compact (hp.isCompact_preimage isCompact_Icc)).mono_set
      (preimage_mono Ico_subset_Icc_self)
  have hseq (k : ℤ) : μ.real (s k) = μ.real (s 0) := by
    have ht : (fun g : G ↦ u ^ k * g) ⁻¹' s k = s 0 := by
      ext g
      change ((k : ℝ) * a ≤ l (u ^ k * g) ∧ l (u ^ k * g) < (k : ℝ) * a + a) ↔ _
      have hpow : l (u ^ k) = (k : ℝ) * a := by
        simp [l, a, map_zpow, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, Real.log_zpow]
      simp [hmul, hpow, s]
    simpa only [ht, measureReal_def] using
      (congrArg ENNReal.toReal (measure_preimage_mul μ (u ^ k) (s k))).symm
  let q := Real.exp (-δ * a)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) ha)
  have hgeom : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hsum : Summable (fun k : ℤ ↦ Real.exp (-δ * |(k : ℝ)| * a)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> convert hgeom using 1 <;> ext n <;>
      simp [q, ← Real.exp_nat_mul, mul_comm, mul_left_comm, mul_assoc]
  have hall : ⋃ k, s k = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro g
    refine ⟨⌊l g / a⌋, ?_⟩
    exact ⟨(le_div_iff₀ ha).mp (Int.floor_le _), by
      have hh := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (l g / a)); linarith⟩
  have hbound (k : ℤ) :
      (∫ g in s k, ‖f g‖ ∂μ) ≤ Real.exp (-δ * |(k : ℝ)| * a) * (Real.exp (δ * a) * μ.real (s 0)) := by
    have hle (g : G) (hg : g ∈ s k) : ‖f g‖ ≤ Real.exp (-δ * |(k : ℝ)| * a) * Real.exp (δ * a) := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hg' : (k : ℝ) * a ≤ l g ∧ l g < (k : ℝ) * a + a := hg
      have h := abs_sub_abs_le_abs_sub ((k : ℝ) * a) (l g)
      rw [abs_mul, abs_of_pos ha, abs_of_nonpos (sub_nonpos.mpr hg'.1)] at h
      nlinarith [mul_le_mul_of_nonneg_left (show |(k : ℝ)| * a - |l g| ≤ a by linarith) hδ.le]
    have hfin : μ (s k) < ∞ := (measure_mono (preimage_mono Ico_subset_Icc_self)).trans_lt
      (hp.isCompact_preimage (isCompact_Icc (a := (k : ℝ) * a) (b := (k : ℝ) * a + a))).measure_lt_top
    calc
      _ ≤ _ := setIntegral_mono_on (hsc k).norm (integrableOn_const hfin.ne) (hsm k) hle
      _ = _ := by rw [setIntegral_const, hseq]; simp [mul_assoc, mul_left_comm, mul_comm]
  have hI := integrableOn_iUnion_of_summable_integral_norm hsc
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound (hsum.mul_right _))
  rwa [hall, integrableOn_univ] at hI

private theorem sobolev_poly_exp_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ n ≤ C * Real.exp (δ * |x|) := by
  refine ⟨(n.factorial : ℝ) * Real.exp δ / δ ^ n, by positivity, fun x ↦ ?_⟩
  have h := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (mul_nonneg hδ.le (by positivity : 0 ≤ 1 + |x|)) n)
  rw [mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ n)]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

private theorem sobolev_margin {J : Set ℝ} (hJ : IsOpen J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    ∃ δ : ℝ, 0 < δ ∧ a - δ ∈ J ∧ b + δ ∈ J := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds ha)
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hb)
  let δ := min ε η / 2
  have hd : 0 < δ := half_pos (lt_min hε hη)
  refine ⟨δ, hd, hεs ?_, hηs ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
    linarith [min_le_left ε η, show δ = min ε η / 2 from rfl]
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    linarith [min_le_right ε η, show δ = min ε η / 2 from rfl]

private theorem sobolev_exp_margin {a b δ x t Q : ℝ} (hab : a ≤ b) (ht : 0 ≤ t)
    (h₁ : Real.exp ((a - δ) * x) * t ≤ Q) (h₂ : Real.exp ((b + δ) * x) * t ≤ Q) :
    t ^ 2 * (max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) * Real.exp (δ * |x|)) ≤
      Q ^ 2 * Real.exp (-δ * |x|) := by
  have h (d e : ℝ) (he : d * x + δ * |x| = e * x) (hQ : Real.exp (e * x) * t ≤ Q) :
      t ^ 2 * (Real.exp (2 * d * x) * Real.exp (δ * |x|)) ≤ Q ^ 2 * Real.exp (-δ * |x|) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le ht) hQ 2
    calc
      _ = (Real.exp (e * x) * t) ^ 2 * Real.exp (-δ * |x|) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_right_comm _ (t ^ 2), ← Real.exp_add, ← Real.exp_add,
          mul_comm (t ^ 2)]
        congr 2
        push_cast
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))]
    exact h b (b + δ) (by rw [abs_of_nonneg hx]; ring) h₂
  · rw [max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hx))]
    exact h a (a - δ) (by rw [abs_of_nonpos hx]; ring) h₁

private theorem weightedL2_le_majorant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : X → ℝ} (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x)
    (u : Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x))) (f : X → ℂ)
    (hf : (u : X → ℂ) =ᵐ[μ] f) (H : X → ℝ) (hi : Integrable H μ)
    (q : ℝ) (hq : 0 ≤ q) (h : ∀ x, ‖f x‖ ^ 2 * ρ x ≤ q ^ 2 * H x) :
    ‖u‖ ≤ q * Real.sqrt (∫ x, H x ∂μ) := by
  obtain ⟨h₂, he⟩ := weightedL2_norm_eq μ hρ hpos u
  have hle : ∀ᵐ x ∂μ, ‖u x‖ ^ 2 * ρ x ≤ q ^ 2 * H x :=
    hf.mono fun x hx ↦ (congrArg (fun z : ℂ ↦ ‖z‖ ^ 2 * ρ x) hx).le.trans (h x)
  have hmono := integral_mono_ae h₂ (hi.const_mul (q ^ 2)) hle
  rw [integral_const_mul] at hmono
  exact he.le.trans ((Real.sqrt_le_sqrt hmono).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq]))

private theorem sobolev_continuous_of_bound {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →ₗ[ℂ] F) (q : Seminorm ℂ E) (hq : Continuous q) (C : ℝ) (h : ∀ f, ‖L f‖ ≤ q f * C) :
    Continuous L := by
  apply continuous_of_continuousAt_zero L.toAddMonoidHom
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) h (by simpa only [map_zero, zero_mul] using (hq.tendsto 0).mul_const C)

/-- A continuous seminorm bound by an integrable majorant gives the weighted L² inclusion.
The local test criterion supplies its dense range. -/
private theorem modulatedDecay_embed (hm : IsModulation m) (J : Set ℝ) (c : J)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (q : Seminorm ℂ (ModulatedExponentialDecay m J)) (hq : Continuous q)
    (H : G → ℝ) (hi : Integrable H (canonicalModulatedHaar m hm))
    (hbound : ∀ (f : ModulatedExponentialDecay m J) x, ‖f.val x‖ ^ 2 * ρ (logModule m x) ≤ (q f) ^ 2 * H x) :
    let μ := canonicalModulatedHaar m hm
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (ρ (logModule m x))
    ∃ j : ModulatedExponentialDecay m J →L[ℂ] Lp ℂ 2 ν,
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : G → ℂ) =ᵐ[μ] f.val := by
  intro μ ν
  let : μ.IsHaarMeasure := (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hl := (sobolev_log_proper m hm).continuous
  have hρ' := hρ.comp hl
  let : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hρ'
  have hw : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hv : μ ≪ ν := withDensity_absolutelyContinuous' hρ'.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos _)).ne')
  have cont (f : ModulatedExponentialDecay m J) : Continuous f.val := by
    let F := modulatedExponentialDecayTwist m J c f
    have h (x : G) : (Real.exp (-(logModule m x * (c : ℝ))) : ℂ) * F x = f.val x := by
      rw [show F x = _ from modulatedExponentialDecayTwist_apply m J c f x,
        Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (m x))), ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hl.mul continuous_const).neg)).mul
      (continuous_schwartzBruhat F)).congr h
  have hint (f : ModulatedExponentialDecay m J) :
      Integrable (fun x ↦ ‖f.val x‖ ^ 2 * ρ (logModule m x)) μ := by
    apply (hi.const_mul ((q f) ^ 2)).mono' (((cont f).norm.pow 2).mul hρ').aestronglyMeasurable
    exact ae_of_all _ fun x ↦ (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos _).le)).le.trans (hbound f x)
  have mem (f : ModulatedExponentialDecay m J) : MemLp f.val 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (cont f).aestronglyMeasurable).2
    apply (integrable_withDensity_iff hρ'.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [comp_apply, ENNReal.toReal_ofReal (hpos _).le] using hint f
  let L : ModulatedExponentialDecay m J →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun f := (mem f).toLp f.val
      map_add' f g := MemLp.toLp_add (mem f) (mem g)
      map_smul' d f := MemLp.toLp_const_smul d (mem f) }
  have rep (f : ModulatedExponentialDecay m J) : (L f : G → ℂ) =ᵐ[μ] f.val := hv.ae_eq (mem f).coeFn_toLp
  have bound (f : ModulatedExponentialDecay m J) : ‖L f‖ ≤ q f * Real.sqrt (∫ x, H x ∂μ) :=
    weightedL2_le_majorant (ρ := fun x ↦ ρ (logModule m x)) hρ'.measurable (fun x ↦ hpos _) (L f) f.val
      (rep f) H hi (q f) (apply_nonneg q f) (hbound f)
  have hL : Continuous L := sobolev_continuous_of_bound L q hq _ bound
  refine ⟨⟨L, hL⟩, ?_, ?_, rep⟩
  · intro f g h
    change L f = L g at h
    exact Subtype.ext (Measure.eq_of_ae_eq ((rep f).symm.trans
      ((congrArg (fun v : Lp ℂ 2 ν ↦ (v : G → ℂ)) h).eventuallyEq.trans (rep g))) (cont f) (cont g))
  intro u
  have hh := modulatedDecay_supported_closure m J hv hw univ univ (Subset.rfl) MeasurableSet.univ
    (ae_of_all _ fun _ h ↦ h) (fun x _ ↦ by
      obtain ⟨f, hf, _, _, hn⟩ := modulatedDecay_local m hm J univ isOpen_univ x trivial
      exact ⟨f, hf, mem f, subset_univ _, hn⟩)
  have hu : u ∈ {y : Lp ℂ 2 ν | (y : G → ℂ) =ᵐ[μ] univ.indicator y} := by
    change (u : G → ℂ) =ᵐ[μ] univ.indicator u
    rw [indicator_univ]
  rw [← hh] at hu
  apply closure_mono _ hu
  rintro t ⟨f, _, ht⟩
  exact ⟨f, Lp.ext (hw.ae_eq ((rep f).trans ht.symm))⟩

private theorem modulatedDecay_dense_of_weight (hm : IsModulation m) (J : Set ℝ) (hJ : IsOpen J)
    (a b : ℝ) (hab : a ≤ b) (ha : a ∈ J) (hb : b ∈ J) (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hpos : ∀ x, 0 < ρ x) (D : ℝ) (hD : 0 ≤ D) (n : ℕ)
    (hle : ∀ x, ρ x ≤ D * (1 + |x|) ^ n * max (Real.exp (2 * a * x)) (Real.exp (2 * b * x))) :
    let μ := canonicalModulatedHaar m hm
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (ρ (logModule m x))
    ∃ j : ModulatedExponentialDecay m J →L[ℂ] Lp ℂ 2 ν,
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : G → ℂ) =ᵐ[μ] f.val := by
  intro μ ν
  let margin := sobolev_margin hJ ha hb
  let δ := margin.choose
  have hd : 0 < δ := margin.choose_spec.1
  let poly := sobolev_poly_exp_bound n hd
  let C := poly.choose
  have hC : 0 ≤ C := poly.choose_spec.1
  have hpoly := poly.choose_spec.2
  let pa := sobolev_twist_seminorm m J ⟨a - δ, margin.choose_spec.2.1⟩
  let pb := sobolev_twist_seminorm m J ⟨b + δ, margin.choose_spec.2.2⟩
  let p := pa.choose
  let q := pb.choose
  have hp : Continuous p := pa.choose_spec.1
  have hq : Continuous q := pb.choose_spec.1
  have hpa := pa.choose_spec.2
  have hqb := pb.choose_spec.2
  let : μ.IsHaarMeasure := (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hi := modulated_integrable_exp_neg_abs m hm μ hd
  have hpoint (f : ModulatedExponentialDecay m J) (g : G) :
      ‖f.val g‖ ^ 2 * ρ (logModule m g) ≤ ((p + q) f) ^ 2 * (D * C * Real.exp (-δ * |logModule m g|)) := by
    let x := logModule m g
    let t := ‖f.val g‖
    let W := max (Real.exp (2 * a * x)) (Real.exp (2 * b * x))
    have hW : 0 ≤ W := (Real.exp_pos _).le.trans (le_max_left _ _)
    have hh := sobolev_exp_margin (δ := δ) (x := x) hab (norm_nonneg (f.val g))
      ((hpa f g).trans (le_add_of_nonneg_right (apply_nonneg q f)))
      ((hqb f g).trans (le_add_of_nonneg_left (apply_nonneg p f)))
    change t ^ 2 * ρ x ≤ (p f + q f) ^ 2 * (D * C * Real.exp (-δ * |x|))
    calc
      _ ≤ t ^ 2 * (D * (C * Real.exp (δ * |x|)) * W) :=
        mul_le_mul_of_nonneg_left ((hle x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoly x) hD) hW)) (sq_nonneg _)
      _ = D * C * (t ^ 2 * (W * Real.exp (δ * |x|))) := by ring
      _ ≤ D * C * ((p f + q f) ^ 2 * Real.exp (-δ * |x|)) :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg hD hC)
      _ = _ := by ring
  exact modulatedDecay_embed m hm J ⟨a, ha⟩ ρ hρ hpos (p + q) (hp.add hq)
    (fun g ↦ (D * C) * Real.exp (-δ * |logModule m g|)) (hi.const_mul _) hpoint

private theorem sobolev_line_poly_bound (b : ℝ) (N : ℕ) (x : ℝ) : lineSobolevDensity b N x ≤ ((N : ℝ) + 1) * (1 + |x|) ^ (2 * N) *
    max (Real.exp (2 * b * x)) (Real.exp (2 * b * x)) := by
  rw [max_self, lineSobolevDensity, mul_comm (Real.exp _), pow_mul]
  gcongr
  calc (1 + x ^ 2) ^ N ≤ ((1 + |x|) ^ 2) ^ N := by
         gcongr
         nlinarith [sq_abs x, abs_nonneg x]
       _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])

end

/-- Paper: Theorem 10.2.1.5(1), p. 560. With canonical Haar measure, the
exponential-decay tests complete to the weighted L² on the group. -/
theorem modulatedLineSobolev_dense (hm : IsModulation m) (_hms : Surjective m)
    (b : ℝ) (N : ℕ) :
    let μ := canonicalModulatedHaar m hm
    ∃ j : ModulatedExponentialDecay m univ →L[ℂ] LineSobolev μ (logModule m) b N,
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : G → ℂ) =ᵐ[μ] f.val := by
  intro μ
  let h := modulatedDecay_dense_of_weight m hm univ isOpen_univ b b le_rfl trivial trivial
    (lineSobolevDensity b N) (continuous_lineSobolevDensity b N) (lineSobolevDensity_pos b N) (N + 1) (by positivity) (2 * N) (sobolev_line_poly_bound b N)
  exact h

/-- Paper: Theorem 10.2.1.5(1), p. 560. On a split modulated group the closed
cutoff range is the closure of the tests with support strictly above the cutoff.
Deviation: The section to all positive reals in the paper entails surjectivity. -/
theorem modulatedLineSobolev_cutoff_closure (hm : IsModulation m) (_hms : Surjective m)
    (a b : ℝ) (_ha : 1 < a) (N : ℕ) :
    let μ := canonicalModulatedHaar m hm
    closure {u : LineSobolev μ (logModule m) b N |
      ∃ f : ModulatedExponentialDecay m univ,
        tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log a) ∧
          (u : G → ℂ) =ᵐ[μ] f.val} =
      {u : LineSobolev μ (logModule m) b N |
        (u : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ici (-Real.log a)).indicator (u : G → ℂ)} := by
  exact modulatedDecay_cutoff m hm _hms (-Real.log a) _ (continuous_lineSobolevDensity b N)
    (lineSobolevDensity_pos b N)

section

private theorem sobolevSplit_tensor (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [mK : MeasurableSpace m.toMonoidHom.ker] [BorelSpace m.toMonoidHom.ker]
    (μ₁ : Measure m.toMonoidHom.ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) :
    let μ := canonicalModulatedHaar m hm
    let η := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    let μw := μ.withDensity fun g ↦ ENNReal.ofReal (ρ (logModule m g))
    ∃ P : Lp ℂ 2 μw ≃ₗᵢ[ℂ] UniformSpace.Completion (Lp ℂ 2 η ⊗[ℂ] Lp ℂ 2 μ₁),
      ∀ (f : Lp ℂ 2 η) (g : Lp ℂ 2 μ₁) (u : Lp ℂ 2 μw),
        (fun p : m.toMonoidHom.ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          (fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) → P u = ↑(f ⊗ₜ[ℂ] g) := by
  have hmK : mK = Subtype.instMeasurableSpace := by
    apply Eq.trans (BorelSpace.measurable_eq (α := m.toMonoidHom.ker))
    let : MeasurableSpace m.toMonoidHom.ker := Subtype.instMeasurableSpace
    exact (BorelSpace.measurable_eq (α := m.toMonoidHom.ker)).symm
  subst mK
  intro μ η μw
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let d := (MeasurableEquiv.prodComm : ℝ × m.toMonoidHom.ker ≃ᵐ _).trans
    ((MeasurableEquiv.refl _).prodCongr sobolevLogEquiv.toMeasurableEquiv)
  have hd : MeasurePreserving d (volume.prod μ₁) (μ₁.prod positiveRealHaar) :=
    ((MeasurePreserving.id μ₁).prod sobolevLogEquiv_preserving).comp Measure.measurePreserving_swap
  let e := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  have he : MeasurePreserving e (μ₁.prod positiveRealHaar) μ :=
    ⟨e.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁).symm⟩
  let φ := d.trans e
  have hφ : MeasurePreserving φ (volume.prod μ₁) μ := he.comp hd
  have hlog (p : ℝ × m.toMonoidHom.ker) : logModule m (φ p) = p.1 := by
    change Real.log ((m ((p.2 : G) * τ (sobolevLogEquiv p.1))).val : ℝ) = _
    rw [map_mul, show m (p.2 : G) = 1 from p.2.property, one_mul, hτ]
    exact sobolevLogEquiv_log _
  have hw : MeasurePreserving φ (η.prod μ₁) μw := by
    refine ⟨φ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply φ.measurable hs, show η.prod μ₁ = _ from
      prod_withDensity_left (μ := volume) (ν := μ₁) hρ.measurable.ennreal_ofReal,
      withDensity_apply _ (φ.measurable hs), withDensity_apply _ hs,
      ← hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding _ s]
    simp only [hlog]
  let L := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ φ hw
  have hsur : Surjective L := by
    intro v
    refine ⟨Lp.compMeasurePreserving φ.symm (hw.symm φ) v, ?_⟩
    change Lp.compMeasurePreserving φ hw _ = _
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [MeasurableEquiv.symm_comp_self] using Lp.compMeasurePreserving_id_apply v
  obtain ⟨A, hA⟩ := exists_l2TensorProduct_isometry η μ₁
  refine ⟨(LinearIsometryEquiv.ofSurjective L hsur).trans A.symm, fun f g u hu ↦ ?_⟩
  apply A.injective
  change A (A.symm (L u)) = _
  rw [A.apply_symm_apply]
  apply Lp.ext
  have hac : η.prod μ₁ ≪ volume.prod μ₁ := by
    rw [show η.prod μ₁ = _ from prod_withDensity_left (μ := volume) (ν := μ₁) hρ.measurable.ennreal_ofReal]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [Lp.coeFn_compMeasurePreserving u hw, hA f g, hac.ae_le (hd.quasiMeasurePreserving.ae hu)] with p hx hy hz
  change (L u) p = _
  rw [show (L u) p = u (φ p) from hx, hy]
  change u (φ p) = f (Real.log ((sobolevLogEquiv p.1).val : ℝ)) * g p.2 at hz
  simpa only [sobolevLogEquiv_log] using hz

open UniformSpace in
private theorem exists_completion_isometry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) :
    ∃ P : Completion E ≃ₗᵢ[ℂ] Completion F, ∀ x : E, P ↑x = ↑(e x) := by
  let i : E →ₗ[ℂ] Completion E := Completion.toComplL.toLinearMap
  let j : F →ₗ[ℂ] Completion F := Completion.toComplL.toLinearMap
  have h (x : E) : ‖j (e x)‖ = ‖i x‖ := by
    change ‖(↑(e x) : Completion F)‖ = ‖(↑x : Completion E)‖
    simp
  exact ⟨e.toLinearEquiv.extendOfIsometry i j Completion.denseRange_coe Completion.denseRange_coe h,
    e.toLinearEquiv.extendOfIsometry_eq i j Completion.denseRange_coe Completion.denseRange_coe h⟩

end

local notation "Ker" => m.toMonoidHom.ker
local instance instMeasurableSpaceDualKerSec2 : MeasurableSpace (PontryaginDual Ker) := borel _

/-- Paper: Corollary 10.2.1.7, p. 562. The character coordinate selected by the
homomorphic section evaluates ω on the norm-one factor of g. -/
def sobolevSplitPhase (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) (ω : PontryaginDual Ker)
    (g : G) : ℂ := (ω ⟨g / τ (m g), by change m (g / τ (m g)) = 1; simp [hτ _]⟩ : Circle)

/-- Paper: Corollary 10.2.1.7, p. 562. A split product has the positive compact
character of its kernel factor, independently of the radial factor. -/
theorem sobolevSplitPhase_apply (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) (ω : PontryaginDual Ker)
    (h : Ker) (t : ℝ≥0ˣ) : sobolevSplitPhase m τ hτ ω ((h : G) * τ t) = (ω h : Circle) := by
  have hmt : m ((h : G) * τ t) = t := by
    rw [map_mul, show m (h : G) = 1 from h.property, one_mul]
    exact hτ t
  apply congrArg (fun g : Ker ↦ ((ω g : Circle) : ℂ))
  apply Subtype.ext
  change ((h : G) * τ t) / τ (m ((h : G) * τ t)) = (h : G)
  rw [hmt, mul_div_cancel_right]

/-- The compact Fourier isometry in positive-character coordinates. -/
private theorem compactPositiveFourier [CompactSpace Ker]
    [MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1) :
    ∃ A : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker)),
      ∀ g ω, A g ω = lcaFourier μ₁ g ω⁻¹ := by
  let : BorelSpace (PontryaginDual Ker) := ⟨rfl⟩
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  obtain ⟨ν, hν, -⟩ := lcaPlancherelMeasure_existsUnique μ₁
  let : ν.IsHaarMeasure := hν.1
  have hFourier :
      lcaFourier μ₁ (fun _ ↦ (1 : ℂ)) = ({1} : Set (PontryaginDual Ker)).indicator (fun _ ↦ 1) := by
    ext χ
    by_cases hχ : χ = 1
    · subst χ
      simp [lcaFourier, PontryaginDual.one_apply, measureReal_def, hμ₁]
    · obtain ⟨a, ha⟩ : ∃ a : Ker, χ a ≠ 1 := by
        by_contra! h
        exact hχ (PontryaginDual.ext (fun x ↦ (h x).trans (PontryaginDual.one_apply x).symm))
      let k : Ker → ℂ := fun x ↦ star (χ x : ℂ)
      have htranslate : star (χ a : ℂ) * (∫ x, k x ∂μ₁) = ∫ x, k x ∂μ₁ := by
        calc
          _ = ∫ x, star (χ a : ℂ) * k x ∂μ₁ := (integral_const_mul _ _).symm
          _ = ∫ x, k (a * x) ∂μ₁ := by
            simp only [k, map_mul, Circle.coe_mul, star_mul, mul_comm]
          _ = _ := integral_mul_left_eq_self k a
      have ha' : star (χ a : ℂ) ≠ 1 := by
        intro h
        apply ha
        apply Subtype.ext
        simpa using congrArg (star : ℂ → ℂ) h
      have hzero : (∫ x, k x ∂μ₁) = 0 :=
        (mul_eq_zero.mp (show (star (χ a : ℂ) - 1) * (∫ x, k x ∂μ₁) = 0 by
          rw [sub_mul, one_mul, htranslate, sub_self])).resolve_left (sub_ne_zero.mpr ha')
      simpa [lcaFourier, k, hχ] using hzero
  have hNorm := (hν.2.2 (fun _ ↦ (1 : ℂ)) (integrable_const _) (memLp_const _)).2
  rw [hFourier, eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet
    (by norm_num) (by simp), eLpNorm_const' _ (by norm_num) (by simp)] at hNorm
  have hr : 0 < (1 / (2 : ℝ≥0∞).toReal : ℝ) := by norm_num
  have hνone : ν {1} = 1 := by
    apply (ENNReal.strictMono_rpow_of_pos hr).injective
    simpa [hμ₁] using hNorm
  let η : Measure (PontryaginDual Ker) := Measure.count
  have hνpoint (χ : PontryaginDual Ker) : ν {χ} = 1 := by
    rw [← hνone, ← measure_preimage_mul ν χ {χ}]
    congr 1
    ext ψ
    simp
  have hfinite (s : Set (PontryaginDual Ker)) (hs : s.Finite) : ν s = η s := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simp
    | @insert χ s hχ hs ih =>
      rw [← singleton_union, measure_union (disjoint_singleton_left.mpr hχ) hs.measurableSet,
        measure_union (disjoint_singleton_left.mpr hχ) hs.measurableSet,
        hνpoint, ih, show η {χ} = 1 from Measure.count_singleton χ]
  have hcount : ν = η := by
    ext s hs
    by_cases hf : s.Finite
    · exact hfinite s hf
    · have hinf : s.Infinite := hf
      rw [show η s = ∞ from Measure.count_apply_infinite hinf]
      apply top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun n ↦ ?_)
      obtain ⟨v, hv, rfl⟩ := hinf.exists_subset_card_eq n
      calc
        (v.card : ℝ≥0∞) = η (v : Set (PontryaginDual Ker)) := (Measure.count_apply_finset v).symm
        _ = ν (v : Set (PontryaginDual Ker)) := (hfinite _ v.finite_toSet).symm
        _ ≤ ν s := measure_mono hv
  have hη : IsLCAPlancherelMeasure μ₁ η := hcount ▸ hν
  let : η.IsHaarMeasure := hη.1
  obtain ⟨F, hF, -⟩ := lcaFourier_unitary μ₁ η hη
  let inv := MeasurableEquiv.inv (PontryaginDual Ker)
  have hInv : MeasurePreserving inv η η := Measure.measurePreserving_inv η
  let L := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ inv hInv
  have hsurj : Surjective L := by
    intro v
    refine ⟨Lp.compMeasurePreserving inv.symm (hInv.symm inv) v, ?_⟩
    change Lp.compMeasurePreserving inv hInv _ = _
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [MeasurableEquiv.symm_comp_self] using Lp.compMeasurePreserving_id_apply v
  refine ⟨F.trans (LinearIsometryEquiv.ofSurjective L hsurj), fun g ω ↦ ?_⟩
  have hg := Lp.memLp g
  have h' := hF g (hg.integrable (by norm_num)) hg
  rw [Lp.toLp_coeFn] at h'
  exact (Measure.ae_count_iff.mp (Lp.coeFn_compMeasurePreserving (F g) hInv) ω).trans
    (Measure.ae_count_iff.mp h' ω⁻¹)

/-- Paper: Theorem 10.2.1.5(2), p. 560. In split coordinates the Mellin isometry
takes a product to its positive-character Fourier coefficients tensored with the scalar traces. -/
theorem modulatedLineSobolev_mellin (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (_hτ : RightInverse τ m)
    [MeasurableSpace m.toMonoidHom.ker] [BorelSpace m.toMonoidHom.ker]
    (μ₁ : Measure m.toMonoidHom.ker) [μ₁.IsHaarMeasure] (_hμ₁ : μ₁ univ = 1)
    (a b : ℝ) (_ha : 1 < a) (N : ℕ) :
    let μ := canonicalModulatedHaar m hm
    let ν : Measure ℝ := ENNReal.ofReal (1 / (2 * Real.pi)) • volume
    let H := ScalarLineHardySobolev b N
    ∃ M : LineSobolev μ (logModule m) b N ≃ₗᵢ[ℂ]
        UniformSpace.Completion (Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker)) ⊗[ℂ] H),
      ∀ (g : Lp ℂ 2 μ₁) (f : PositiveRealExponentialDecay univ)
        (u : LineSobolev μ (logModule m) b N),
        (fun p : m.toMonoidHom.ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[
          μ₁.prod positiveRealHaar] (fun p ↦ g p.1 * f.val (Real.log (p.2.val : ℝ))) →
        ∃ (w : Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker))) (v : H),
          (∀ ω, w ω = lcaFourier μ₁ g ω⁻¹) ∧ (∀ k : Fin (N + 1), (v.val () k : ℝ → ℂ) =ᵐ[ν]
            fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t)))
              (verticalPoint b y)) ∧ M u = ↑(w ⊗ₜ[ℂ] v) := by
  intro μ ν H
  let : CompactSpace Ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let U := Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x))
  let V := Lp ℂ 2 μ₁
  let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker))
  let : InnerProductSpace ℂ H := Submodule.innerProductSpace H
  have hAex := compactPositiveFourier m μ₁ _hμ₁
  let A : V ≃ₗᵢ[ℂ] E := hAex.choose
  have hA := hAex.choose_spec
  have hPex := sobolevSplit_tensor m hm τ _hτ μ₁ _hμ₁
    (lineSobolevDensity b N) (continuous_lineSobolevDensity b N)
  let P : LineSobolev μ (logModule m) b N ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V) := hPex.choose
  have hP := hPex.choose_spec
  have hSex := scalarLineSobolev_mellin b N
  let S : U ≃ₗᵢ[ℂ] H := hSex.choose
  have hS := hSex.choose_spec
  have hjex := scalarLineSobolev_dense b N
  let j : PositiveRealExponentialDecay univ →L[ℂ] U := hjex.choose
  have hj := hjex.choose_spec.2.2
  let e : U ⊗[ℂ] V ≃ₗᵢ[ℂ] E ⊗[ℂ] H :=
    (TensorProduct.commIsometry ℂ U V).trans (TensorProduct.congrIsometry A S)
  have hQex := exists_completion_isometry e
  let Q := hQex.choose
  have hQ := hQex.choose_spec
  refine ⟨P.trans Q, fun g f u hu ↦ ⟨A g, S (j f), hA g, fun k ↦ ?_, ?_⟩⟩
  · exact (show ν ≪ volume from Measure.smul_absolutelyContinuous).ae_eq (hS f (j f) (hj f).1 k)
  · change Q (P u) = _
    have hfg : (fun p : Ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        (fun p ↦ j f (Real.log (p.2.val : ℝ)) * g p.1) := by
      filter_upwards [hu, (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae
          (sobolevLog_ae (hj f).1)] with p hp hf
      change j f (Real.log (p.2.val : ℝ)) = f.val _ at hf
      simpa only [hf, mul_comm] using hp
    exact (congrArg Q (hP (j f) g u hfg)).trans (hQ (j f ⊗ₜ[ℂ] g))


/-- Paper: Theorem 10.2.1.5(3), p. 560. The Hilbert tensor with a scalar support
summand is realized as the closed span of its elementary tensors in the full tensor. -/
def hardySobolevLineTensorSupport {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : Submodule ℂ H) :
    Submodule ℂ (UniformSpace.Completion (E ⊗[ℂ] H)) :=
  (Submodule.span ℂ {u | ∃ (e : E) (v : V), u = ↑(e ⊗ₜ[ℂ] (v.val : H))}).topologicalClosure

instance instCompleteSpaceHardySobolevLineTensorSupport
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : Submodule ℂ H) :
    CompleteSpace (hardySobolevLineTensorSupport E V) := by
  unfold hardySobolevLineTensorSupport
  infer_instance

/-- A product of two weighted L² factors has a group representative in split coordinates. -/
private theorem sobolevSplit_product (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [mK : MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (f : Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))) (g : Lp ℂ 2 μ₁) :
    ∃ u : Lp ℂ 2 ((canonicalModulatedHaar m hm).withDensity fun x ↦
      ENNReal.ofReal (ρ (logModule m x))),
      (fun p : Ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1 := by
  have hmK : mK = Subtype.instMeasurableSpace := by
    apply Eq.trans (BorelSpace.measurable_eq (α := Ker))
    let : MeasurableSpace Ker := Subtype.instMeasurableSpace
    exact (BorelSpace.measurable_eq (α := Ker)).symm
  subst mK
  let μ := canonicalModulatedHaar m hm
  let η := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  let μw := μ.withDensity fun x ↦ ENNReal.ofReal (ρ (logModule m x))
  let : CompactSpace Ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let d := (MeasurableEquiv.prodComm : ℝ × Ker ≃ᵐ _).trans
    ((MeasurableEquiv.refl _).prodCongr sobolevLogEquiv.toMeasurableEquiv)
  have hd : MeasurePreserving d (volume.prod μ₁) (μ₁.prod positiveRealHaar) :=
    ((MeasurePreserving.id μ₁).prod sobolevLogEquiv_preserving).comp Measure.measurePreserving_swap
  let e := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  have he : MeasurePreserving e (μ₁.prod positiveRealHaar) μ :=
    ⟨e.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁).symm⟩
  let φ := d.trans e
  have hφ : MeasurePreserving φ (volume.prod μ₁) μ := he.comp hd
  have hlog (p : ℝ × Ker) : logModule m (φ p) = p.1 := by
    change Real.log ((m ((p.2 : G) * τ (sobolevLogEquiv p.1))).val : ℝ) = _
    rw [map_mul, show m (p.2 : G) = 1 from p.2.property, one_mul, hτ]
    exact sobolevLogEquiv_log _
  have hden : η.prod μ₁ = (volume.prod μ₁).withDensity (fun p : ℝ × Ker ↦ ENNReal.ofReal (ρ p.1)) :=
    prod_withDensity_left hρ.measurable.ennreal_ofReal
  have hw : MeasurePreserving φ (η.prod μ₁) μw := by
    refine ⟨φ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply φ.measurable hs, hden, withDensity_apply _ (φ.measurable hs),
      withDensity_apply _ hs, ← hφ.setLIntegral_comp_preimage_emb φ.measurableEmbedding _ s]
    simp only [hlog]
  have hvol : volume.prod μ₁ ≪ η.prod μ₁ := by
    rw [hden]
    exact withDensity_absolutelyContinuous' (hρ.measurable.ennreal_ofReal.comp measurable_fst).aemeasurable
      (ae_of_all _ fun p ↦ (ENNReal.ofReal_pos.mpr (hp p.1)).ne')
  obtain ⟨A, hA⟩ := exists_l2TensorProduct_isometry η μ₁
  let v := A ↑(f ⊗ₜ[ℂ] g)
  let u := Lp.compMeasurePreserving φ.symm (hw.symm φ) v
  refine ⟨u, ?_⟩
  have heq : (fun p : ℝ × Ker ↦ u (φ p)) =ᵐ[volume.prod μ₁]
      (fun p ↦ f p.1 * g p.2) := by
    apply hvol.ae_eq
    filter_upwards [hw.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v (hw.symm φ)),
      hA f g] with p h₁ h₂
    refine h₁.trans ?_
    change v (φ.symm (φ p)) = _
    rw [φ.symm_apply_apply]
    exact h₂
  filter_upwards [(hd.symm d).quasiMeasurePreserving.ae heq] with p hp
  have h₁ : (d.symm p).1 = Real.log (p.2.val : ℝ) := by
    rw [← sobolevLogEquiv_log (d.symm p).1]
    exact congrArg (fun q : Ker × ℝ≥0ˣ ↦ Real.log (q.2.val : ℝ)) (d.apply_symm_apply p)
  have h₂ : (d.symm p).2 = p.1 := congrArg Prod.fst (d.apply_symm_apply p)
  change u (e (d (d.symm p))) = f (d.symm p).1 * g (d.symm p).2 at hp
  rw [d.apply_symm_apply, h₁, h₂] at hp
  exact hp


/-- The product formula of the full Mellin map extends from radial tests to all radial
weighted L² classes. -/
private theorem modulatedLineSobolev_mellin_product (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) [MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (a b : ℝ) (ha : 1 < a) (N : ℕ) :
    let μ := canonicalModulatedHaar m hm
    let U := ScalarLineSobolev b N
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker))
    let V := Lp ℂ 2 μ₁
    let W := LineSobolev μ (logModule m) b N
    ∃ (A : V ≃ₗᵢ[ℂ] E) (P : W ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V)),
      (∀ g ω, A g ω = lcaFourier μ₁ g ω⁻¹) ∧
      ∀ (f : U) (g : V),
        let u := P.symm ↑(f ⊗ₜ[ℂ] g)
        (fun p : Ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
            (fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) ∧
          (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose u =
            ↑(A g ⊗ₜ[ℂ] (scalarLineSobolev_mellin b N).choose f) := by
  intro μ U E V W
  let H := ScalarLineHardySobolev b N
  let : CompactSpace Ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  have hAex := compactPositiveFourier m μ₁ hμ₁
  let A : V ≃ₗᵢ[ℂ] E := hAex.choose
  have hA := hAex.choose_spec
  have hPex := sobolevSplit_tensor m hm τ hτ μ₁ hμ₁ _ (continuous_lineSobolevDensity b N)
  let P : W ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V) := hPex.choose
  have hP := hPex.choose_spec
  let M := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose
  have hM := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose_spec
  let S := (scalarLineSobolev_mellin b N).choose
  have hS := (scalarLineSobolev_mellin b N).choose_spec
  have hrep (f : U) (g : V) :
      (fun p : Ker × ℝ≥0ˣ ↦ P.symm ↑(f ⊗ₜ[ℂ] g) ((p.1 : G) * τ p.2)) =ᵐ[
        μ₁.prod positiveRealHaar] fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1 := by
    have h := sobolevSplit_product m hm τ hτ μ₁ hμ₁ _
      (continuous_lineSobolevDensity b N) (lineSobolevDensity_pos b N) f g
    obtain ⟨u, hu⟩ := h
    have hPu : P u = ↑(f ⊗ₜ[ℂ] g) := hP f g u hu
    simpa only [← hPu, LinearIsometryEquiv.symm_apply_apply] using hu
  refine ⟨A, P, hA, fun f g ↦ ⟨hrep f g, ?_⟩⟩
  have hjex := scalarLineSobolev_dense b N
  let j : PositiveRealExponentialDecay univ →L[ℂ] U := hjex.choose
  have hd := hjex.choose_spec.2.1
  have hj := hjex.choose_spec.2.2
  let T : U →L[ℂ] U ⊗[ℂ] V := ((TensorProduct.mk ℂ U V).flip g).mkContinuous ‖g‖
    (fun x ↦ by change ‖x ⊗ₜ[ℂ] g‖ ≤ _; rw [TensorProduct.norm_tmul, mul_comm])
  let L : H →L[ℂ] E ⊗[ℂ] H := (TensorProduct.mk ℂ E H (A g)).mkContinuous ‖A g‖
    (fun x ↦ by change ‖A g ⊗ₜ[ℂ] x‖ ≤ _; rw [TensorProduct.norm_tmul])
  apply hd.induction_on (p := fun f ↦ M (P.symm ↑(T f)) = ↑(L (S f))) f
  · have hT : Continuous (fun x : U ⊗[ℂ] V ↦
        (x : UniformSpace.Completion (U ⊗[ℂ] V))) := UniformSpace.Completion.continuous_coe _
    have hL : Continuous (fun x : E ⊗[ℂ] H ↦
        (x : UniformSpace.Completion (E ⊗[ℂ] H))) := UniformSpace.Completion.continuous_coe _
    exact isClosed_eq (M.continuous.comp (P.symm.continuous.comp (hT.comp T.continuous)))
      (hL.comp (L.continuous.comp S.continuous))
  · intro φ
    let u := P.symm ↑(j φ ⊗ₜ[ℂ] g)
    have hu : (fun p : Ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        fun p ↦ g p.1 * φ.val (Real.log (p.2.val : ℝ)) := by
      filter_upwards [hrep (j φ) g, (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae
        (sobolevLog_ae (hj φ).1)] with p h₁ h₂
      change (j φ) (Real.log (p.2.val : ℝ)) = φ.val _ at h₂
      simpa only [h₂, mul_comm] using h₁
    have h := hM g φ u hu
    let w : E := h.choose
    let v : H := h.choose_spec.choose
    have hw := h.choose_spec.choose_spec.1
    have hv := h.choose_spec.choose_spec.2.1
    have he := h.choose_spec.choose_spec.2.2
    have hw' : w = A g := Lp.ext (ae_of_all _ fun ω ↦ (hw ω).trans (hA g ω).symm)
    have hv' : v = S (j φ) := by
      apply Subtype.ext
      ext i k : 2
      cases i
      exact Lp.ext ((hv k).trans ((show sobolevAngularHaar ≪ volume from
        Measure.smul_absolutelyContinuous).ae_eq (hS φ (j φ) (hj φ).1 k)).symm)
    change M u = ↑(A g ⊗ₜ[ℂ] S (j φ))
    exact he.trans (congrArg₂ (fun (w : E) (v : H) ↦
      (↑(w ⊗ₜ[ℂ] v) : UniformSpace.Completion (E ⊗[ℂ] H))) hw' hv')

/-- A group support summand is the fixed space of its cutoff projection. -/
private theorem mem_modulatedLineSobolevSupported (μ : Measure G) (hl : Measurable (logModule m)) (b : ℝ) (N : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) (f : LineSobolev μ (logModule m) b N) :
    f ∈ lineSobolevSupported μ (logModule m) b N U ↔
      (f : G → ℂ) =ᵐ[μ] (logModule m ⁻¹' U).indicator (f : G → ℂ) := by
  let ρ := lineSobolevDensity b N
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (ρ (logModule m x))
  have hμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hvol : μ ≪ ν :=
    withDensity_absolutelyContinuous' ((continuous_lineSobolevDensity b N).measurable.comp hl).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N (logModule m x))).ne')
  obtain ⟨P, -, hP⟩ := hardySobolevCutoff_spec (μ := ν) (hl hU)
  let K : Submodule ℂ (LineSobolev μ (logModule m) b N) :=
    LinearMap.eqLocus (P : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) LinearMap.id
  have hK (g : LineSobolev μ (logModule m) b N) : g ∈ K ↔ (g : G → ℂ) =ᵐ[μ] (logModule m ⁻¹' U).indicator g := by
    change P g = g ↔ _
    constructor
    · intro hg
      have he := (hP g).2.2
      rw [hg] at he
      exact hvol.ae_eq he
    · intro hg
      exact Lp.ext ((hP g).2.2.trans (hμ.ae_eq hg.symm))
  have hc : IsClosed (K : Set (LineSobolev μ (logModule m) b N)) := isClosed_eq P.continuous continuous_id
  have hs : {g : LineSobolev μ (logModule m) b N | (g : G → ℂ) =ᵐ[μ] (logModule m ⁻¹' U).indicator g} = (K : Set _) :=
    Set.ext fun g ↦ by change _ ↔ g ∈ K; exact (hK g).symm
  change f ∈ (Submodule.span ℂ {g : LineSobolev μ (logModule m) b N |
    (g : G → ℂ) =ᵐ[μ] (logModule m ⁻¹' U).indicator g}).topologicalClosure ↔ _
  rw [hs, Submodule.span_eq, hc.submodule_topologicalClosure_eq]
  exact hK f

/-- Splitting at zero gives complementary cutoff coordinates on a group support summand. -/
private theorem modulatedLineSobolev_cutoff_split (hm : IsModulation m) (hms : Surjective m) (b : ℝ) (N : ℕ) {l : ℝ} (hl : l < 0) :
    let μ := canonicalModulatedHaar m hm
    let r := logModule m
    let W := lineSobolevSupported μ r b N
    ∃ p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0), ∀ u,
      ((p u).1.val : G → ℂ) =ᵐ[μ] (r ⁻¹' Ico l 0).indicator (u.val : G → ℂ) ∧
      ((p u).2.val : G → ℂ) =ᵐ[μ] (r ⁻¹' Ici 0).indicator (u.val : G → ℂ) := by
  intro μ r W
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N (r x))
  have hr := (sobolev_log_proper m hm).continuous.measurable
  have hzero : ∀ᵐ x ∂μ, r x ≠ 0 :=
    (sobolev_log_preserving m hm hms).quasiMeasurePreserving.ae (volume.ae_ne (0 : ℝ))
  have hμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hvol : μ ≪ ν :=
    withDensity_absolutelyContinuous' ((continuous_lineSobolevDensity b N).measurable.comp hr).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N (r x))).ne')
  have project {V U : Set ℝ} (hV : MeasurableSet V) (hU : MeasurableSet U) (hsub : V ⊆ U) :
      ∃ P : W (Ici l) →L[ℂ] W U,
        ∀ u, ((P u).val : G → ℂ) =ᵐ[μ] (r ⁻¹' V).indicator (u.val : G → ℂ) := by
    obtain ⟨P, -, hP⟩ := hardySobolevCutoff_spec (μ := ν) (hr hV)
    have hs (u : W (Ici l)) : P u.val ∈ W U := by
      apply (mem_modulatedLineSobolevSupported m μ hr b N hU _).2
      filter_upwards [hvol.ae_eq (hP u.val).2.2] with x hx
      by_cases h : r x ∈ U
      · rw [indicator_of_mem (show x ∈ r ⁻¹' U from h)]
      · have hU' : x ∉ r ⁻¹' U := h
        have hV' : x ∉ r ⁻¹' V := fun hg ↦ h (hsub hg)
        rw [indicator_of_notMem hU', hx, indicator_of_notMem hV']
    exact ⟨(P.comp (W (Ici l)).subtypeL).codRestrict (W U) hs,
      fun u ↦ hvol.ae_eq (hP u.val).2.2⟩
  obtain ⟨A, hA⟩ := project (V := Ico l 0) (U := Icc l 0)
    measurableSet_Ico measurableSet_Icc Ico_subset_Icc_self
  obtain ⟨B, hB⟩ := project measurableSet_Ici measurableSet_Ici (Subset.rfl : Ici (0 : ℝ) ⊆ Ici 0)
  let D := A.prod B
  have hsplit (u : W (Ici l)) : (A u).val + (B u).val = u.val := by
    apply Lp.ext
    apply hμ.ae_eq
    filter_upwards [hA u, hB u, hvol.ae_eq (Lp.coeFn_add (A u).val (B u).val),
      (mem_modulatedLineSobolevSupported m μ hr b N measurableSet_Ici u.val).1 u.property] with x h₁ h₂ h₃ h₄
    rw [h₃, Pi.add_apply, h₁, h₂]
    by_cases hx : 0 ≤ r x
    · have hn : r x ∉ Ico l 0 := fun h ↦ (not_lt_of_ge hx) h.2
      rw [indicator_of_notMem (show x ∉ r ⁻¹' Ico l 0 from hn),
        indicator_of_mem (show x ∈ r ⁻¹' Ici 0 from hx), zero_add]
    · have hn : r x ∉ Ici (0 : ℝ) := hx
      rw [indicator_of_notMem (show x ∉ r ⁻¹' Ici 0 from hn), add_zero, h₄]
      by_cases h : l ≤ r x
      · have h' : r x ∈ Ico l 0 := ⟨h, lt_of_not_ge hx⟩
        rw [indicator_of_mem (show x ∈ r ⁻¹' Ico l 0 from h'),
          indicator_of_mem (show x ∈ r ⁻¹' Ici l from h)]
      · have hn' : r x ∉ Ico l 0 := fun h' ↦ h h'.1
        rw [indicator_of_notMem (show x ∉ r ⁻¹' Ico l 0 from hn'),
          indicator_of_notMem (show x ∉ r ⁻¹' Ici l from h)]
  have hinj : Injective D := by
    intro u v h
    change (A u, B u) = (A v, B v) at h
    apply Subtype.ext
    rw [← hsplit u, ← hsplit v, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have hsur : Surjective D := by
    rintro ⟨f, g⟩
    have hf := (mem_modulatedLineSobolevSupported m μ hr b N measurableSet_Icc _).1 f.property
    have hg := (mem_modulatedLineSobolevSupported m μ hr b N measurableSet_Ici _).1 g.property
    have hsu : f.val + g.val ∈ W (Ici l) := by
      apply (mem_modulatedLineSobolevSupported m μ hr b N measurableSet_Ici _).2
      filter_upwards [hf, hg, hvol.ae_eq (Lp.coeFn_add f.val g.val)] with x h₁ h₂ h₃
      by_cases hx : l ≤ r x
      · rw [indicator_of_mem (show x ∈ r ⁻¹' Ici l from hx)]
      · have hL' : r x ∉ Icc l 0 := fun h ↦ hx h.1
        have hR' : r x ∉ Ici (0 : ℝ) := fun h ↦ hx (hl.le.trans h)
        rw [indicator_of_notMem (show x ∉ r ⁻¹' Ici l from hx), h₃, Pi.add_apply, h₁, h₂,
          indicator_of_notMem (show x ∉ r ⁻¹' Icc l 0 from hL'),
          indicator_of_notMem (show x ∉ r ⁻¹' Ici 0 from hR'), add_zero]
    let u : W (Ici l) := ⟨f.val + g.val, hsu⟩
    refine ⟨u, Prod.ext (Subtype.ext (Lp.ext (hμ.ae_eq ?_))) (Subtype.ext (Lp.ext (hμ.ae_eq ?_)))⟩
    · filter_upwards [hA u, hf, hg, hvol.ae_eq (Lp.coeFn_add f.val g.val), hzero]
        with x h₁ h₂ h₃ h₄ h₀
      change (A u).val x = f.val x
      rw [h₁]
      by_cases hx : r x ∈ Ico l 0
      · have hn : r x ∉ Ici (0 : ℝ) := fun h ↦ hx.2.not_ge h
        rw [indicator_of_mem (show x ∈ r ⁻¹' Ico l 0 from hx),
          show u.val x = f.val x + g.val x from h₄,
          h₃, indicator_of_notMem (show x ∉ r ⁻¹' Ici 0 from hn), add_zero]
      · have hn : r x ∉ Icc l 0 := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 h₀⟩
        rw [indicator_of_notMem (show x ∉ r ⁻¹' Ico l 0 from hx),
          h₂, indicator_of_notMem (show x ∉ r ⁻¹' Icc l 0 from hn)]
    · filter_upwards [hB u, hf, hvol.ae_eq (Lp.coeFn_add f.val g.val), hzero, hg]
        with x h₁ h₂ h₃ h₀ h₄
      change (B u).val x = g.val x
      rw [h₁]
      by_cases hx : r x ∈ Ici (0 : ℝ)
      · have hn : r x ∉ Icc l 0 := fun h ↦ h₀ (le_antisymm h.2 hx)
        rw [indicator_of_mem (show x ∈ r ⁻¹' Ici 0 from hx),
          show u.val x = f.val x + g.val x from h₃,
          h₂, indicator_of_notMem (show x ∉ r ⁻¹' Icc l 0 from hn), zero_add]
      · have hn : x ∉ r ⁻¹' Ici 0 := hx
        rw [indicator_of_notMem hn, h₄, indicator_of_notMem hn]
  let p := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  exact ⟨p, fun u ↦ ⟨hA u, hB u⟩⟩

/-- A closed linear condition on a Hilbert tensor product can be checked on elementary tensors. -/
private theorem mem_of_completion_tmul {U V D F : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : D ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V))
    (L : D →L[ℂ] F) (H : Submodule ℂ F) (hH : IsClosed (H : Set F))
    (h : ∀ (f : U) (g : V), L (P.symm ↑(f ⊗ₜ[ℂ] g)) ∈ H) (u : D) :
    L u ∈ H := by
  rw [← P.symm_apply_apply u]
  apply UniformSpace.Completion.denseRange_coe.induction_on
    (p := fun t ↦ L (P.symm t) ∈ H) (P u) (hH.preimage (L.continuous.comp P.symm.continuous))
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul f g => exact h f g
  | add t v ht hv => simpa only [UniformSpace.Completion.coe_add, map_add] using H.add_mem ht hv

/-- Complementary radial truncation restricts the split tensor isometry to the stated
closed tensor subspace. -/
private theorem restrict_tensor_support {U V D E F : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : D ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V)) (A : V ≃ₗᵢ[ℂ] E)
    (S : U ≃ₗᵢ[ℂ] F) (M : D ≃ₗᵢ[ℂ] UniformSpace.Completion (E ⊗[ℂ] F))
    (W : Submodule ℂ D) (L : Submodule ℂ U) (R : Submodule ℂ F)
    (s : L ≃ₗᵢ[ℂ] R) (hs : ∀ f : L, (s f).val = S f.val)
    (C : D →L[ℂ] D) (J : U →L[ℂ] U)
    (hW : IsClosed (W : Set D)) (hC : ∀ u, C u = u ↔ u ∈ W)
    (hJ : ∀ f, J f = f ↔ f ∈ L) (hJL : ∀ f, J f ∈ L)
    (hprod : ∀ (f : U) (g : V), C (P.symm ↑(f ⊗ₜ[ℂ] g)) = P.symm ↑(J f ⊗ₜ[ℂ] g))
    (hM : ∀ (f : U) (g : V), M (P.symm ↑(f ⊗ₜ[ℂ] g)) = ↑(A g ⊗ₜ[ℂ] S f)) :
    ∃ T : W ≃ₗᵢ[ℂ] hardySobolevLineTensorSupport E R, ∀ u, (T u).val = M u.val := by
  let H := hardySobolevLineTensorSupport E R
  have hit (f : U) (g : V) : M (C (P.symm ↑(f ⊗ₜ[ℂ] g))) ∈ H := by
    rw [hprod, hM]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A g, s ⟨J f, hJL f⟩, ?_⟩)
    rw [hs]
  have hAll (u : D) : M (C u) ∈ H :=
    mem_of_completion_tmul P (M.toContinuousLinearEquiv.toContinuousLinearMap.comp C) H
      (Submodule.isClosed_topologicalClosure _) hit u
  let K := W.map M.toLinearMap
  have hK : IsClosed (K : Set (UniformSpace.Completion (E ⊗[ℂ] F))) :=
    M.toContinuousLinearEquiv.toHomeomorph.isClosedMap (W : Set D) hW
  have heq : K = H := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact (hC u).2 hu ▸ hAll u
    · apply Submodule.topologicalClosure_minimal _ _ hK
      apply Submodule.span_le.mpr
      rintro _ ⟨w, v, rfl⟩
      let f := (s.symm v).val
      let g := A.symm w
      have hf : J f = f := (hJ f).2 (s.symm v).property
      have hv : S f = v.val := by rw [← hs (s.symm v), s.apply_symm_apply]
      let u := P.symm ↑(f ⊗ₜ[ℂ] g)
      have hfix : C u = u := by
        change C (P.symm ↑(f ⊗ₜ[ℂ] g)) = u
        rw [hprod, hf]
      refine ⟨u, (hC u).1 hfix, ?_⟩
      change M u = _
      rw [hM, hv, A.apply_symm_apply]
  exact ⟨(M.submoduleMap W).trans (LinearIsometryEquiv.ofEq _ _ heq), fun _ ↦ rfl⟩

/-- The group Mellin map carries the radial support summand to the closed span of the
corresponding elementary tensors. -/
private theorem modulatedLineSobolev_mellin_supported (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [mK : MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (a b : ℝ) (ha : 1 < a) (N : ℕ) {U : Set ℝ} (hU : MeasurableSet U)
    (hbd : U ≤ᵐ[volume] interior U) :
    let μ := canonicalModulatedHaar m hm
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker))
    let W := lineSobolevSupported μ (logModule m) b N U
    let H := hardySobolevLineTensorSupport E (hardySobolevLineSupported b N U)
    let M₀ := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose
    ∃ T : W ≃ₗᵢ[ℂ] H, ∀ u, (T u).val = M₀ u.val := by
  have hmK : mK = Subtype.instMeasurableSpace := by
    apply Eq.trans (BorelSpace.measurable_eq (α := Ker))
    let : MeasurableSpace Ker := Subtype.instMeasurableSpace
    exact (BorelSpace.measurable_eq (α := Ker)).symm
  subst mK
  intro μ E W H M₀
  let D := LineSobolev μ (logModule m) b N
  let V := Lp ℂ 2 μ₁
  let S := (scalarLineSobolev_mellin b N).choose
  have hs := scalarLineSobolev_mellin_supported b N hU hbd
  let s := hs.choose
  have hs' := hs.choose_spec
  have hAP := modulatedLineSobolev_mellin_product m hm τ hτ μ₁ hμ₁ a b ha N
  let A := hAP.choose
  let P : D ≃ₗᵢ[ℂ] UniformSpace.Completion (ScalarLineSobolev b N ⊗[ℂ] V) := hAP.choose_spec.choose
  have hP := hAP.choose_spec.choose_spec.2
  let η := volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x)
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N (logModule m x))
  have hr := (sobolev_log_proper m hm).continuous.measurable
  have hμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hbase : μ ≪ ν := withDensity_absolutelyContinuous'
    ((continuous_lineSobolevDensity b N).measurable.comp hr).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N (logModule m x))).ne')
  have hvol : volume ≪ η := withDensity_absolutelyContinuous'
    (continuous_lineSobolevDensity b N).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N x)).ne')
  have hCex := hardySobolevCutoff_spec (μ := ν) (hr hU)
  let C : D →L[ℂ] D := hCex.choose
  have hC := hCex.choose_spec.2
  have hJex := hardySobolevCutoff_spec (μ := η) hU
  let J : ScalarLineSobolev b N →L[ℂ] ScalarLineSobolev b N := hJex.choose
  have hJ := hJex.choose_spec.2
  let : CompactSpace Ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let e := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  have he : MeasurePreserving e (μ₁.prod positiveRealHaar) μ :=
    ⟨e.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁).symm⟩
  have hlog (p : Ker × ℝ≥0ˣ) : logModule m (e p) = Real.log (p.2.val : ℝ) := by
    change Real.log ((m ((p.1 : G) * τ p.2)).val : ℝ) = _
    rw [map_mul, show m (p.1 : G) = 1 from p.1.property, one_mul, hτ]
  have hJmem (f : ScalarLineSobolev b N) : J f ∈ lineSobolevSupported volume id b N U := by
    apply (mem_scalarLineSobolevSupported b N hU _).2
    have hf : J (J f) = J f := (hJ f).1
    have he : (J (J f) : ℝ → ℂ) =ᵐ[η] U.indicator (J f : ℝ → ℂ) := (hJ (J f)).2.2
    rw [hf] at he
    exact hvol.ae_eq he
  have hprod (f : ScalarLineSobolev b N) (g : V) :
      C (P.symm ↑(f ⊗ₜ[ℂ] g)) = P.symm ↑(J f ⊗ₜ[ℂ] g) := by
    let u := P.symm ↑(f ⊗ₜ[ℂ] g)
    let v := P.symm ↑(J f ⊗ₜ[ℂ] g)
    have heq : (fun p ↦ C u (e p)) =ᵐ[μ₁.prod positiveRealHaar] fun p ↦ v (e p) := by
      filter_upwards [he.quasiMeasurePreserving.ae (hbase.ae_eq (hC u).2.2),
        (hP f g).1, (hP (J f) g).1,
        (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae
          (sobolevLog_ae (hvol.ae_eq (hJ f).2.2))] with p h₁ h₂ h₃ h₄
      change C u (e p) = v (e p)
      change u (e p) = _ at h₂
      change v (e p) = _ at h₃
      change J f (Real.log (p.2.val : ℝ)) = _ at h₄
      rw [h₁, h₃, h₄]
      by_cases hp : logModule m (e p) ∈ U
      · have hp' : Real.log (p.2.val : ℝ) ∈ U := hlog p ▸ hp
        rw [indicator_of_mem (show e p ∈ _ from hp), indicator_of_mem hp', h₂]
      · have hp' : Real.log (p.2.val : ℝ) ∉ U := hlog p ▸ hp
        rw [indicator_of_notMem (show e p ∉ _ from hp), indicator_of_notMem hp', zero_mul]
    apply Lp.ext
    apply hμ.ae_eq
    change (C u : G → ℂ) =ᵐ[μ] (v : G → ℂ)
    filter_upwards [(he.symm e).quasiMeasurePreserving.ae heq] with x hx
    change C u (e (e.symm x)) = v (e (e.symm x)) at hx
    simpa only [e.apply_symm_apply] using hx
  have hCfix (u : D) : C u = u ↔ u ∈ W := by
    rw [mem_modulatedLineSobolevSupported m μ hr b N hU u]
    constructor
    · intro h
      have he : (C u : G → ℂ) =ᵐ[ν] (logModule m ⁻¹' U).indicator (u : G → ℂ) := (hC u).2.2
      rw [h] at he
      exact hbase.ae_eq he
    · intro hu
      exact Lp.ext ((hC u).2.2.trans (hμ.ae_eq hu.symm))
  have hJfix (f : ScalarLineSobolev b N) : J f = f ↔
      f ∈ lineSobolevSupported volume id b N U := by
    refine ⟨fun h ↦ h ▸ hJmem f, fun hf ↦ Lp.ext ?_⟩
    exact (hJ f).2.2.trans ((withDensity_absolutelyContinuous volume _).ae_eq
      (((mem_scalarLineSobolevSupported b N hU f).1 hf).symm))
  exact restrict_tensor_support P A S M₀ W _ _ s hs' C J
    (Submodule.isClosed_topologicalClosure _) hCfix hJfix hJmem hprod (fun f g ↦ (hP f g).2)

/-- Paper: Theorem 10.2.1.5(3), p. 560. The two support projections split each
row. The three vertical isometries restrict the full Mellin isometry and commute with
these splittings. The left summand is the Paley–Wiener space and the right is the
left-half-plane Hardy space in boundary coordinates. -/
theorem modulatedLineSobolev_cutoff_diagram (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) [MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1) (a b : ℝ) (ha : 1 < a) (N : ℕ) :
    let l := -Real.log a
    let μ := canonicalModulatedHaar m hm
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker))
    let W := lineSobolevSupported μ (logModule m) b N
    let H := fun (U : Set ℝ) ↦ hardySobolevLineTensorSupport E (hardySobolevLineSupported b N U)
    let M₀ := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose
    ∃ (L : W (Icc l 0) ≃ₗᵢ[ℂ] H (Icc l 0)) (M : W (Ici l) ≃ₗᵢ[ℂ] H (Ici l))
      (R : W (Ici 0) ≃ₗᵢ[ℂ] H (Ici 0)) (p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0))
      (q : H (Ici l) ≃L[ℂ] H (Icc l 0) × H (Ici 0)),
      (∀ u, (L u).val = M₀ u.val) ∧ (∀ u, (M u).val = M₀ u.val) ∧
      (∀ u, (R u).val = M₀ u.val) ∧ ∀ u, q (M u) = (L (p u).1, R (p u).2) ∧
        ((p u).1.val : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ico l 0).indicator (u.val : G → ℂ) ∧
        ((p u).2.val : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ici 0).indicator (u.val : G → ℂ) := by
  intro l μ E W H M₀
  have hl : l < 0 := neg_neg_of_pos (Real.log_pos ha)
  have hleft := modulatedLineSobolev_mellin_supported m hm τ hτ μ₁ hμ₁ a b ha N measurableSet_Icc
    (ae_Icc_le_interior l 0)
  have hmid := modulatedLineSobolev_mellin_supported m hm τ hτ μ₁ hμ₁ a b ha N measurableSet_Ici
    (ae_Ici_le_interior l)
  have hright := modulatedLineSobolev_mellin_supported m hm τ hτ μ₁ hμ₁ a b ha N measurableSet_Ici
    (ae_Ici_le_interior 0)
  let L : W (Icc l 0) ≃ₗᵢ[ℂ] H (Icc l 0) := hleft.choose
  let M : W (Ici l) ≃ₗᵢ[ℂ] H (Ici l) := hmid.choose
  let R : W (Ici 0) ≃ₗᵢ[ℂ] H (Ici 0) := hright.choose
  have hsplit := modulatedLineSobolev_cutoff_split m hm hτ.surjective b N hl
  let p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0) := hsplit.choose
  have htransport := exists_transported_cutoff_split L M R p
  let q : H (Ici l) ≃L[ℂ] H (Icc l 0) × H (Ici 0) := htransport.choose
  exact ⟨L, M, R, p, q, hleft.choose_spec, hmid.choose_spec, hright.choose_spec,
    fun u ↦ ⟨htransport.choose_spec u, hsplit.choose_spec u⟩⟩

/-- The scalar line space has a nonzero vector. -/
private theorem scalarLineHardySobolev_exists_ne_zero (b : ℝ) (N : ℕ) :
    ∃ v : ScalarLineHardySobolev b N, v ≠ 0 := by
  let η := (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x)
  let : IsLocallyFiniteMeasure η :=
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_lineSobolevDensity b N)
  have hvol : volume ≪ η :=
    withDensity_absolutelyContinuous' (continuous_lineSobolevDensity b N).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lineSobolevDensity_pos b N x)).ne')
  let s := Icc (0 : ℝ) 1
  have hfin : η s < ∞ := isCompact_Icc.measure_lt_top
  have hpos : η s ≠ 0 := fun h ↦ by
    have hv := hvol h
    simp [s] at hv
  let x : ScalarLineSobolev b N := indicatorConstLp 2 measurableSet_Icc hfin.ne (1 : ℂ)
  have hx : x ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖indicatorConstLp 2 (μ := η) measurableSet_Icc hfin.ne (1 : ℂ)‖
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos hfin.ne) _
  let S := (scalarLineSobolev_mellin b N).choose
  exact ⟨S x, fun h ↦ hx (S.injective (h.trans (map_zero S).symm))⟩

/-- Evaluation at a point in counting-measure L² has norm one after tensoring. -/
private theorem countingTensor_coefficient {κ H : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : κ) (hH : ∃ v : H, v ≠ 0) :
    let E := Lp ℂ 2 (Measure.count : Measure κ)
    ∃ C : UniformSpace.Completion (E ⊗[ℂ] H) →L[ℂ] H,
      ‖C‖ = 1 ∧ ∀ (w : E) (v : H), C ↑(w ⊗ₜ[ℂ] v) = w ω • v := by
  intro E
  let η : Measure (κ) := Measure.count
  let d : E := indicatorConstLp 2 (μ := η) (measurableSet_singleton ω)
    (by rw [Measure.count_singleton]; exact ENNReal.one_ne_top) (1 : ℂ)
  have hd (χ : κ) : d χ = ({ω} : Set (κ)).indicator (fun _ ↦ 1) χ :=
    Measure.ae_count_iff.mp indicatorConstLp_coeFn χ
  have hdω : d ω = 1 := (hd ω).trans (indicator_of_mem (mem_singleton ω) _)
  have hdn : ‖d‖ = 1 := by
    dsimp only [d]
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, η]
  let L := innerSL ℂ d
  have hL (w : E) : L w = w ω := by
    rw [innerSL_apply_apply, L2.inner_def]
    calc
      _ = ∫ χ, ({ω} : Set (κ)).indicator (⇑w) χ ∂η := by
        apply integral_congr_ae (ae_of_all _ fun χ ↦ ?_)
        change inner ℂ (d χ) (w χ) = _
        by_cases hχ : χ ∈ ({ω} : Set (κ))
        · rw [hd, indicator_of_mem hχ, indicator_of_mem hχ]
          simp [RCLike.inner_apply]
        · rw [hd, indicator_of_notMem hχ, indicator_of_notMem hχ, inner_zero_left]
      _ = w ω := by
        rw [integral_indicator (measurableSet_singleton ω), integral_singleton]
        simp [Measure.real, η]
  let A : E ⊗[ℂ] H →L[ℂ] H :=
    (TensorProduct.lidIsometry ℂ H).toContinuousLinearEquiv.toContinuousLinearMap.comp (L.rTensor H)
  let B := A.fromCompletion
  have hB (w : E) (v : H) : B ↑(w ⊗ₜ[ℂ] v) = w ω • v := by
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    simp [A, hL]
  have hA : ‖A‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    refine mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one |>.trans_eq (one_mul 1)
    · exact LinearIsometry.norm_toContinuousLinearMap_le _
    · exact (ContinuousLinearMap.norm_rTensor_le _ _).trans_eq ((innerSL_apply_norm ℂ d).trans hdn)
  have hupper : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    apply UniformSpace.Completion.denseRange_coe.induction_on
      (p := fun x ↦ ‖B x‖ ≤ 1 * ‖x‖) x (isClosed_le B.continuous.norm (continuous_const.mul continuous_norm))
    intro v
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact A.le_of_opNorm_le hA v
  refine ⟨B, le_antisymm hupper ?_, hB⟩
  obtain ⟨v, hv⟩ := hH
  have h := B.le_opNorm (↑(d ⊗ₜ[ℂ] v))
  rw [hB, hdω, one_smul, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul, hdn, one_mul] at h
  exact (le_of_mul_le_mul_right (le_trans (le_of_eq (one_mul ‖v‖)) h) (norm_pos_iff.mpr hv))

/-- Paper: Theorem 10.2.1.5(2), p. 560. Projection onto a character coordinate
of the counting-measure Hilbert tensor evaluates its first factor at that character. -/
theorem modulatedLineSobolev_mellin_isotype
    (b : ℝ) (N : ℕ) (ω : PontryaginDual Ker) :
    let H := ScalarLineHardySobolev b N
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual Ker))
    ∃ coefficient : UniformSpace.Completion (E ⊗[ℂ] H) →L[ℂ] H,
      ‖coefficient‖ = 1 ∧ ∀ (w : E) (v : H), coefficient ↑(w ⊗ₜ[ℂ] v) = w ω • v := by
  intro H E
  let : BorelSpace (PontryaginDual Ker) := ⟨rfl⟩
  exact countingTensor_coefficient ω (scalarLineHardySobolev_exists_ne_zero b N)


/-- The split phase is a continuous unitary character of the full group. -/
private theorem exists_sobolevSplitCharacter (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    (ω : PontryaginDual Ker) :
    ∃ χ : PontryaginDual G, ∀ g, (χ g : ℂ) = sobolevSplitPhase m τ hτ ω g := by
  let π : G →ₜ* Ker :=
    { toFun := fun g ↦ ⟨g / τ (m g), by change m (g / τ (m g)) = 1; simp [hτ _]⟩
      map_one' := Subtype.ext (by change (1 : G) / τ (m 1) = 1; simp)
      map_mul' := fun g h ↦ Subtype.ext (by
        change (g * h) / τ (m (g * h)) = (g / τ (m g)) * (h / τ (m h))
        rw [map_mul, map_mul, div_mul_div_comm])
      continuous_toFun := by
        have h : Continuous (fun g : G ↦ g / τ (m g)) :=
          continuous_id.div' (τ.continuous.comp m.continuous)
        exact h.subtype_mk (fun g ↦ by change m (g / τ (m g)) = 1; simp [hτ _]) }
  exact ⟨ω.comp π, fun _ ↦ rfl⟩

/-- Continuous linear functionals on the split Hilbert completion are determined
by elementary tensors. -/
private theorem eq_of_completion_tmul {U V D : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (P : D ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V))
    (L R : D →L[ℂ] ℂ) (h : ∀ (f : U) (g : V), L (P.symm ↑(f ⊗ₜ[ℂ] g)) = R (P.symm ↑(f ⊗ₜ[ℂ] g))) :
    L = R := by
  apply ContinuousLinearMap.ext
  intro u
  have hc : IsClosed ((⊥ : Submodule ℂ ℂ) : Set ℂ) := by
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  have he := mem_of_completion_tmul P (L - R) (⊥ : Submodule ℂ ℂ) hc
    (fun f g ↦ by simpa only [sub_apply, Submodule.mem_bot, sub_eq_zero] using h f g) u
  simpa only [sub_apply, Submodule.mem_bot, sub_eq_zero] using he

/-- On an elementary tensor the group pairing factors into the compact character
coefficient and the scalar pairing. -/
private theorem sobolevSplit_integral_product (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) [mK : MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual Ker) (u : G → ℂ) (f w : ℝ → ℂ) (g : Ker → ℂ)
    (hswap : (fun p : Ker × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
      fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) :
    (∫ x, u x * (w (logModule m x) * sobolevSplitPhase m τ hτ ω x) ∂canonicalModulatedHaar m hm) =
      (∫ p, g p * (ω p : ℂ) ∂μ₁) * ∫ x : ℝ, f x * w x := by
  have hmK : mK = Subtype.instMeasurableSpace := by
    apply Eq.trans (BorelSpace.measurable_eq (α := Ker))
    let : MeasurableSpace Ker := Subtype.instMeasurableSpace
    exact (BorelSpace.measurable_eq (α := Ker)).symm
  subst mK
  let μ := canonicalModulatedHaar m hm
  let W (x : G) := w (logModule m x) * sobolevSplitPhase m τ hτ ω x
  change (∫ x, u x * W x ∂μ) = _
  let : CompactSpace Ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let e := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  have he : MeasurePreserving e (μ₁.prod positiveRealHaar) μ :=
    ⟨e.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁).symm⟩
  have hlog (p : Ker × ℝ≥0ˣ) : logModule m (e p) = Real.log (p.2.val : ℝ) := by
    change Real.log ((m ((p.1 : G) * τ p.2)).val : ℝ) = _
    rw [map_mul, show m (p.1 : G) = 1 from p.1.property, one_mul, hτ]
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let K (p : Ker) : ℂ := g p * (ω p : Circle)
  let B (t : ℝ≥0ˣ) : ℂ := f (Real.log (t.val : ℝ)) * w (Real.log (t.val : ℝ))
  have hB : (∫ t, B t ∂positiveRealHaar) = ∫ x : ℝ, f x * w x := by
    have h := sobolevLogEquiv_preserving.integral_comp
      sobolevLogEquiv.toMeasurableEquiv.measurableEmbedding B
    refine h.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    change f (Real.log ((sobolevLogEquiv x).val : ℝ)) * w (Real.log ((sobolevLogEquiv x).val : ℝ)) = _
    rw [sobolevLogEquiv_log]
  rw [← he.integral_comp' (fun x ↦ u x * W x)]
  calc
    _ = ∫ p : Ker × ℝ≥0ˣ, K p.1 * B p.2 ∂(μ₁.prod positiveRealHaar) := by
      apply integral_congr_ae
      filter_upwards [hswap] with p h
      change u (e p) = _ at h
      have hp : sobolevSplitPhase m τ hτ ω (e p) = (ω p.1 : Circle) :=
        sobolevSplitPhase_apply m τ hτ ω _ _
      change u (e p) * (w (logModule m (e p)) * sobolevSplitPhase m τ hτ ω (e p)) =
        (g p.1 * (ω p.1 : ℂ)) * B p.2
      rw [h, hlog p, hp]
      dsimp only [B]
      ring
    _ = _ := (integral_prod_mul K B).trans (congrArg ((∫ p, K p ∂μ₁) * ·) hB)


/-- The pullback of a square-integrable radial kernel defines a continuous pairing. -/
private theorem modulatedLineSobolev_pairing_kernel (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) (ω : PontryaginDual Ker) (b : ℝ) (N : ℕ)
    (w : ℝ → ℂ) (hw : Measurable w)
    (hi : Integrable (fun x ↦ ‖w x‖ ^ 2 * (lineSobolevDensity b N x)⁻¹) volume) :
    let μ := canonicalModulatedHaar m hm
    ∃ L : LineSobolev μ (logModule m) b N →L[ℂ] ℂ,
      ∀ u, Integrable (fun g ↦ u g * (w (logModule m g) * sobolevSplitPhase m τ hτ ω g)) μ ∧
        L u = ∫ g, u g * (w (logModule m g) * sobolevSplitPhase m τ hτ ω g) ∂μ := by
  intro μ
  have hρ := (continuous_lineSobolevDensity b N).measurable
  have hp := lineSobolevDensity_pos b N
  have hr := (sobolev_log_proper m hm).continuous.measurable
  obtain ⟨χ, hχ⟩ := exists_sobolevSplitCharacter m τ hτ ω
  let v := sobolevSplitPhase m τ hτ ω
  have hv : Continuous v := (continuous_subtype_val.comp χ.continuous).congr hχ
  have h1 (g : G) : ‖v g‖ = 1 := (congrArg norm (hχ g)).symm.trans (Circle.norm_coe (χ g))
  let W (g : G) : ℂ := w (logModule m g) * v g
  have hW : Integrable (fun g ↦ ‖W g‖ ^ 2 * (lineSobolevDensity b N (logModule m g))⁻¹) μ := by
    apply ((sobolev_log_preserving m hm hτ.surjective).integrable_comp_of_integrable hi).congr
    filter_upwards with g
    change _ = ‖w (logModule m g) * v g‖ ^ 2 * _
    rw [norm_mul, h1, mul_one]
    rfl
  exact weightedL2_pairing μ (hρ.comp hr) (fun g ↦ hp _) (w := W)
    ((hw.comp hr).mul hv.measurable).aestronglyMeasurable hW

/-- The scalar coefficient pairing extends the factorization on elementary tensors. -/
private theorem pairing_through_tensor {U V D E H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : D ≃ₗᵢ[ℂ] UniformSpace.Completion (U ⊗[ℂ] V)) (A : V ≃ₗᵢ[ℂ] E) (S : U ≃ₗᵢ[ℂ] H)
    (Q : UniformSpace.Completion (E ⊗[ℂ] H) →L[ℂ] H)
    (M : D ≃ₗᵢ[ℂ] UniformSpace.Completion (E ⊗[ℂ] H))
    (L : D →L[ℂ] ℂ) (K : U →L[ℂ] ℂ) (c : E → ℂ)
    (hM : ∀ (f : U) (g : V), M (P.symm ↑(f ⊗ₜ[ℂ] g)) = ↑(A g ⊗ₜ[ℂ] S f))
    (hQ : ∀ (w : E) (v : H), Q ↑(w ⊗ₜ[ℂ] v) = c w • v)
    (hPair : ∀ (f : U) (g : V), L (P.symm ↑(f ⊗ₜ[ℂ] g)) = c (A g) * K f) (u : D) :
    L u = K (S.symm (Q (M u))) := by
  let R := S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Q.comp M.toContinuousLinearEquiv.toContinuousLinearMap)
  have he : L = K.comp R := by
    apply eq_of_completion_tmul P
    intro f g
    let v := P.symm ↑(f ⊗ₜ[ℂ] g)
    change L v = K (S.symm (Q (M v)))
    dsimp only [v]
    rw [hPair, hM, hQ, map_smul, S.symm_apply_apply, map_smul, smul_eq_mul]
  exact DFunLike.congr_fun he u

/-- Pairing a group vector with a radial kernel times the phase is the scalar pairing with
its character coordinate, before the scalar Mellin transform. -/
private theorem modulatedLineSobolev_coefficient_pairing (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) [mK : MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual Ker) (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (w : ℝ → ℂ) (hw : Measurable w)
    (hi : Integrable (fun x ↦ ‖w x‖ ^ 2 * (lineSobolevDensity b N x)⁻¹) volume) :
    let μ := canonicalModulatedHaar m hm
    let S := (scalarLineSobolev_mellin b N).choose
    let Q := (modulatedLineSobolev_mellin_isotype m b N ω).choose
    let M := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose
    ∀ u : LineSobolev μ (logModule m) b N,
      (∫ g, u g * (w (logModule m g) * sobolevSplitPhase m τ hτ ω g) ∂μ) =
        ∫ x : ℝ, S.symm (Q (M u)) x * w x := by
  intro μ S Q M
  let D := LineSobolev μ (logModule m) b N
  have hQ := (modulatedLineSobolev_mellin_isotype m b N ω).choose_spec.2
  have hAP := modulatedLineSobolev_mellin_product m hm τ hτ μ₁ hμ₁ a b ha N
  let A := hAP.choose
  let P : D ≃ₗᵢ[ℂ] UniformSpace.Completion (ScalarLineSobolev b N ⊗[ℂ] Lp ℂ 2 μ₁) :=
    hAP.choose_spec.choose
  have hA := hAP.choose_spec.choose_spec.1
  have hP := hAP.choose_spec.choose_spec.2
  have hLex := modulatedLineSobolev_pairing_kernel m hm τ hτ ω b N w hw hi
  let L : D →L[ℂ] ℂ := hLex.choose
  have hL := hLex.choose_spec
  have hρ := (continuous_lineSobolevDensity b N).measurable
  have hp := lineSobolevDensity_pos b N
  have hKex := weightedL2_pairing volume hρ hp hw.aestronglyMeasurable hi
  let K : ScalarLineSobolev b N →L[ℂ] ℂ := hKex.choose
  have hK := hKex.choose_spec
  have hPair (f : ScalarLineSobolev b N) (g : Lp ℂ 2 μ₁) :
      L (P.symm ↑(f ⊗ₜ[ℂ] g)) = A g ω * K f := by
    let u : D := P.symm ↑(f ⊗ₜ[ℂ] g)
    have hcoeff : A g ω = ∫ p, g p * (ω p : ℂ) ∂μ₁ := by
      rw [hA, lcaFourier]
      apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      change g p * star (((ω p)⁻¹ : Circle) : ℂ) = _
      simp only [Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
    have hsplit := sobolevSplit_integral_product m hm τ hτ μ₁ hμ₁ ω
      (u : G → ℂ) (f : ℝ → ℂ) w (g : Ker → ℂ) (hP f g).1
    exact (hL u).2.trans (hsplit.trans (congrArg₂ (· * ·) hcoeff.symm (hK f).2.symm))
  intro u
  have h := pairing_through_tensor P A S Q M L K (fun w ↦ w ω)
    (fun f g ↦ (hP f g).2) hQ hPair u
  exact ((hL u).2.symm.trans h).trans (hK (S.symm (Q (M u)))).2

/-- A radial exponential is a continuous moment kernel on a bounded interval and
on a lower-bounded interval strictly inside the left half-plane. -/
private theorem lineSobolev_cutoff_exp_kernel (b : ℝ) (N : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) (z : ℂ)
    (h : (∃ l, U ⊆ Icc l 0) ∨ (z.re < b ∧ ∃ l, U ⊆ Ici l)) :
    Integrable (fun x ↦ ‖U.indicator (fun x : ℝ ↦ Complex.exp (z * x)) x‖ ^ 2 *
      (lineSobolevDensity b N x)⁻¹) volume := by
  let F (x : ℝ) := ‖Complex.exp (z * (x : ℂ))‖ ^ 2 * (lineSobolevDensity b N x)⁻¹
  have hF : Continuous F := by
    apply Continuous.mul (by fun_prop)
    exact (continuous_lineSobolevDensity b N).inv₀ fun x ↦ (lineSobolevDensity_pos b N x).ne'
  have hI : IntegrableOn F U := by
    rcases h with ⟨l, hl⟩ | ⟨hz, l, hl⟩
    · exact (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set hl
    · apply IntegrableOn.mono_set _ hl
      have hE := integrableOn_exp_mul_Ioi (a := 2 * (z.re - b)) (by linarith) l
      rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
      refine hE.mono' hF.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      have hpos : 0 ≤ F x := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (lineSobolevDensity_pos b N x).le)
      rw [Real.norm_of_nonneg hpos]
      dsimp only [F]
      rw [Complex.norm_exp, show (z * (x : ℂ)).re = z.re * x from by simp, ← Real.exp_nat_mul]
      push_cast
      calc
        _ ≤ Real.exp (2 * (z.re * x)) * (Real.exp (2 * b * x))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) (exp_le_lineSobolevDensity b N x)) (by positivity)
        _ = _ := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  apply (hI.integrable_indicator hU).congr
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul]

/-- A group input supported above the cutoff has the same support in each scalar coordinate. -/
private theorem modulatedLineSobolev_coefficient_supported (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) [MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual Ker) (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (f : LineSobolev (canonicalModulatedHaar m hm) (logModule m) b N)
    (hf : (f : G → ℂ) =ᵐ[canonicalModulatedHaar m hm]
      (logModule m ⁻¹' Ici (-Real.log a)).indicator f) :
    let u := (scalarLineSobolev_mellin b N).choose.symm
      ((modulatedLineSobolev_mellin_isotype m b N ω).choose
        ((modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose f))
    (u : ℝ → ℂ) =ᵐ[volume] (Ici (-Real.log a)).indicator u := by
  let μ := canonicalModulatedHaar m hm
  let l := -Real.log a
  let r := logModule m
  let S := (scalarLineSobolev_mellin b N).choose
  let Q := (modulatedLineSobolev_mellin_isotype m b N ω).choose
  let M₀ := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose
  let u := S.symm (Q (M₀ f))
  have hr := (sobolev_log_proper m hm).continuous.measurable
  have hA := modulatedLineSobolev_mellin_supported m hm τ hτ μ₁ hμ₁ a b ha N
    measurableSet_Ici (ae_Ici_le_interior l)
  let A := hA.choose
  have hf' : f ∈ lineSobolevSupported μ r b N (Ici l) :=
    (mem_modulatedLineSobolevSupported m μ hr b N measurableSet_Ici f).2 hf
  have hQ := (modulatedLineSobolev_mellin_isotype m b N ω).choose_spec.2
  let L := hardySobolevLineSupported b N (Ici l)
  have hmap : hardySobolevLineTensorSupport _ L ≤ L.comap Q.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _
      ((Submodule.isClosed_topologicalClosure _).preimage Q.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨w, v, rfl⟩
    change Q ↑(w ⊗ₜ[ℂ] (v.val : ScalarLineHardySobolev b N)) ∈ L
    rw [hQ]
    exact L.smul_mem _ v.property
  have huL : Q (M₀ f) ∈ L := by
    have h : (A ⟨f, hf'⟩).val = M₀ f := hA.choose_spec _
    rw [← h]
    exact hmap (A ⟨f, hf'⟩).property
  have hS' := scalarLineSobolev_mellin_supported b N measurableSet_Ici (ae_Ici_le_interior l)
  have hSu : (hS'.choose.symm ⟨Q (M₀ f), huL⟩).val = u := by
    apply S.injective
    exact (hS'.choose_spec _).symm.trans
      ((congrArg Subtype.val (hS'.choose.apply_symm_apply ⟨Q (M₀ f), huL⟩)).trans
        (S.apply_symm_apply _).symm)
  exact (mem_scalarLineSobolevSupported b N measurableSet_Ici u).mp
      (hSu ▸ (hS'.choose.symm ⟨Q (M₀ f), huL⟩).property)


/-- Cutoff integrals agree with the cutoff integral of the scalar character coordinate. -/
private theorem modulatedLineSobolev_coefficient_setIntegral (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) [MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual Ker) (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (f : LineSobolev (canonicalModulatedHaar m hm) (logModule m) b N)
    {U : Set ℝ} (hU : MeasurableSet U) (z : ℂ)
    (hz : (∃ d, U ⊆ Icc d 0) ∨ (z.re < b ∧ ∃ d, U ⊆ Ici d)) :
    let μ := canonicalModulatedHaar m hm
    let u := (scalarLineSobolev_mellin b N).choose.symm
      ((modulatedLineSobolev_mellin_isotype m b N ω).choose
        ((modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose f))
    (∫ g in (logModule m) ⁻¹' U, f g * Complex.exp (z * logModule m g) *
      sobolevSplitPhase m τ hτ ω g ∂μ) = ∫ x in U, u x * Complex.exp (z * (x : ℂ)) := by
  intro μ u
  let r := logModule m
  have hr := (sobolev_log_proper m hm).continuous.measurable
  let w := U.indicator (fun x : ℝ ↦ Complex.exp (z * x))
  have hw : Measurable w := (show Continuous (fun x : ℝ ↦ Complex.exp (z * x)) by fun_prop).measurable.indicator hU
  have he := modulatedLineSobolev_coefficient_pairing m hm τ hτ μ₁ hμ₁ ω a b ha N w hw
    (lineSobolev_cutoff_exp_kernel b N hU z hz) f
  change (∫ g, f g * (w (r g) * sobolevSplitPhase m τ hτ ω g) ∂μ) = ∫ x, u x * w x at he
  change (∫ g in r ⁻¹' U, f g * Complex.exp (z * r g) * sobolevSplitPhase m τ hτ ω g ∂μ) = _
  rw [← integral_indicator (hr hU), ← integral_indicator hU]
  refine (integral_congr_ae ?_).trans (he.trans (integral_congr_ae ?_))
  · filter_upwards with g
    by_cases hm : g ∈ r ⁻¹' U
    · rw [indicator_of_mem hm, show w (r g) = _ from indicator_of_mem (show r g ∈ U from hm) _, mul_assoc]
    · rw [indicator_of_notMem hm, show w (r g) = 0 from indicator_of_notMem (show r g ∉ U from hm) _,
        zero_mul, mul_zero]
  · filter_upwards with x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, show w x = _ from indicator_of_mem hx _]
    · rw [indicator_of_notMem hx, show w x = 0 from indicator_of_notMem hx _, mul_zero]

/-- The scalar supported Mellin conclusions depend on the values on the open half-plane
and on the entire compact-support summand. -/
private theorem scalarLineSobolev_cutoff_decomposition_congr (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (u : ScalarLineSobolev b N) (hu : (u : ℝ → ℂ) =ᵐ[volume] (Ici (-Real.log a)).indicator u)
    (F H P : ℂ → ℂ)
    (hF : EqOn F (fun z ↦ ∫ x in (univ : Set ℝ), u x * Complex.exp (z * (x : ℂ)))
      (Complex.re ⁻¹' Iio b))
    (hH : EqOn H (fun z ↦ ∫ x in Ici (0 : ℝ), u x * Complex.exp (z * (x : ℂ)))
      (Complex.re ⁻¹' Iio b))
    (hP : P = (fun z ↦ ∫ x in Ico (-Real.log a) 0, u x * Complex.exp (z * (x : ℂ)))) :
    DifferentiableOn ℂ F (Complex.re ⁻¹' Iio b) ∧
      (∀ σ < b, ∀ k : ℕ, MemLp (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2 volume) ∧
      IsHalfPlaneHardySobolev (Iio b) N H ∧ Differentiable ℂ P ∧
      IsHalfPlaneHardySobolev (Ioi b) N P ∧ HasSobolevPaleyWienerGrowth a P ∧
      HasHardySobolevLineTrace b N (Iio b) F ((scalarLineSobolev_mellin b N).choose u) ∧
      ∀ z : ℂ, z.re < b → F z = H z + P z := by
  let D := Complex.re ⁻¹' Iio b
  have hD : IsOpen D := isOpen_Iio.preimage Complex.continuous_re
  have hh := scalarLineSobolev_cutoff_decomposition a b ha N u hu
  rcases hh with ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅, h₆, h₇, h₈, h₉⟩
  refine ⟨h₁.congr hF, ?_, ⟨h₃.congr hH, ?_⟩, hP.symm ▸ h₅, hP.symm ▸ h₆, hP.symm ▸ h₇, ?_, ?_⟩
  · intro σ hσ k
    refine (h₂ σ hσ k).ae_eq (ae_of_all _ fun y ↦ ?_)
    exact (hF.iteratedDeriv_of_isOpen hD k (by simpa using hσ)).symm
  · intro k hk
    obtain ⟨B, hB⟩ := h₄ k hk
    refine ⟨B, fun σ hσ ↦ ?_⟩
    have he : (fun y ↦ iteratedDeriv k H (verticalPoint σ y)) =
        (fun y ↦ iteratedDeriv k (fun z ↦ ∫ x in Ici (0 : ℝ), u x * Complex.exp (z * (x : ℂ))) (verticalPoint σ y)) :=
      funext fun _ ↦ hH.iteratedDeriv_of_isOpen hD k (by simpa using hσ)
    rw [he]
    exact hB σ hσ
  · exact hasHardySobolevLineTrace_congr isOpen_Iio hF h₈
  · intro z hz
    exact (hF hz).trans ((h₉ z hz).trans
      (congrArg₂ (· + ·) (hH hz).symm (congrFun hP z).symm))

/-- Paper: Corollary 10.2.1.6, p. 562. The boundary jet at each compact character is
the corresponding coefficient of the Mellin isometry applied to the input. The interior
representative has square-integrable derivatives on every line, and the radial truncations
give its Hardy and Paley–Wiener parts. -/
theorem modulatedLineSobolev_cutoff_decomposition (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) [MeasurableSpace Ker] [BorelSpace Ker]
    (μ₁ : Measure Ker) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual Ker) (a b : ℝ) (ha : 1 < a) (N : ℕ)
    (f : LineSobolev (canonicalModulatedHaar m hm) (logModule m) b N)
    (hf : (f : G → ℂ) =ᵐ[canonicalModulatedHaar m hm]
      ((logModule m) ⁻¹' Ici (-Real.log a)).indicator f) :
    let M := fun (U : Set ℝ) (z : ℂ) ↦ ∫ g in (logModule m) ⁻¹' U,
      f g * Complex.exp (z * (logModule m g : ℂ)) * sobolevSplitPhase m τ hτ ω g
        ∂(canonicalModulatedHaar m hm)
    let F := M univ
    let H := M (Ici 0)
    let P := M (Ico (-Real.log a) 0)
    DifferentiableOn ℂ F (Complex.re ⁻¹' Iio b) ∧
      (∀ σ < b, ∀ k : ℕ, MemLp (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2 volume) ∧
      IsHalfPlaneHardySobolev (Iio b) N H ∧ Differentiable ℂ P ∧
      IsHalfPlaneHardySobolev (Ioi b) N P ∧ HasSobolevPaleyWienerGrowth a P ∧
      HasHardySobolevLineTrace b N (Iio b) F
        ((modulatedLineSobolev_mellin_isotype m b N ω).choose
          ((modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose f)) ∧
      ∀ z : ℂ, z.re < b → F z = H z + P z := by
  intro M F H P
  let μ := canonicalModulatedHaar m hm
  let l := -Real.log a
  let r := logModule m
  let S := (scalarLineSobolev_mellin b N).choose
  let Q := (modulatedLineSobolev_mellin_isotype m b N ω).choose
  let M₀ := (modulatedLineSobolev_mellin m hm τ hτ μ₁ hμ₁ a b ha N).choose
  let u := S.symm (Q (M₀ f))
  have hr := (sobolev_log_proper m hm).continuous.measurable
  have hu : (u : ℝ → ℂ) =ᵐ[volume] (Ici l).indicator u :=
    modulatedLineSobolev_coefficient_supported m hm τ hτ μ₁ hμ₁ ω a b ha N f hf
  have hEq {U : Set ℝ} (hU : MeasurableSet U) (z : ℂ)
      (hz : (∃ d, U ⊆ Icc d 0) ∨ (z.re < b ∧ ∃ d, U ⊆ Ici d)) :
      M U z = ∫ x in U, u x * Complex.exp (z * (x : ℂ)) :=
    modulatedLineSobolev_coefficient_setIntegral m hm τ hτ μ₁ hμ₁ ω a b ha N f hU z hz
  let F₀ (z : ℂ) := ∫ x in (univ : Set ℝ), u x * Complex.exp (z * (x : ℂ))
  let H₀ (z : ℂ) := ∫ x in Ici (0 : ℝ), u x * Complex.exp (z * (x : ℂ))
  let P₀ (z : ℂ) := ∫ x in Ico l 0, u x * Complex.exp (z * (x : ℂ))
  let D := Complex.re ⁻¹' Iio b
  have hF : EqOn F F₀ D := by
    intro z hz
    have h₁ : F z = M (Ici l) z := by
      change (∫ g in r ⁻¹' (univ : Set ℝ), f g * Complex.exp (z * r g) *
        sobolevSplitPhase m τ hτ ω g ∂μ) =
        ∫ g in r ⁻¹' Ici l, f g * Complex.exp (z * r g) * sobolevSplitPhase m τ hτ ω g ∂μ
      rw [preimage_univ, setIntegral_univ, ← integral_indicator (hr measurableSet_Ici)]
      apply integral_congr_ae
      filter_upwards [hf] with g hg
      change f g * _ * _ = _
      by_cases hg' : g ∈ r ⁻¹' Ici l
      · rw [indicator_of_mem hg']
      · rw [indicator_of_notMem hg', hg, indicator_of_notMem hg', zero_mul, zero_mul]
    have h₂ : (∫ x in Ici l, u x * Complex.exp (z * (x : ℂ))) = F₀ z := by
      change (∫ x in Ici l, u x * Complex.exp (z * (x : ℂ))) =
        ∫ x in (univ : Set ℝ), u x * Complex.exp (z * (x : ℂ))
      rw [setIntegral_univ, ← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      by_cases hx' : x ∈ Ici l
      · rw [indicator_of_mem hx']
      · rw [indicator_of_notMem hx', hx, indicator_of_notMem hx', zero_mul]
    exact h₁.trans ((hEq measurableSet_Ici z (Or.inr ⟨hz, l, Subset.rfl⟩)).trans h₂)
  have hH : EqOn H H₀ D := fun z hz ↦
    hEq measurableSet_Ici z (Or.inr ⟨hz, 0, Subset.rfl⟩)
  have hP : P = P₀ := funext fun z ↦
    hEq measurableSet_Ico z (Or.inl ⟨l, Ico_subset_Icc_self⟩)
  have he : S u = Q (M₀ f) := S.apply_symm_apply _
  rw [← he]
  exact scalarLineSobolev_cutoff_decomposition_congr a b ha N u hu F H P hF hH hP

/-- Paper: Corollary 10.2.1.7, p. 562. Each quasi-character of abscissa below b
gives a continuous moment functional after the cutoff.

Deviation: The functional is extended to the full source by precomposing with the support
projection. The integral uses the canonical Haar measure and the intrinsic quasi-character.
In split coordinates this gives (10.2.1.25) with the radial exponent of that quasi-character.
A change of section changes the coordinates of the same quasi-character. -/
theorem modulatedLineSobolev_cutoff_eval (hm : IsModulation m) (_hms : Surjective m)
    (a b : ℝ) (_ha : 1 < a) (N k : ℕ) (z : ℂ) (_hz : z.re < b)
    (χ : QuasiCharacter G) (_hχ : ∀ g, ‖χ g‖ = 1) :
    let μ := canonicalModulatedHaar m hm
    let E := LineSobolev μ (logModule m) b N
    let U := (logModule m) ⁻¹' Ici (-Real.log a)
    let c := quasiCharacterNormTwist m.toMonoidHom m.continuous χ
    ∃! Λ : E →L[ℂ] ℂ,
      (∀ f : E, Integrable (fun g ↦ U.indicator (⇑f) g *
          (logModule m g : ℂ) ^ k * c z g) μ ∧
        Λ f = ∫ g, U.indicator (⇑f) g * (logModule m g : ℂ) ^ k * c z g ∂μ) ∧
      ∀ (f : ModulatedExponentialDecay m univ) (u : E),
        tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log a) →
        (u : G → ℂ) =ᵐ[μ] f.val →
        Λ u = iteratedDeriv k (fun w ↦ modulatedFourierMellin m univ hm μ f ⟨c w, mem_univ _⟩) z := by
  intro μ E U c
  have hμ : μ.IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  obtain ⟨Λ, hΛ⟩ := modulated_cutoff_moment_functional m hm μ
    (continuous_lineSobolevDensity b N).measurable (exp_le_lineSobolevDensity b N) _ha z _hz
    k χ _hχ
  refine ⟨Λ, ⟨hΛ, fun f u hsupp hu ↦ ?_⟩,
    fun Λ' hΛ' ↦ ContinuousLinearMap.ext fun f ↦ (hΛ'.1 f).2.trans (hΛ f).2.symm⟩
  have hind : (logModule m ⁻¹' Ici (-Real.log a)).indicator (⇑u) =ᵐ[μ] f.val := by
    filter_upwards [hu] with g hg
    by_cases hgU : g ∈ logModule m ⁻¹' Ici (-Real.log a)
    · rw [Set.indicator_of_mem hgU, hg]
    · rw [Set.indicator_of_notMem hgU]
      exact (image_eq_zero_of_notMem_tsupport fun h ↦ hgU (Ioi_subset_Ici_self
        (show logModule m g ∈ Ioi (-Real.log a) from hsupp h))).symm
  have hint : ∀ σ ∈ Ioo (z.re - 1) b, ∀ n : ℕ,
      Integrable (fun g ↦ f.val g * (logModule m g : ℂ) ^ n *
        quasiCharacterNormTwist m.toMonoidHom m.continuous χ (σ : ℂ) g) μ := fun σ hσ n ↦ by
    obtain ⟨_, hΛσ⟩ := modulated_cutoff_moment_functional m hm μ
      (continuous_lineSobolevDensity b N).measurable (exp_le_lineSobolevDensity b N) _ha
      (σ : ℂ) (by rw [Complex.ofReal_re]; exact hσ.2) n χ _hχ
    refine (hΛσ u).1.congr ?_
    filter_upwards [hind] with g hg
    exact congrArg (fun t : ℂ ↦ t * (logModule m g : ℂ) ^ n *
      quasiCharacterNormTwist m.toMonoidHom m.continuous χ (σ : ℂ) g) hg
  obtain ⟨_, _, hderiv⟩ := iteratedDeriv_normTwist_moment m μ χ hint k
    (show z.re ∈ Ioo (z.re - 1) b from ⟨by linarith, _hz⟩)
  refine ((hΛ u).2.trans (integral_congr_ae ?_)).trans hderiv.symm
  filter_upwards [hind] with g hg
  exact congrArg (fun t : ℂ ↦ t * (logModule m g : ℂ) ^ k *
    quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g) hg
/-- Paper: Corollary 10.2.1.7, p. 562. In each unitary chart the cutoff Mellin
integral of a completed line class is holomorphic and its derivatives are log moments.
Deviation: Apply the source cutoff as in `modulatedLineSobolev_cutoff_eval`. -/
theorem modulatedLineSobolev_cutoff_iteratedDeriv_mellin (hm : IsModulation m) (_hms : Surjective m)
    (a b : ℝ) (_ha : 1 < a) (N k : ℕ) (z : ℂ) (_hz : z.re < b)
    (χ : QuasiCharacter G) (_hχ : ∀ g, ‖χ g‖ = 1)
    (f : LineSobolev (canonicalModulatedHaar m hm) (logModule m) b N) :
    let μ := canonicalModulatedHaar m hm
    let u := ((logModule m) ⁻¹' Ici (-Real.log a)).indicator (f : G → ℂ)
    let c := quasiCharacterNormTwist m.toMonoidHom m.continuous χ
    let M := fun w : ℂ ↦ ∫ g, u g * c w g ∂μ
    AnalyticAt ℂ M z ∧ iteratedDeriv k M z =
      ∫ g, u g * (logModule m g : ℂ) ^ k * c z g ∂μ := by
  intro μ u c M
  have hμ : μ.IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hint : ∀ σ ∈ Ioo (z.re - 1) b, ∀ n : ℕ,
      Integrable (fun g ↦ u g * (logModule m g : ℂ) ^ n *
        quasiCharacterNormTwist m.toMonoidHom m.continuous χ (σ : ℂ) g) μ := fun σ hσ n ↦ by
    obtain ⟨_, hΛ⟩ := modulated_cutoff_moment_functional m hm μ
      (continuous_lineSobolevDensity b N).measurable (exp_le_lineSobolevDensity b N) _ha
      (σ : ℂ) (by rw [Complex.ofReal_re]; exact hσ.2) n χ _hχ
    exact (hΛ f).1
  obtain ⟨h1, _, h3⟩ := iteratedDeriv_normTwist_moment m μ χ hint k
    (show z.re ∈ Ioo (z.re - 1) b from ⟨by linarith, _hz⟩)
  exact ⟨h1, h3⟩

/-- Paper: Corollary 10.2.1.7, p. 562. In a fixed character coordinate every interior
jet and every admitted boundary jet is the indicated absolutely convergent Haar integral. -/
theorem modulatedLineSobolev_cutoff_eval_split (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) (ω : PontryaginDual Ker) (a b : ℝ) (ha : 1 < a)
    (N k : ℕ) (z : ℂ) (hz : z.re < b ∨ z.re = b ∧ k < N) :
    let μ := canonicalModulatedHaar m hm
    let U := (logModule m) ⁻¹' Ici (-Real.log a)
    let B := fun g : G ↦ (logModule m g : ℂ)^k * Complex.exp (z * logModule m g) *
      sobolevSplitPhase m τ hτ ω g
    ∃ Λ : LineSobolev μ (logModule m) b N →L[ℂ] ℂ, ∀ f : LineSobolev μ (logModule m) b N,
      Integrable (fun g ↦ U.indicator (f : G → ℂ) g * B g) μ ∧
      Λ f = ∫ g, U.indicator (f : G → ℂ) g * B g ∂μ := by
  intro μ U B
  obtain ⟨η, hη⟩ := exists_sobolevSplitCharacter m τ hτ ω
  let χ : QuasiCharacter G := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η
  have hχ (g : G) : ‖χ g‖ = 1 := Circle.norm_coe _
  rcases hz with hz | ⟨hz, hk⟩
  · let : μ.IsHaarMeasure :=
      (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
    obtain ⟨Λ, hΛ⟩ := modulated_cutoff_moment_functional m hm μ
      (continuous_lineSobolevDensity b N).measurable (exp_le_lineSobolevDensity b N) ha z hz k χ hχ
    have hB (g : G) : B g = (logModule m g : ℂ) ^ k *
        quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g := by
      rw [quasiCharacterNormTwist_eq_exp]
      change (logModule m g : ℂ) ^ k * Complex.exp (z * logModule m g) * _ =
        (logModule m g : ℂ) ^ k * ((η g : ℂ) * _)
      rw [hη]
      ring
    refine ⟨Λ, fun f ↦ ?_⟩
    have hkernel : (fun g ↦ U.indicator (f : G → ℂ) g * B g) =
        fun g ↦ U.indicator (f : G → ℂ) g * (logModule m g : ℂ) ^ k *
          quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g :=
      funext fun g ↦ (congrArg (U.indicator (f : G → ℂ) g * ·) (hB g)).trans
        (mul_assoc _ _ _).symm
    rw [hkernel]
    exact hΛ f
  · have hl := (sobolev_log_proper m hm).continuous
    have hU : MeasurableSet U := hl.measurable measurableSet_Ici
    have hB : Continuous B :=
      (((Complex.continuous_ofReal.comp hl).pow k).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hl)))).mul
        ((continuous_subtype_val.comp η.continuous).congr fun g ↦ hη g)
    let ρ (g : G) := lineSobolevDensity b N (logModule m g)
    let w := U.indicator B
    have hρ := (continuous_lineSobolevDensity b N).measurable.comp hl.measurable
    have hp (g : G) := lineSobolevDensity_pos b N (logModule m g)
    have hlp := sobolev_log_preserving m hm hτ.surjective
    have hi : Integrable (fun g ↦ ‖w g‖ ^ 2 * (ρ g)⁻¹) μ := by
      apply (hlp.integrable_comp_of_integrable integrable_inv_one_add_sq).mono'
        (((hB.measurable.indicator hU).norm.pow_const 2).mul hρ.inv).aestronglyMeasurable
      filter_upwards with g
      let x := logModule m g
      change ‖‖w g‖ ^ 2 * (ρ g)⁻¹‖ ≤ (1 + x ^ 2)⁻¹
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hp g).le))]
      by_cases h : g ∈ U
      · have hnorm : ‖sobolevSplitPhase m τ hτ ω g‖ = 1 := hη g ▸ Circle.norm_coe (η g)
        rw [show w g = B g from indicator_of_mem h _]
        change ‖((x : ℂ) ^ k * Complex.exp (z * x)) * sobolevSplitPhase m τ hτ ω g‖ ^ 2 *
          (lineSobolevDensity b N x)⁻¹ ≤ _
        rw [norm_mul, hnorm, mul_one, sq_lineSobolev_boundary_kernel b N k z hz x]
        have ht : (0 : ℝ) < 1 + x ^ 2 := by positivity
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos ht N), inv_mul_eq_div, le_div_iff₀ ht, pow_mul]
        have hpow : (x ^ 2) ^ k ≤ (1 + x ^ 2) ^ k := by gcongr; linarith
        refine (mul_le_mul_of_nonneg_right hpow ht.le).trans ?_
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith [sq_nonneg x]) (Nat.succ_le_of_lt hk)
      · rw [show w g = 0 from indicator_of_notMem h _, norm_zero, zero_pow two_ne_zero, zero_mul]
        positivity
    obtain ⟨Λ, hΛ⟩ := weightedL2_pairing μ hρ hp (hB.measurable.indicator hU).aestronglyMeasurable hi
    refine ⟨Λ, fun f ↦ ?_⟩
    have hmul : (fun g ↦ U.indicator (f : G → ℂ) g * B g) = fun g ↦ f g * w g := by
      funext g
      by_cases h : g ∈ U
      · rw [indicator_of_mem h, show w g = B g from indicator_of_mem h _]
      · rw [indicator_of_notMem h, show w g = 0 from indicator_of_notMem h _, zero_mul, mul_zero]
    rw [hmul]
    exact hΛ f

private theorem sobolev_radial_decay (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    (f : PositiveRealExponentialDecay univ) :
    (f.val ∘ (logModule m)) ∈ modulatedExponentialDecaySubmodule m univ := by
  let K₀ := m.toMonoidHom.ker
  let : T1Space (G ⧸ K₀) := QuotientGroup.t1Space_iff.mpr hm.isCompact_ker.isClosed
  let d : (G ⧸ K₀) ≃ₜ* ℝ≥0ˣ :=
    { QuotientGroup.quotientKerEquivOfRightInverse m.toMonoidHom τ hτ with
      continuous_toFun := (QuotientGroup.isQuotientMap_mk K₀).continuous_iff.mpr m.continuous
      continuous_invFun := QuotientGroup.continuous_mk.comp τ.continuous }
  obtain ⟨S, hS⟩ := schwartzBruhat_realCoordinate_equiv (d.trans positiveRealLogEquiv)
  apply (Submodule.mem_iInf _).2
  intro b
  let F := S (logExponentialDecayTwist univ b f)
  have hF (x : G) : F (x : G ⧸ K₀) = modulationWeight m b (f.val ∘ (logModule m)) x := by
    rw [show F _ = _ from hS _ _]
    change logExponentialDecayTwist univ b f (positiveRealLogEquiv (m x)).toAdd = _
    rw [positiveRealLogEquiv_apply, logExponentialDecayTwist_apply univ b f _]
    change (Real.exp ((b : ℝ) * logModule m x) : ℂ) * f.val (logModule m x) =
      (((((m x).val : ℝ) ^ (b : ℝ)) : ℝ) : ℂ) * f.val (logModule m x)
    rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt (m x))), mul_comm (b : ℝ)]
  change modulationWeight m b (f.val ∘ (logModule m)) ∈ schwartzBruhatSubmodule G
  rw [← funext hF]
  exact schwartzBruhatSubmodule_compactQuotient_pullback_mem K₀ hm.isCompact_ker F.property

private theorem sobolev_unitary_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → ℂ) (hv : Measurable v) (h1 : ∀ x, ‖v x‖ = 1) :
    ∃ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f, (L f : X → ℂ) =ᵐ[μ] (fun x ↦ v x * f x) := by
  have hm (f : Lp ℂ 2 μ) : MemLp (fun x ↦ v x * f x) 2 μ :=
    (Lp.memLp f).mono (hv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun x ↦ by simp [h1])
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun f := (hm f).toLp _
      map_add' f g := by
        apply Lp.ext
        filter_upwards [(hm (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _), (hm f).coeFn_toLp, (hm g).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, mul_add]
      map_smul' d f := by
        apply Lp.ext
        filter_upwards [(hm (d • f)).coeFn_toLp, Lp.coeFn_smul d f,
          Lp.coeFn_smul d ((hm f).toLp _), (hm f).coeFn_toLp] with x h₁ h₂ h₃ h₄
        change ((hm (d • f)).toLp _) x = (d • (hm f).toLp _) x
        rw [h₁, h₂, h₃]
        change v x * (d * f x) = d * (((hm f).toLp _) x)
        rw [h₄, mul_left_comm] }
  have hnorm (f : Lp ℂ 2 μ) : ‖L f‖ = ‖f‖ := by
    change ‖(hm f).toLp _‖ = _
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (hm f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (ae_of_all _ fun x ↦ by simp [h1]))
  exact ⟨L.mkContinuous 1 (fun f ↦ by rw [one_mul, hnorm]), fun f ↦ (hm f).coeFn_toLp⟩

private theorem sobolev_character_pull (hm : IsModulation m) (hsurj : Surjective m)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (v : G → ℂ) (hv : Continuous v) (h1 : ∀ x, ‖v x‖ = 1) :
    let l := logModule m
    let μ := canonicalModulatedHaar m hm
    let η := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (ρ (l x))
    ∃ L : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν, ∀ f, (L f : G → ℂ) =ᵐ[μ] (fun x ↦ v x * f (l x)) := by
  intro l μ η ν
  have hl := sobolev_log_preserving m hm hsurj
  have hw : MeasurePreserving l ν η := by
    refine ⟨hl.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hl.measurable hs, withDensity_apply _ (hl.measurable hs), withDensity_apply _ hs]
    exact hl.setLIntegral_comp_preimage hs hρ.measurable.ennreal_ofReal
  have hac : μ ≪ ν := withDensity_absolutelyContinuous' (hρ.measurable.comp hl.measurable).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos _)).ne')
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ l hw
  obtain ⟨M, hM⟩ := sobolev_unitary_mul ν v hv.measurable h1
  refine ⟨M.comp T.toContinuousLinearMap, fun f ↦ hac.ae_eq ?_⟩
  filter_upwards [hM (T f), Lp.coeFn_compMeasurePreserving f hw] with x hx hx'
  exact hx.trans (congrArg (fun z ↦ v x * z) hx')

/-- Paper: Corollary 10.2.1.7, p. 562. At a boundary point the fixed character
coordinate of the jet on compact supported tests extends exactly for k<N. -/
theorem modulatedLineSobolev_cutoff_eval_boundary_iff (hm : IsModulation m) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) (ω : PontryaginDual Ker) (a b : ℝ) (ha : 1 < a)
    (N k : ℕ) (z : ℂ) (hz : z.re = b) :
    let μ := canonicalModulatedHaar m hm
    let E := LineSobolev μ (logModule m) b N
    (∃ Λ : E →L[ℂ] ℂ, ∀ (f : ModulatedExponentialDecay m univ) (u : E),
      HasCompactSupport f.val → tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log a) →
      (u : G → ℂ) =ᵐ[μ] f.val →
      Λ u = iteratedDeriv k (fun w : ℂ ↦ ∫ g, f.val g * Complex.exp (w * logModule m g) *
        sobolevSplitPhase m τ hτ ω g ∂μ) z) ↔ k < N := by
  intro μ E
  let r := logModule m
  let v := sobolevSplitPhase m τ hτ ω
  let U := r ⁻¹' Ici (-Real.log a)
  have hp := sobolev_log_preserving m hm hτ.surjective
  have hr := (sobolev_log_proper m hm).continuous
  obtain ⟨η, hη⟩ := exists_sobolevSplitCharacter m τ hτ ω
  have hv : Continuous v := (continuous_subtype_val.comp η.continuous).congr hη
  constructor
  · rintro ⟨Λ, hΛ⟩
    apply (scalarLineSobolev_cutoff_eval_boundary_iff a b ha N k z hz).mp
    let v' (g : G) : ℂ := (η⁻¹ g : Circle)
    have hv' : Continuous v' := continuous_subtype_val.comp η⁻¹.continuous
    have hvv (g : G) : v' g * v g = 1 := by
      rw [show v g = (η g : ℂ) from (hη g).symm]
      exact congrArg (fun t : Circle ↦ (t : ℂ)) (inv_mul_cancel (η g))
    obtain ⟨L, hL⟩ := sobolev_character_pull m hm hτ.surjective _ (continuous_lineSobolevDensity b N)
      (lineSobolevDensity_pos b N) v' hv' (fun _ ↦ Circle.norm_coe _)
    obtain ⟨T, hT⟩ := schwartzBruhat_mul_unitaryCharacter η⁻¹
    let M := modulatedExponentialDecayUnitaryMultiplication univ m η⁻¹ T hT
    refine ⟨Λ.comp L, fun f u hc hs hu ↦ ?_⟩
    let g := M ⟨f.val ∘ r, sobolev_radial_decay m hm τ hτ f⟩
    have hsup : tsupport g.val ⊆ r ⁻¹' tsupport f.val :=
      tsupport_mul_subset_right.trans (tsupport_comp_subset_preimage f.val hr)
    have hcg : HasCompactSupport g.val :=
      ((sobolev_log_proper m hm).isCompact_preimage hc).of_isClosed_subset isClosed_closure hsup
    have hrep : (L u : G → ℂ) =ᵐ[μ] g.val := by
      filter_upwards [hL u, hp.quasiMeasurePreserving.ae hu] with x hx hy
      exact hx.trans (congrArg (fun w ↦ v' x * w) hy)
    have heq (w : ℂ) : (∫ x, g.val x * Complex.exp (w * r x) * v x ∂μ) =
        mellin (fun t ↦ f.val (Real.log t)) w := by
      rw [mellin_logProfile]
      have he (x : G) : g.val x * Complex.exp (w * r x) * v x =
          f.val (r x) * Complex.exp (w * r x) := by
        change v' x * f.val (r x) * Complex.exp (w * r x) * v x = _
        rw [show v' x * f.val (r x) * Complex.exp (w * r x) * v x =
          (v' x * v x) * (f.val (r x) * Complex.exp (w * r x)) by ring, hvv, one_mul]
      rw [integral_congr_ae (ae_of_all _ he)]
      have hc : Continuous f.val := by
        apply (logExponentialDecayTwist univ ⟨0, trivial⟩ f).continuous.congr
        intro x
        simpa only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
          logExponentialDecayTwist_apply univ ⟨0, trivial⟩ f x
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f.val t * Complex.exp (w * (t : ℂ))) volume :=
        (hc.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hmeas)).symm.trans
        (congrArg (fun ν : Measure ℝ ↦ ∫ t, f.val t * Complex.exp (w * (t : ℂ)) ∂ν) hp.map_eq)
    exact (hΛ g (L u) hcg (hsup.trans (preimage_mono hs)) hrep).trans
      (congrArg (fun ψ : ℂ → ℂ ↦ iteratedDeriv k ψ z) (funext heq))
  · intro hk
    obtain ⟨Λ, hΛ⟩ := modulatedLineSobolev_cutoff_eval_split m hm τ hτ ω a b ha N k z
      (Or.inr ⟨hz, hk⟩)
    refine ⟨Λ, fun f u hc hs hu ↦ (hΛ u).2.trans ?_⟩
    let : μ.IsHaarMeasure :=
      (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
    have hf : Continuous f.val := by
      have hm : f.val ∈ schwartzBruhatSubmodule G := by
        simpa only [modulationWeight_zero] using modulationWeight_mem_schwartzBruhat m univ ⟨0, mem_univ _⟩ f
      exact continuous_schwartzBruhat ⟨f.val, hm⟩
    have hI : ∀ σ ∈ Ioo (z.re - 1) (z.re + 1), ∀ n : ℕ,
        Integrable (fun g ↦ f.val g * v g * (r g : ℂ)^n * Complex.exp ((σ : ℂ) * r g)) μ := by
      intro σ hσ n
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((hf.mul hv).mul ((Complex.continuous_ofReal.comp hr).pow n)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hr)))
      · exact ((hc.mul_right).mul_right).mul_right
    have hd := (iteratedDeriv_exp_moment_of_measurable (μ := μ) (h := fun g ↦ f.val g * v g)
      hr.measurable hI k (show z.re ∈ Ioo (z.re - 1) (z.re + 1) from ⟨by linarith, by linarith⟩)).2.2
    have heq : (fun w : ℂ ↦ ∫ g, f.val g * Complex.exp (w * r g) * v g ∂μ) =
        fun w : ℂ ↦ ∫ g, f.val g * v g * Complex.exp (w * r g) ∂μ := by
      funext w
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    rw [heq, hd]
    apply integral_congr_ae
    filter_upwards [hu] with g hg
    change U.indicator (u : G → ℂ) g * _ = _
    by_cases h : g ∈ U
    · rw [indicator_of_mem h, hg]
      change f.val g * ((r g : ℂ) ^ k * Complex.exp (z * r g) * v g) =
        f.val g * v g * (r g : ℂ) ^ k * Complex.exp (z * r g)
      ac_rfl
    · have hzero : f.val g = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hs ht)))
      rw [indicator_of_notMem h, hzero]
      exact (zero_mul _).trans (by
        rw [zero_mul (v g), zero_mul ((r g : ℂ) ^ k), zero_mul (Complex.exp (z * r g))])

end ModulatedLine
section Interval

/-- Paper: Proposition 10.2.1.8, p. 563. The density on a compact base interval
uses the larger of the squared endpoint weights and the logarithmic Sobolev factor.
Deviation: The argument is in logarithmic coordinates. -/
def intervalSobolevDensity (a b s x : ℝ) : ℝ :=
  max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) * (1 + x ^ 2) ^ (s / 2)

/-- Paper: Proposition 10.2.1.8, p. 563. At the unit of the positive reals the
density is one for every base interval and degree.
Deviation: Sanity check at logarithmic coordinate zero. -/
theorem intervalSobolevDensity_at_unit (a b s : ℝ) :
    intervalSobolevDensity a b s 0 = 1 := by
  simp [intervalSobolevDensity]

/-- The weighted measure of `CompactIntervalSobolev`: `μ` with the density
`intervalSobolevDensity a b s ∘ logNorm`, or its reciprocal when `dual`. Named so that the
instance arguments of the space mention one constant: written out, the measure and `logNorm`
are copied into each of them, and statements over the space grow to 10¹⁰–10¹¹ nodes as trees. -/
abbrev intervalSobolevMeasure {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (logNorm : A → ℝ) (a b s : ℝ) (dual : Bool := false) : Measure A :=
  μ.withDensity fun x ↦ ENNReal.ofReal
    (if dual then (intervalSobolevDensity a b s (logNorm x))⁻¹
     else intervalSobolevDensity a b s (logNorm x))

/-- The logarithm of the idele class norm, the coordinate in which the Sobolev weights of
the idelic Sobolev norms are taken. Named for the same reason as `intervalSobolevMeasure`. -/
abbrev logIdeleClassNorm (F : Type*) [Field F] [NumberField F] :
    NumberField.IdeleClassGroup (NumberField.RingOfIntegers F) F → ℝ :=
  fun g ↦ Real.log ((ideleClassNorm F g).val : ℝ)

/-- The logarithm of the norm on the S-idele quotient. Named for the same reason as
`intervalSobolevMeasure`. -/
abbrev logSIdeleQuotientNorm (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) :
    SIdeleQuotient F S → ℝ :=
  fun g ↦ Real.log ((sIdeleQuotientNorm F S g).val : ℝ)

/-- Paper: Proposition 10.2.1.8, p. 563. The compact Sobolev space and its dual
use the positive density and its reciprocal respectively, including at degree zero. -/
abbrev CompactIntervalSobolev {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (logNorm : A → ℝ) (a b s : ℝ) (dual : Bool := false) :=
  Lp ℂ 2 (intervalSobolevMeasure μ logNorm a b s dual)

/-- Paper: Definition 10.2.2.9, p. 570, with §11.2.1, p. 591. For the base interval {0} the
weighted measure is the Sobolev measure of Definition 10.1.2.1, so the space is W^{s,2}(G).
Deviation: Sanity check tying the density to §10.1. -/
theorem intervalSobolev_zero_eq_sobolevMeasure {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (m : G →ₜ* ℝ≥0ˣ) (μ : Measure G) (s : ℝ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 s (logModule m x))) =
      sobolevMeasure μ (modulatedSobolevWeight m) s := by
  unfold sobolevMeasure
  congr 1
  funext x
  have hw : ((modulatedSobolevWeight m x : ℝ≥0) : ℝ) ^ 2 = Real.log ((m x).val : ℝ) ^ 2 :=
    sq_abs _
  rw [hw]
  simp [intervalSobolevDensity]

/-- Paper: Proposition 10.2.2.11, p. 571, with Corollary 11.2.2.3, p. 595. For the base interval
{0} the reciprocal-density measure is the Sobolev measure of degree −s of Proposition 10.1.2.5.
Deviation: Sanity check tying the dual density to §10.1. -/
theorem intervalSobolev_zero_dual_eq_sobolevMeasure {G : Type*} [CommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] (m : G →ₜ* ℝ≥0ˣ) (μ : Measure G) (s : ℝ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 s (logModule m x))⁻¹) =
      sobolevMeasure μ (modulatedSobolevWeight m) (-s) := by
  unfold sobolevMeasure
  congr 1
  funext x
  have hw : ((modulatedSobolevWeight m x : ℝ≥0) : ℝ) ^ 2 = Real.log ((m x).val : ℝ) ^ 2 :=
    sq_abs _
  have h : (0 : ℝ) ≤ 1 + Real.log ((m x).val : ℝ) ^ 2 := by positivity
  rw [hw, neg_div, Real.rpow_neg h]
  simp [intervalSobolevDensity]

/-- Paper: Definition 10.2.1.1, p. 556. The b-line weight agrees pointwise with
the compact singleton weight of degree 2N. -/
theorem lineSobolevDensity_le_interval (b : ℝ) (N : ℕ) (x : ℝ) :
    lineSobolevDensity b N x = intervalSobolevDensity b b (2 * (N : ℝ)) x := by
  simp [lineSobolevDensity, intervalSobolevDensity]


/-- The compact-interval density is positive. -/
private theorem intervalSobolevDensity_pos (a b s t : ℝ) : 0 < intervalSobolevDensity a b s t :=
  mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- The compact-interval density is continuous. -/
private theorem continuous_intervalSobolevDensity' (a b s : ℝ) :
    Continuous (intervalSobolevDensity a b s) := by
  unfold intervalSobolevDensity
  refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl ?_)
  positivity

/-- The unweighted product pairing identifies the strong dual of a weighted L² space with
the L² space for the reciprocal density. -/
private theorem weightedL2_dual {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : Measurable ρ₁) (hρ₂ : Measurable ρ₂)
    (hpos₁ : ∀ x, 0 < ρ₁ x) (hpos₂ : ∀ x, 0 < ρ₂ x) (hrecip : ∀ x, ρ₁ x * ρ₂ x = 1) :
    ∃! T : StrongDual ℂ (Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x))) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ₂ x)),
      ∀ Λ f, Integrable (fun x ↦ f x * T Λ x) ν ∧ Λ f = ∫ x, f x * T Λ x ∂ν := by
  let E₁ := Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x))
  let E₂ := Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ₂ x))
  have hdens₁ : Measurable (fun x ↦ ENNReal.ofReal (ρ₁ x)) := hρ₁.ennreal_ofReal
  have hflt₁ : ∀ᵐ x ∂ν, ENNReal.ofReal (ρ₁ x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hbase {ρ : X → ℝ} (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x) :
      ν ≪ ν.withDensity fun x ↦ ENNReal.ofReal (ρ x) :=
    withDensity_absolutelyContinuous' hρ.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  have hweighted (ρ : X → ℝ) : (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ≪ ν :=
    withDensity_absolutelyContinuous _ _
  -- Conjugation times the density maps one weighted space isometrically onto the other.
  have hmap {ρ ρ' : X → ℝ} (hρ : Measurable ρ) (hρ' : Measurable ρ') (hpos : ∀ x, 0 < ρ x)
      (hpos' : ∀ x, 0 < ρ' x) (hr : ∀ x, ρ x * ρ' x = 1)
      (f : Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x))) :
      ∃ g : Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ' x)),
        (g : X → ℂ) =ᵐ[ν] (fun x ↦ (ρ x : ℂ) * star (f x)) ∧ ‖g‖ = ‖f‖ := by
    let u : X → ℂ := fun x ↦ (ρ x : ℂ) * star (f x)
    have hsq (x : X) : ‖u x‖ ^ 2 * ρ' x = ‖f x‖ ^ 2 * ρ x := by
      calc
        _ = ‖f x‖ ^ 2 * (ρ x * (ρ x * ρ' x)) := by
          dsimp only [u]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos x), norm_star]
          ring
        _ = _ := by rw [hr, mul_one]
    have hmeas : AEStronglyMeasurable u (ν.withDensity fun x ↦ ENNReal.ofReal (ρ' x)) :=
      (Complex.measurable_ofReal.comp hρ).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable f).mono_ac (hbase hρ hpos)).mono_ac (hweighted ρ')).star
    have hmem : MemLp u 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ' x)) := by
      apply (memLp_two_iff_integrable_sq_norm hmeas).2
      apply (integrable_withDensity_iff hρ'.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2
      refine (weightedL2_norm_eq ν hρ hpos f).1.congr (ae_of_all _ fun x ↦ ?_)
      change ‖f x‖ ^ 2 * ρ x = ‖u x‖ ^ 2 * (ENNReal.ofReal (ρ' x)).toReal
      rw [ENNReal.toReal_ofReal (hpos' x).le, hsq]
    have hcoe : (hmem.toLp u : X → ℂ) =ᵐ[ν] u := (hbase hρ' hpos').ae_eq hmem.coeFn_toLp
    refine ⟨hmem.toLp u, hcoe, ?_⟩
    rw [(weightedL2_norm_eq ν hρ' hpos' _).2, (weightedL2_norm_eq ν hρ hpos f).2]
    congr 1
    apply integral_congr_ae
    filter_upwards [hcoe] with x hx
    rw [hx, hsq]
  choose S hS hSnorm using hmap hρ₁ hρ₂ hpos₁ hpos₂ hrecip
  choose S' hS' _ using hmap hρ₂ hρ₁ hpos₂ hpos₁ (fun x ↦ (mul_comm _ _).trans (hrecip x))
  let C : E₁ →ₗᵢ⋆[ℂ] E₂ :=
    { toFun := S
      map_add' := fun f g ↦ Lp.ext <| (hweighted ρ₂).ae_eq <| by
        filter_upwards [hS (f + g), hS f, hS g,
          (hbase hρ₁ hpos₁).ae_eq (Lp.coeFn_add f g),
          (hbase hρ₂ hpos₂).ae_eq (Lp.coeFn_add (S f) (S g))] with x hfg hf hg hx hsum
        rw [hfg, hsum, Pi.add_apply, hf, hg, hx, Pi.add_apply, star_add, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| (hweighted ρ₂).ae_eq <| by
        filter_upwards [hS (c • f), hS f, (hbase hρ₁ hpos₁).ae_eq (Lp.coeFn_smul c f),
          (hbase hρ₂ hpos₂).ae_eq (Lp.coeFn_smul ((starRingEnd ℂ) c) (S f))]
          with x hcf hf hx hsmul
        rw [hcf, hsmul, Pi.smul_apply, hf, hx, Pi.smul_apply]
        simp only [starRingEnd_apply, smul_eq_mul, star_mul', mul_left_comm]
      norm_map' := hSnorm }
  have hSurj : Function.Surjective C := by
    intro g
    refine ⟨S' g, Lp.ext ((hweighted ρ₂).ae_eq ?_)⟩
    change (S (S' g) : X → ℂ) =ᵐ[ν] g
    filter_upwards [hS (S' g), hS' g] with x hSx hS'x
    have hstar : star (ρ₂ x : ℂ) = (ρ₂ x : ℂ) := Complex.conj_ofReal _
    rw [hSx, hS'x, star_mul', hstar, star_star, ← mul_assoc, ← Complex.ofReal_mul, hrecip,
      Complex.ofReal_one, one_mul]
  let R := InnerProductSpace.toDual ℂ E₁
  let T : StrongDual ℂ E₁ ≃ₗᵢ[ℂ] E₂ := R.symm.trans (LinearIsometryEquiv.ofSurjective C hSurj)
  have hPair (Λ : StrongDual ℂ E₁) (f : E₁) :
      Integrable (fun x ↦ f x * T Λ x) ν ∧ Λ f = ∫ x, f x * T Λ x ∂ν := by
    let g := R.symm Λ
    have hprod : (fun x ↦ f x * T Λ x) =ᵐ[ν]
        fun x ↦ (ENNReal.ofReal (ρ₁ x)).toReal • inner ℂ (g x) (f x) := by
      filter_upwards [hS g] with x hx
      change f x * S g x = _
      rw [hx, ENNReal.toReal_ofReal (hpos₁ x).le, RCLike.inner_apply, starRingEnd_apply]
      simp only [Complex.real_smul, mul_left_comm]
    refine ⟨?_, ?_⟩
    · exact ((integrable_withDensity_iff_integrable_smul' hdens₁ hflt₁).1
        (L2.integrable_inner g f)).congr hprod.symm
    · calc
        Λ f = inner ℂ g f := InnerProductSpace.toDual_symm_apply.symm
        _ = ∫ x, inner ℂ (g x) (f x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (ρ₁ x)) :=
          L2.inner_def g f
        _ = ∫ x, (ENNReal.ofReal (ρ₁ x)).toReal • inner ℂ (g x) (f x) ∂ν :=
          integral_withDensity_eq_integral_toReal_smul hdens₁ hflt₁ _
        _ = ∫ x, f x * T Λ x ∂ν := integral_congr_ae hprod.symm
  refine ⟨T, hPair, fun T' hT' ↦ LinearIsometryEquiv.ext fun Λ ↦ ?_⟩
  apply T.symm.injective
  rw [T.symm_apply_apply]
  apply ContinuousLinearMap.ext
  intro f
  rw [(hPair (T.symm (T' Λ)) f).2, T.apply_symm_apply, (hT' Λ f).2]

/-- Paper: Proposition 10.2.1.8, p. 563. The strong dual of the scalar compact-interval
space is represented isometrically by integration against the reciprocal-density space. -/
theorem scalarIntervalSobolev_dual (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s) :
    ∃! T : StrongDual ℂ (CompactIntervalSobolev volume id a b s) ≃ₗᵢ[ℂ]
        CompactIntervalSobolev volume id a b s true,
      ∀ Λ f, Integrable (fun x ↦ f x * T Λ x) volume ∧
        Λ f = ∫ x, f x * T Λ x :=
  weightedL2_dual volume (continuous_intervalSobolevDensity' a b s).measurable
    (continuous_intervalSobolevDensity' a b s).measurable.inv
    (intervalSobolevDensity_pos a b s) (fun x ↦ inv_pos.mpr (intervalSobolevDensity_pos a b s x))
    (fun x ↦ mul_inv_cancel₀ (intervalSobolevDensity_pos a b s x).ne')


/-- Paper: Proposition 10.2.1.8, p. 563. Tests from the reflected interval have
dense continuous inclusion into the reciprocal-weight Hilbert space, also in degree zero. -/
theorem scalarIntervalSobolev_dual_dense (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (J : Set ℝ) (hJ : IsOpen J) (hconn : OrdConnected J) (hIJ : Icc a b ⊆ J) :
    ∃ j : PositiveRealExponentialDecay ((fun x : ℝ ↦ -x) ⁻¹' J) →L[ℂ]
        CompactIntervalSobolev volume id a b s true,
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : ℝ → ℂ) =ᵐ[volume] f.val := by
  let ρ (x : ℝ) := (intervalSobolevDensity a b s x)⁻¹
  have ha : -a ∈ (fun x : ℝ ↦ -x) ⁻¹' J := by
    simpa only [mem_preimage, neg_neg] using hIJ (left_mem_Icc.mpr hab)
  apply scalarDecay_dense_of_weight_le _ ⟨-a, ha⟩ ⟨-a, ha⟩ ρ (fun _ ↦ 1)
    ((continuous_intervalSobolevDensity' a b s).inv₀ fun x ↦ (intervalSobolevDensity_pos _ _ _ x).ne')
    (fun x ↦ inv_pos.mpr (intervalSobolevDensity_pos _ _ _ x)) (by fun_prop)
  intro x
  have h : Real.exp (2 * a * x) ≤ intervalSobolevDensity a b s x := by
    unfold intervalSobolevDensity
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_of_le_left (Real.exp_pos _).le)
      (Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by positivity)))
  change _ ≤ (1 * (Real.exp (-a * x) + Real.exp (-a * x))) ^ 2
  have hinv : ρ x ≤ Real.exp (-(2 * a * x)) :=
    (inv_anti₀ (Real.exp_pos _) h).trans_eq (Real.exp_neg _).symm
  refine hinv.trans ?_
  rw [show -(2 * a * x) = -a * x + -a * x by ring, Real.exp_add, one_mul]
  nlinarith [Real.exp_pos (-a * x)]

/-- Paper: Proposition 10.2.1.8, p. 563. The dual isometry sends a bilinear
representative for the weighted measure to its density with respect to Haar measure.
The same identity applies to the group pairing in Proposition 10.2.2.11. -/
theorem intervalSobolev_dual_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X → ℝ) (hr : Measurable r) (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    let W := CompactIntervalSobolev μ r a b s
    let V := CompactIntervalSobolev μ r a b s true
    ∀ T : StrongDual ℂ W ≃ₗᵢ[ℂ] V,
      (∀ Λ f, Λ f = ∫ x, f x * T Λ x ∂μ) → ∀ (Λ : StrongDual ℂ W) (ψ : W),
      (∀ f : W, Λ f = ∫ x, f x * ψ x ∂(intervalSobolevMeasure μ r a b s)) →
      (T Λ : X → ℂ) =ᵐ[μ] fun x ↦ (intervalSobolevDensity a b s (r x) : ℂ) * ψ x := by
  intro W V T hT Λ ψ hψ
  let ρ : X → ℝ := intervalSobolevDensity a b s ∘ r
  have hρ : Measurable ρ := (continuous_intervalSobolevDensity' a b s).measurable.comp hr
  have hp (x : X) : 0 < ρ x := intervalSobolevDensity_pos a b s (r x)
  obtain ⟨A, hA⟩ := weightedL2_multiply μ hρ hρ.inv hp (fun x ↦ inv_pos.mpr (hp x))
    (fun x ↦ (ρ x : ℂ)) (Complex.measurable_ofReal.comp hρ) (fun x ↦ by
      change ‖(ρ x : ℂ)‖ ^ 2 * (ρ x)⁻¹ ≤ ρ x
      rw [Complex.norm_real, Real.norm_of_nonneg (hp x).le, sq, mul_assoc,
        mul_inv_cancel₀ (hp x).ne', mul_one])
  have hAψ : (A ψ : X → ℂ) =ᵐ[μ] (fun x ↦ (ρ x : ℂ) * ψ x) :=
    (hA ψ).2.mono fun x hx ↦ hx.trans (mul_comm _ _)
  suffices h : Λ = T.symm (A ψ) by
    rw [h, T.apply_symm_apply]
    exact hAψ
  apply ContinuousLinearMap.ext
  intro f
  rw [hψ f, hT (T.symm (A ψ)) f, T.apply_symm_apply]
  change (∫ x, f x * ψ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (ρ x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hAψ.mono fun x hx ↦ by
    change (ENNReal.ofReal (ρ x)).toReal • (f x * ψ x) = f x * A ψ x
    rw [hx, ENNReal.toReal_ofReal (hp x).le, Complex.real_smul]
    ring)

/-- The extended supremum of compact-pair norms. Chapter 11 uses this numerical quantity.
Definition 10.2.2.1 equips the completion with the individual compact norms. -/
def intervalSobolevENorm {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (logNorm : A → ℝ) (I : Set ℝ) (s : ℝ) (f : A → ℂ) : ℝ≥0∞ :=
  ⨆ (a : I) (b : I), eLpNorm f 2
    (μ.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity a b s (logNorm x)))

/-- The compact weighted L² specialization supplies representatives for the proofs
in this file and in Ch11_TraceSpectral/Sec2. The general density theorem uses the whole
compact-subinterval family. -/
theorem scalarIntervalSobolev_dense_prev (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s)
    (J : Set ℝ) (_hJ : IsOpen J) (_hInt : OrdConnected J) (_hsub : Icc a b ⊆ J) :
    ∃ j : PositiveRealExponentialDecay J →L[ℂ] CompactIntervalSobolev volume id a b s,
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : ℝ → ℂ) =ᵐ[volume] f.val := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s / 2)
  apply scalarDecay_dense_of_weight_le J ⟨a, _hsub (left_mem_Icc.mpr _hab)⟩
    ⟨b, _hsub (right_mem_Icc.mpr _hab)⟩ _ (fun x ↦ (1 + x ^ 2) ^ n)
    (continuous_intervalSobolevDensity' a b s) (intervalSobolevDensity_pos a b s) (by fun_prop)
  intro x
  have hp : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hw : (1 + x ^ 2) ^ (s / 2) ≤ ((1 + x ^ 2) ^ n) ^ 2 := calc
    _ ≤ (1 + x ^ 2) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hp hn
    _ = (1 + x ^ 2) ^ n := Real.rpow_natCast _ _
    _ ≤ _ := by nlinarith [one_le_pow₀ hp (n := n)]
  have ht (d : ℝ) : Real.exp (2 * d * x) = Real.exp (d * x) ^ 2 := by
    rw [show 2 * d * x = d * x + d * x by ring, Real.exp_add, sq]
  change max _ _ * _ ≤ ((1 + x ^ 2) ^ n * (Real.exp (a * x) + Real.exp (b * x))) ^ 2
  rw [ht, ht, mul_pow, mul_comm]
  apply mul_le_mul hw _ (by positivity) (by positivity)
  apply max_le <;> nlinarith [Real.exp_pos (a * x), Real.exp_pos (b * x),
    mul_pos (Real.exp_pos (a * x)) (Real.exp_pos (b * x)), sq_nonneg (Real.exp (a * x)),
    sq_nonneg (Real.exp (b * x))]

/-- The square of a Schwartz function is integrable against every real power of `1 + x ^ 2`. -/
private theorem integrable_schwartz_sq_mul_rpow (g : SchwartzMap ℝ ℂ) (s : ℝ) :
    Integrable (fun x ↦ ‖g x‖ ^ 2 * (1 + x ^ 2) ^ (s / 2)) volume := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s / 2)
  have h1 : ∀ x : ℝ, (1 + x ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ (2 * n) := fun x ↦ by
    have hx : 1 + x ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg x, sq_abs x]
    calc (1 + x ^ 2) ^ (s / 2) ≤ (1 + x ^ 2) ^ (n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) hn
      _ = (1 + x ^ 2) ^ n := Real.rpow_natCast _ _
      _ ≤ ((1 + ‖x‖) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) hx n
      _ = (1 + ‖x‖) ^ (2 * n) := (pow_mul _ _ _).symm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : ℝ, (1 + ‖x‖) ^ (2 * n) * ‖g x‖ ≤ C := by
    refine ⟨2 ^ (2 * n) * (Finset.Iic (2 * n, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) g,
      fun x ↦ ?_⟩
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2 * n, 0))
      le_rfl le_rfl g x
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2 * (1 + x ^ 2) ^ (s / 2)) volume :=
    ((g.continuous.norm.pow 2).mul ((continuous_const.add (continuous_pow 2)).rpow_const
      fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')).aestronglyMeasurable
  refine ((g.integrable (μ := volume)).norm.const_mul C).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ ‖g x‖ ^ 2 * (1 + x ^ 2) ^ (s / 2) := by positivity
  rw [Real.norm_of_nonneg h0]
  calc ‖g x‖ ^ 2 * (1 + x ^ 2) ^ (s / 2) ≤ ‖g x‖ ^ 2 * (1 + ‖x‖) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left (h1 x) (by positivity)
    _ = (1 + ‖x‖) ^ (2 * n) * ‖g x‖ * ‖g x‖ := by ring
    _ ≤ C * ‖g x‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Paper: Lemma 10.2.2.2(2), p. 565. For a compact base interval the supremum
is attained at the two extreme abscissas and yields the stated weighted integral.
Deviation: Use the logarithmic coordinate and record finiteness before taking the real norm. -/
theorem scalarIntervalSobolev_norm (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s)
    (f : PositiveRealExponentialDecay univ) :
    Integrable (fun x ↦ ‖f.val x‖ ^ 2 * intervalSobolevDensity a b s x) volume ∧
      intervalSobolevENorm volume id (Icc a b) s f.val =
        ENNReal.ofReal (Real.sqrt (∫ x, ‖f.val x‖ ^ 2 * intervalSobolevDensity a b s x)) := by
  have hDpos : ∀ x : ℝ, 0 < intervalSobolevDensity a b s x := fun x ↦
    mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  -- Shrinking the endpoints inside `[a, b]` only lowers the density.
  have hmono : ∀ a' ∈ Icc a b, ∀ b' ∈ Icc a b, ∀ x : ℝ,
      intervalSobolevDensity a' b' s x ≤ intervalSobolevDensity a b s x := by
    intro a' ha' b' hb' x
    have key : ∀ c ∈ Icc a b,
        Real.exp (2 * c * x) ≤ max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
      intro c hc
      rcases le_total 0 x with hx | hx
      · exact le_max_of_le_right (Real.exp_le_exp.2 (by nlinarith [hc.2]))
      · exact le_max_of_le_left (Real.exp_le_exp.2 (by nlinarith [hc.1]))
    exact mul_le_mul_of_nonneg_right (max_le (key a' ha') (key b' hb')) (by positivity)
  have hval : ∀ c x : ℝ, logExponentialDecayTwist univ ⟨c, mem_univ c⟩ f x =
      (Real.exp (c * x) : ℂ) * f.val x := fun c x ↦
    logExponentialDecayTwist_apply univ ⟨c, mem_univ c⟩ f x
  have hcont : Continuous f.val := by
    have h : ⇑(logExponentialDecayTwist univ ⟨0, mem_univ 0⟩ f) = f.val := by
      funext x
      rw [hval, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [← h]
    exact SchwartzMap.continuous _
  -- Each exponential twist of `f` is a Schwartz function.
  have hg : ∀ c : ℝ, ∃ g : SchwartzMap ℝ ℂ, ∀ x : ℝ,
      ‖g x‖ ^ 2 = Real.exp (2 * c * x) * ‖f.val x‖ ^ 2 := fun c ↦
    ⟨logExponentialDecayTwist univ ⟨c, mem_univ c⟩ f, fun x ↦ by
      rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring⟩
  obtain ⟨ga, hga⟩ := hg a
  obtain ⟨gb, hgb⟩ := hg b
  have hDmeas : Measurable fun x : ℝ ↦ intervalSobolevDensity a b s x := by
    unfold intervalSobolevDensity
    fun_prop
  have hint : Integrable (fun x ↦ ‖f.val x‖ ^ 2 * intervalSobolevDensity a b s x) volume := by
    refine ((integrable_schwartz_sq_mul_rpow ga s).add
      (integrable_schwartz_sq_mul_rpow gb s)).mono'
      ((hcont.measurable.norm.pow_const 2).mul hDmeas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hDpos x).le), Pi.add_apply, hga, hgb]
    unfold intervalSobolevDensity
    have hw : 0 ≤ (1 + x ^ 2) ^ (s / 2) := by positivity
    have hmax : max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) ≤
        Real.exp (2 * a * x) + Real.exp (2 * b * x) :=
      max_le_add_of_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax hw)
      (sq_nonneg ‖f.val x‖)]
  have hρ : AEMeasurable (fun x ↦ (intervalSobolevDensity a b s x).toNNReal) volume :=
    hDmeas.real_toNNReal.aemeasurable
  have hsmul : ∀ x, (intervalSobolevDensity a b s x).toNNReal • ‖f.val x‖ ^ 2 =
      ‖f.val x‖ ^ 2 * intervalSobolevDensity a b s x := fun x ↦ by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hDpos _).le, mul_comm]
  have hf2 : Integrable (fun x ↦ ‖f.val x‖ ^ 2)
      (volume.withDensity fun x ↦ ((intervalSobolevDensity a b s x).toNNReal : ℝ≥0∞)) :=
    (integrable_withDensity_iff_integrable_smul₀ hρ).2
      (hint.congr (Eventually.of_forall fun x ↦ (hsmul x).symm))
  have hmem : MemLp f.val 2
      (volume.withDensity fun x ↦ ((intervalSobolevDensity a b s x).toNNReal : ℝ≥0∞)) :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hf2
  have hI : ∫ x, ‖f.val x‖ ^ 2 * intervalSobolevDensity a b s x = ∫ x, ‖f.val x‖ ^ 2
      ∂volume.withDensity fun x ↦ ((intervalSobolevDensity a b s x).toNNReal : ℝ≥0∞) := by
    rw [integral_withDensity_eq_integral_smul₀ hρ]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hsmul x).symm)
  have hE : intervalSobolevENorm volume id (Icc a b) s f.val =
      eLpNorm f.val 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) := by
    unfold intervalSobolevENorm
    refine le_antisymm (iSup₂_le fun a' b' ↦ eLpNorm_mono_measure _ (withDensity_mono
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (hmono _ a'.2 _ b'.2 _)))) ?_
    exact le_iSup₂_of_le (⟨a, left_mem_Icc.2 _hab⟩ : Icc a b) ⟨b, right_mem_Icc.2 _hab⟩ le_rfl
  refine ⟨hint, ?_⟩
  rw [hE, hI, Real.sqrt_eq_rpow]
  refine (MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hmem).trans ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

private theorem scalarTraceFamily_interval_bounds (a b : ℝ) (N : ℕ) {J : Set ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (f : PositiveRealExponentialDecay J) (u : CompactIntervalSobolev volume id a b (2 * (N : ℝ)))
    (hu : (u : ℝ → ℂ) =ᵐ[volume] f.val) :
    let σ : Bool → ℝ := fun i ↦ if i then b else a
    let T := scalarTraceFamily σ N J (fun i ↦ by cases i <;> assumption) volume
    ‖u‖ ≤ Real.sqrt (2 ^ N / (2 * Real.pi)) * ‖T f‖ ∧
      ‖T f‖ ≤ Real.sqrt (4 * Real.pi) * ‖u‖ := by
  intro σ T
  let ρ := intervalSobolevDensity a b (2 * (N : ℝ))
  let w (d x : ℝ) := lineSobolevDensity d N x
  let q (d : ℝ) := ∫ x : ℝ, ‖u x‖ ^ 2 * w d x
  have h (x : ℝ) : max (w a x) (w b x) ≤ ρ x ∧ ρ x ≤ 2 ^ N * (w a x + w b x) := by
    have hmax : ρ x = max (intervalSobolevDensity a a (2 * (N : ℝ)) x)
        (intervalSobolevDensity b b (2 * (N : ℝ)) x) := by
      simp only [ρ, intervalSobolevDensity, max_self]
      exact max_mul_of_nonneg _ _ (by positivity)
    rw [hmax]
    rw [← lineSobolevDensity_le_interval a N x, ← lineSobolevDensity_le_interval b N x]
    have hsum := max_le (le_add_of_nonneg_right (lineSobolevDensity_pos b N x).le)
      (le_add_of_nonneg_left (lineSobolevDensity_pos a N x).le)
    exact ⟨le_rfl, hsum.trans (le_mul_of_one_le_left
      (add_nonneg (lineSobolevDensity_pos a N x).le (lineSobolevDensity_pos b N x).le)
      (one_le_pow₀ (by norm_num)))⟩
  obtain ⟨hi, hn⟩ := weightedL2_norm_eq volume (continuous_intervalSobolevDensity' a b _).measurable
    (intervalSobolevDensity_pos a b _) u
  have hw (d : ℝ) (hd : ∀ x, w d x ≤ ρ x) :
      Integrable (fun x ↦ ‖u x‖ ^ 2 * w d x) volume := by
    apply hi.mono' ((u.1.stronglyMeasurable.aestronglyMeasurable.norm.pow 2).mul
      (continuous_lineSobolevDensity d N).aestronglyMeasurable)
    filter_upwards with x
    change ‖‖u x‖ ^ 2 * lineSobolevDensity d N x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (lineSobolevDensity_pos d N x).le)]
    exact mul_le_mul_of_nonneg_left (hd x) (sq_nonneg _)
  have A (x : ℝ) : w a x ≤ ρ x := (le_max_left _ _).trans (h x).1
  have B (x : ℝ) : w b x ≤ ρ x := (le_max_right _ _).trans (h x).1
  have I := hw a A
  have K := hw b B
  have norm_sq : ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 * ρ x := by
    rw [hn, Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
      (intervalSobolevDensity_pos a b _ x).le)]
  have upper : q a + q b ≤ 2 * ‖u‖ ^ 2 := by
    rw [two_mul, norm_sq]
    exact add_le_add (integral_mono I hi fun x ↦ mul_le_mul_of_nonneg_left (A x) (sq_nonneg _))
      (integral_mono K hi fun x ↦ mul_le_mul_of_nonneg_left (B x) (sq_nonneg _))
  have lower : ‖u‖ ^ 2 ≤ 2 ^ N * (q a + q b) := by
    dsimp only [q]
    rw [norm_sq, ← integral_add I K, ← integral_const_mul]
    apply integral_mono hi ((I.add K).const_mul _)
    intro x
    calc _ ≤ ‖u x‖ ^ 2 * (2 ^ N * (w a x + w b x)) :=
          mul_le_mul_of_nonneg_left (h x).2 (sq_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring
  have qf (d : ℝ) : (∫ x, ‖f.val x‖ ^ 2 * lineSobolevDensity d N x) = q d :=
    integral_congr_ae (hu.mono fun x hx ↦ by simp [hx, w])
  have energy : ‖T f‖ ^ 2 = 2 * Real.pi * (q a + q b) := by
    have he := scalarTraceFamily_energy σ N (J := J) (fun i ↦ by cases i <;> assumption)
      volume 1 zero_le_one (by simp) f
    simpa only [σ, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, one_mul, qf,
      mul_add, add_comm] using he
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), energy, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact lower
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), energy]
    nlinarith [mul_le_mul_of_nonneg_left upper (show 0 ≤ 2 * Real.pi by positivity)]

private theorem piLp_norm_le_sum {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    (x : PiLp 2 V) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)

/-- Paper: Lemma 10.2.2.2(2), p. 565. For even order the endpoint derivative
traces and the compact-interval weighted norm induce the same topology on the tests.
Deviation: Express equivalence by two-sided comparison with the sum of the finitely
many norms in (10.2.2.5). -/
theorem scalarIntervalSobolev_mellin_norm_bounds (a b : ℝ) (_hab : a ≤ b) (N : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : PositiveRealExponentialDecay univ,
      let F := mellin (fun t ↦ f.val (Real.log t))
      let w := (intervalSobolevENorm volume id (Icc a b) (2 * (N : ℝ)) f.val).toReal
      let q := fun σ : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
        (eLpNorm (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2 volume).toReal
      (∀ σ ∈ ({a, b} : Set ℝ), ∀ k ≤ N,
        MemLp (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint σ y)) 2 volume) ∧
        w ≤ C * (q a + q b) ∧ q a + q b ≤ D * w := by
  let C := Real.sqrt (2 ^ N / (2 * Real.pi))
  let D := Real.sqrt (4 * Real.pi)
  let B := Real.sqrt ((2 : ℝ) ^ N)
  refine ⟨C * B, (2 * (N + 1 : ℕ) : ℝ) * D, by dsimp [C, B]; positivity, by dsimp [D]; positivity, ?_⟩
  intro f F w q
  let σ : Bool → ℝ := fun i ↦ if i then b else a
  let T := scalarTraceFamily σ N univ (fun _ ↦ trivial) volume
  let v := T f
  have hk (d : ℝ) (k : ℕ) : MemLp (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint d y)) 2 volume :=
    ((scalarMomentTrace univ ⟨d, trivial⟩ k f).memLp 2 volume).ae_eq (ae_of_all _ fun y ↦
      scalarMomentTrace_apply isOpen_univ _ _ _ y)
  refine ⟨fun d _ k _ ↦ hk d k, ?_⟩
  obtain ⟨j, _, _, hj⟩ := scalarIntervalSobolev_dense_prev a b (2 * (N : ℝ)) _hab (by positivity)
    univ isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨hC, hD⟩ := scalarTraceFamily_interval_bounds a b N (mem_univ _) (mem_univ _) f (j f) (hj f)
  have hw : w = ‖j f‖ := by
    obtain ⟨_, hnorm⟩ := scalarIntervalSobolev_norm a b (2 * (N : ℝ)) _hab (by positivity) f
    dsimp [w]
    rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      (weightedL2_norm_eq volume (continuous_intervalSobolevDensity' _ _ _).measurable
        (intervalSobolevDensity_pos _ _ _) (j f)).2]
    apply congrArg Real.sqrt
    exact integral_congr_ae ((hj f).mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2 * _) hx.symm)
  let q₀ (i : Bool) (k : Fin (N + 1)) :=
    (eLpNorm (fun y : ℝ ↦ iteratedDeriv (k : ℕ) F (verticalPoint (σ i) y)) 2 volume).toReal
  have hq (i : Bool) : q (σ i) = ∑ k, q₀ i k := by
    exact (Fin.sum_univ_eq_sum_range (fun k ↦
      (eLpNorm (fun y : ℝ ↦ iteratedDeriv k F (verticalPoint (σ i) y)) 2 volume).toReal) _).symm
  have hqsum : q a + q b = ∑ i : Bool, ∑ k, q₀ i k := by
    rw [Fintype.sum_bool, ← hq false, ← hq true]
    exact add_comm _ _
  have hn (i : Bool) (k : Fin (N + 1)) : ‖v i k‖ = Real.sqrt (N.choose k) * q₀ i k := by
    rw [Lp.norm_def, eLpNorm_congr_ae (scalarTraceFamily_rep σ N isOpen_univ (fun _ ↦ trivial) volume f i k)]
    change (eLpNorm ((Real.sqrt (N.choose k) : ℂ) • _) 2 volume).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hlarge (i : Bool) (k : Fin (N + 1)) : q₀ i k ≤ ‖v i k‖ := by
    rw [hn]
    apply le_mul_of_one_le_left ENNReal.toReal_nonneg
    exact Real.one_le_sqrt.mpr (by
      exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)))
  have hsmall (i : Bool) (k : Fin (N + 1)) : ‖v i k‖ ≤ B * q₀ i k := by
    rw [hn]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_le_two_pow N k)
  change ‖j f‖ ≤ C * ‖v‖ at hC
  change ‖v‖ ≤ D * ‖j f‖ at hD
  rw [hw, hqsum]
  constructor
  · have hv := (piLp_norm_le_sum v).trans (Finset.sum_le_sum fun i _ ↦ piLp_norm_le_sum (v i))
    have hsum : (∑ i : Bool, ∑ k, ‖v i k‖) ≤ B * ∑ i : Bool, ∑ k, q₀ i k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hsmall i k
    exact hC.trans ((mul_le_mul_of_nonneg_left (hv.trans hsum) (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  · calc
      _ ≤ ∑ i : Bool, ∑ _k : Fin (N + 1), ‖v‖ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
          fun k _ ↦ (hlarge i k).trans ((PiLp.norm_apply_le (v i) k).trans (PiLp.norm_apply_le v i))
      _ = (2 * (N + 1 : ℕ) : ℝ) * ‖v‖ := by simp [two_mul, add_mul]; ring
      _ ≤ (2 * (N + 1 : ℕ) : ℝ) * (D * ‖j f‖) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
/-- Paper: Definition 10.2.2.1, p. 565. A nonempty compact subinterval of the base,
specified by its ordered endpoints. Equal endpoints give a singleton. -/
structure SobolevSubinterval (I : Set ℝ) where
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  subset : Icc left right ⊆ I

/-- Paper: Definition 10.2.2.1, p. 565. Complete the test functions simultaneously in
the weighted L² norm for every compact subinterval. The product has its product topology.
The same construction with canonical Haar measure gives Definition 10.2.2.9. -/
def intervalSobolevFamily {X : Type*} [MeasurableSpace X] (μ : Measure X) (r : X → ℝ)
    (I : Set ℝ) (s : ℝ) (tests : Set (X → ℂ)) :
    Submodule ℂ (∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s) :=
  (Submodule.span ℂ {u | ∃ f ∈ tests, ∀ K : SobolevSubinterval I,
    (u K : X → ℂ) =ᵐ[μ] f}).topologicalClosure

instance instCompleteSpaceIntervalSobolevFamily {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (I : Set ℝ) (s : ℝ) (tests : Set (X → ℂ)) :
    CompleteSpace (intervalSobolevFamily μ r I s tests) := by
  unfold intervalSobolevFamily
  infer_instance

/-- Paper: Definition 10.2.2.1, p. 565. The scalar compact-family completion uses
the log profiles of entire exponential-decay tests as its dense subspace. -/
def scalarIntervalSobolevFamily (I : Set ℝ) (s : ℝ) :=
  intervalSobolevFamily volume id I s (range fun f : PositiveRealExponentialDecay univ ↦ f.val)

instance instCompleteSpaceScalarIntervalSobolevFamily (I : Set ℝ) (s : ℝ) :
    CompleteSpace (scalarIntervalSobolevFamily I s) := by
  unfold scalarIntervalSobolevFamily
  infer_instance

/-- A larger compact interval gives a stronger weighted norm, with the same representative. -/
private theorem intervalSobolev_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X → ℝ) (hr : Measurable r) (s : ℝ) {a b c d : ℝ}
    (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) :
    ∃ L : CompactIntervalSobolev μ r c d s →L[ℂ] CompactIntervalSobolev μ r a b s,
      ∀ f, ‖L f‖ ≤ ‖f‖ ∧ (L f : X → ℂ) =ᵐ[μ] f := by
  obtain ⟨L, hL⟩ := weightedL2_multiply μ
    ((continuous_intervalSobolevDensity' c d s).measurable.comp hr)
    ((continuous_intervalSobolevDensity' a b s).measurable.comp hr)
    (fun x ↦ intervalSobolevDensity_pos c d s (r x))
    (fun x ↦ intervalSobolevDensity_pos a b s (r x)) (fun _ ↦ 1) measurable_const
    (fun x ↦ by
      simp only [norm_one, one_pow, one_mul]
      unfold intervalSobolevDensity
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rcases le_total 0 (r x) with hx | hx
      · apply max_le <;> apply le_max_of_le_right <;> apply Real.exp_le_exp.mpr
        · exact mul_le_mul_of_nonneg_right (by linarith) hx
        · exact mul_le_mul_of_nonneg_right (by linarith) hx
      · apply max_le <;> apply le_max_of_le_left <;> apply Real.exp_le_exp.mpr
        · exact mul_le_mul_of_nonpos_right (by linarith) hx
        · exact mul_le_mul_of_nonpos_right (by linarith) hx)
  exact ⟨L, fun f ↦ ⟨(hL f).1, (hL f).2.mono fun x hx ↦ hx.trans (mul_one _)⟩⟩

/-- Compatibility of restriction holds on the entire closure of the common test profiles. -/
private theorem intervalSobolevFamily_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X → ℝ) (I : Set ℝ) (s : ℝ) (tests : Set (X → ℂ)) (K L : SobolevSubinterval I)
    (R : CompactIntervalSobolev μ r K.left K.right s →L[ℂ]
      CompactIntervalSobolev μ r L.left L.right s)
    (hR : ∀ f, (R f : X → ℂ) =ᵐ[μ] f)
    (u : intervalSobolevFamily μ r I s tests) :
    R (u.val K) = u.val L := by
  let A := ∀ J : SobolevSubinterval I, CompactIntervalSobolev μ r J.left J.right s
  let S : Submodule ℂ A := LinearMap.eqLocus
    (R.toLinearMap.comp (LinearMap.proj K)) (LinearMap.proj L)
  have hc : IsClosed (S : Set A) := isClosed_eq
    (R.continuous.comp (continuous_apply K)) (continuous_apply L)
  have hsub : intervalSobolevFamily μ r I s tests ≤ S := by
    apply Submodule.topologicalClosure_minimal _ _ hc
    apply Submodule.span_le.mpr
    rintro v ⟨f, -, hv⟩
    change R (v K) = v L
    exact Lp.ext ((withDensity_absolutelyContinuous μ _).ae_eq ((hR (v K)).trans ((hv K).trans (hv L).symm)))
  exact hsub u.property

/-- The compact subintervals of a nonempty interval form a directed family. -/
private theorem sobolevSubinterval_directed {I : Set ℝ} (hI : OrdConnected I) :
    Directed (fun K L : SobolevSubinterval I ↦ L.left ≤ K.left ∧ K.right ≤ L.right) id := by
  intro K L
  have hleft : min K.left L.left ∈ I :=
    min_rec' (· ∈ I) (K.subset (left_mem_Icc.mpr K.ordered)) (L.subset (left_mem_Icc.mpr L.ordered))
  have hright : max K.right L.right ∈ I :=
    max_rec' (· ∈ I) (K.subset (right_mem_Icc.mpr K.ordered)) (L.subset (right_mem_Icc.mpr L.ordered))
  exact ⟨⟨_, _, (min_le_left _ _).trans (K.ordered.trans (le_max_left _ _)), hI.out hleft hright⟩,
    ⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩

/-- Finite sets of coordinate conditions can be checked inside one compact interval. -/
private theorem scalarIntervalSobolevFamily_mem {I : Set ℝ} (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (v : ∀ K : SobolevSubinterval I, CompactIntervalSobolev volume id K.left K.right s)
    (hv : ∀ K L, (v K : ℝ → ℂ) =ᵐ[volume] v L) :
    v ∈ scalarIntervalSobolevFamily I s := by
  classical
  let A := ∀ K : SobolevSubinterval I, CompactIntervalSobolev volume id K.left K.right s
  let S : Set A := {u | ∃ f : PositiveRealExponentialDecay univ, ∀ K : SobolevSubinterval I,
    (u K : ℝ → ℂ) =ᵐ[volume] f.val}
  have hS : S ⊆ (scalarIntervalSobolevFamily I s : Set A) := by
    rintro u ⟨f, hf⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f.val, ⟨f, rfl⟩, hf⟩)
  apply (closure_minimal hS (Submodule.isClosed_topologicalClosure _))
  rw [mem_closure_iff]
  intro U hU hvU
  obtain ⟨F, p, hp, hpU⟩ := isOpen_pi_iff.mp hU v hvU
  obtain ⟨c, hc⟩ := hne
  let : Nonempty (SobolevSubinterval I) := ⟨⟨c, c, le_rfl, by simpa using hc⟩⟩
  let rel (K L : SobolevSubinterval I) := L.left ≤ K.left ∧ K.right ≤ L.right
  let : IsTrans (SobolevSubinterval I) rel := ⟨fun _ _ _ h₁ h₂ ↦
    ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩⟩
  obtain ⟨K, hK⟩ := (sobolevSubinterval_directed hconn).finset_le F
  choose j _ hd hj using fun L : SobolevSubinterval I ↦
    scalarIntervalSobolev_dense_prev L.left L.right s L.ordered hs univ
      isOpen_univ ordConnected_univ (subset_univ _)
  have hneigh : ∀ L ∈ F, {z | ∃ R : CompactIntervalSobolev volume id K.left K.right s →L[ℂ]
          CompactIntervalSobolev volume id L.left L.right s,
        (∀ f, (R f : ℝ → ℂ) =ᵐ[volume] f) ∧ R z ∈ p L} ∈ 𝓝 (v K) := by
    intro L hLF
    obtain ⟨R, hR⟩ := intervalSobolev_restrict volume id measurable_id s L.ordered
      (hK L hLF).1 (hK L hLF).2
    have hRv : R (v K) = v L := Lp.ext
      ((withDensity_absolutelyContinuous volume _).ae_eq ((hR (v K)).2.trans (hv K L)))
    have hq : R ⁻¹' p L ∈ 𝓝 (v K) :=
      R.continuous.continuousAt.preimage_mem_nhds ((hp L hLF).1.mem_nhds (hRv.symm ▸ (hp L hLF).2) :
        p L ∈ 𝓝 (R (v K)))
    exact mem_of_superset hq (fun z hz ↦ ⟨R, fun f ↦ (hR f).2, hz⟩)
  have hN := (Filter.biInter_finset_mem F).mpr hneigh
  obtain ⟨_, hf, ⟨f, rfl⟩⟩ := mem_closure_iff_nhds.mp (hd K (v K)) _ hN
  let w : A := fun L ↦ j L f
  refine ⟨w, hpU ?_, ⟨f, fun L ↦ hj L f⟩⟩
  intro L hLF
  obtain ⟨R, hR, hRw⟩ := (Set.mem_iInter₂.mp hf) L hLF
  have he : R (j K f) = j L f := Lp.ext
    ((withDensity_absolutelyContinuous volume _).ae_eq ((hR _).trans ((hj K f).trans (hj L f).symm)))
  change j L f ∈ p L
  exact he ▸ hRw

/-- Paper: Lemma 10.2.2.2(1), p. 565. Tests on every containing open interval
embed densely in the simultaneous completion with their original log profiles. -/
theorem scalarIntervalSobolev_dense (I J : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J) :
    ∃ j : PositiveRealExponentialDecay J →L[ℂ] scalarIntervalSobolevFamily I s,
      Injective j ∧ DenseRange j ∧ ∀ f K, ((j f).val K : ℝ → ℂ) =ᵐ[volume] f.val := by
  let W := scalarIntervalSobolevFamily I s
  choose j hj hd hr using fun K : SobolevSubinterval I ↦
    scalarIntervalSobolev_dense_prev K.left K.right s K.ordered hs J hJ hJconn (K.subset.trans hIJ)
  let L := ContinuousLinearMap.pi j
  have hL (f : PositiveRealExponentialDecay J) : L f ∈ W :=
    scalarIntervalSobolevFamily_mem hconn hne s hs (L f)
      (fun K K' ↦ (hr K f).trans (hr K' f).symm)
  let T := L.codRestrict W hL
  obtain ⟨c, hc⟩ := hne
  let K₀ : SobolevSubinterval I := ⟨c, c, le_rfl, by simpa using hc⟩
  have hi : Injective T := fun f g h ↦ hj K₀ (congrArg (fun u : W ↦ u.val K₀) h)
  refine ⟨T, hi, ?_, fun f K ↦ hr K f⟩
  let B := T.range.map W.subtype
  have hB : (B : Set _) = Subtype.val '' range T := by
    ext v
    rfl
  have hcl := Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image (range T)
  intro u
  rw [hcl]
  change u.val ∈ closure (Subtype.val '' range T)
  rw [← hB]
  change u.val ∈ B.topologicalClosure
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _) u.property
  apply Submodule.span_le.mpr
  rintro v ⟨_, ⟨f, rfl⟩, hv⟩
  let g : PositiveRealExponentialDecay J :=
    ⟨f.val, (Submodule.mem_iInf _).2 fun c ↦
      (Submodule.mem_iInf _).1 f.property ⟨c, mem_univ _⟩⟩
  apply Submodule.le_topologicalClosure B
  change v ∈ (B : Set _)
  rw [hB]
  refine ⟨T g, ⟨g, rfl⟩, funext fun K ↦ ?_⟩
  exact Lp.ext ((withDensity_absolutelyContinuous volume _).ae_eq ((hr K g).trans (hv K).symm))

/-- Paper: Lemma 10.2.2.2(1), p. 565. The completed compact-interval coordinates
are the weighted L² classes of one measurable logarithmic profile. -/
theorem scalarIntervalSobolevFamily_representative (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (u : scalarIntervalSobolevFamily I s) :
    ∃ f : ℝ → ℂ, Measurable f ∧ ∀ K, (u.val K : ℝ → ℂ) =ᵐ[volume] f := by
  obtain ⟨c, hc⟩ := hne
  let K₀ : SobolevSubinterval I := ⟨c, c, le_rfl, by simpa using hc⟩
  refine ⟨u.val K₀, (Lp.stronglyMeasurable _).measurable, fun K ↦ ?_⟩
  obtain ⟨D, hK, hK₀⟩ := sobolevSubinterval_directed hconn K K₀
  obtain ⟨R, hR⟩ := intervalSobolev_restrict volume id measurable_id s K.ordered hK.1 hK.2
  obtain ⟨R₀, hR₀⟩ := intervalSobolev_restrict volume id measurable_id s K₀.ordered hK₀.1 hK₀.2
  have he := intervalSobolevFamily_restrict volume id I s _ D K R (fun f ↦ (hR f).2) u
  have he₀ := intervalSobolevFamily_restrict volume id I s _ D K₀ R₀ (fun f ↦ (hR₀ f).2) u
  rw [← he, ← he₀]
  exact ((hR _).2).trans ((hR₀ _).2).symm

/-- Paper: Definition 10.2.2.1, p. 565. For a compact base, projection to that
compact interval identifies the entire family completion with its weighted Hilbert space. -/
theorem scalarIntervalSobolevFamily_compact (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    let D : SobolevSubinterval (Icc a b) := ⟨a, b, hab, Subset.rfl⟩
    ∃ T : scalarIntervalSobolevFamily (Icc a b) s ≃L[ℂ] CompactIntervalSobolev volume id a b s,
      ∀ u, T u = u.val D := by
  intro D
  let W := scalarIntervalSobolevFamily (Icc a b) s
  let E := CompactIntervalSobolev volume id a b s
  have hend (K : SobolevSubinterval (Icc a b)) : a ≤ K.left ∧ K.right ≤ b :=
    ⟨(K.subset (left_mem_Icc.mpr K.ordered)).1, (K.subset (right_mem_Icc.mpr K.ordered)).2⟩
  choose R hR using fun K : SobolevSubinterval (Icc a b) ↦
    intervalSobolev_restrict volume id measurable_id s K.ordered (hend K).1 (hend K).2
  let A := ContinuousLinearMap.pi R
  let q : E →L[ℂ] W := A.codRestrict W (fun f ↦
    scalarIntervalSobolevFamily_mem ordConnected_Icc ⟨a, left_mem_Icc.mpr hab⟩ s hs (A f)
      (fun K L ↦ ((hR K f).2).trans ((hR L f).2).symm))
  let p : W →L[ℂ] E := (ContinuousLinearMap.proj D).comp W.subtypeL
  have hp (u : E) : p (q u) = u :=
    Lp.ext ((withDensity_absolutelyContinuous volume _).ae_eq (hR D u).2)
  have hq (u : W) : q (p u) = u := by
    apply Subtype.ext
    funext K
    exact intervalSobolevFamily_restrict volume id (Icc a b) s _ D K (R K)
      (fun f ↦ (hR K f).2) u
  let e : W ≃L[ℂ] E :=
    { p.toLinearMap with
      invFun := q
      left_inv := hq
      right_inv := hp
      continuous_toFun := p.continuous
      continuous_invFun := q.continuous }
  exact ⟨e, fun _ ↦ rfl⟩

/-- Paper: Definition 10.2.2.1, p. 565. Restriction to any cofinal sequence of
compact subintervals induces the topology of the full completion. -/
theorem intervalSobolevFamily_cofinal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X → ℝ) (hr : Measurable r) (I : Set ℝ) (s : ℝ) (tests : Set (X → ℂ))
    (K : ℕ → SobolevSubinterval I)
    (hK : ∀ L : SobolevSubinterval I, ∃ n, (K n).left ≤ L.left ∧ L.right ≤ (K n).right) :
    Topology.IsInducing (fun u : intervalSobolevFamily μ r I s tests ↦ fun n ↦ u.val (K n)) := by
  let W := intervalSobolevFamily μ r I s tests
  let A := ∀ L : SobolevSubinterval I, CompactIntervalSobolev μ r L.left L.right s
  choose n hn using hK
  choose R hR using fun L : SobolevSubinterval I ↦
    intervalSobolev_restrict μ r hr s L.ordered (hn L).1 (hn L).2
  let P (u : W) := fun n ↦ u.val (K n)
  let Q (v : ∀ n, CompactIntervalSobolev μ r (K n).left (K n).right s) : A :=
    fun L ↦ R L (v (n L))
  have hP : Continuous P := continuous_pi fun n ↦ (continuous_apply (K n)).comp continuous_subtype_val
  have hQ : Continuous Q := continuous_pi fun L ↦ (R L).continuous.comp (continuous_apply (n L))
  have hQP : Q ∘ P = (Subtype.val : W → A) := by
    funext u L
    exact intervalSobolevFamily_restrict μ r I s tests (K (n L)) L (R L)
      (fun f ↦ (hR L f).2) u
  exact Topology.IsInducing.of_comp hP hQ (hQP.symm ▸ Topology.IsInducing.subtypeVal)

/-- Paper: Lemma 10.2.2.2(3), p. 565. A cofinal sequence starting at the finite
endpoint generates the topology of the right half-line. -/
theorem scalarIntervalSobolev_enorm_Ici (a s : ℝ) (hs : 0 ≤ s) (c : ℕ → ℝ)
    (hside : ∀ n, a ≤ c n) (hzero : c 0 = a) (hcof : ∀ d : ℝ, ∃ n, d ≤ c n) :
    let K : ℕ → SobolevSubinterval (Ici a) := fun n ↦ ⟨a, c n, hside n, fun _ hx ↦ hx.1⟩
    Topology.IsInducing (fun u : scalarIntervalSobolevFamily (Ici a) s ↦ fun n ↦ u.val (K n)) := by
  intro K
  apply intervalSobolevFamily_cofinal volume id measurable_id (Ici a) s _ K
  intro D
  obtain ⟨n, hn⟩ := hcof D.right
  exact ⟨n, D.subset (left_mem_Icc.mpr D.ordered), hn⟩

/-- Paper: Lemma 10.2.2.2(3), p. 565. A cofinal sequence starting at the finite
endpoint generates the topology of the left half-line. -/
theorem scalarIntervalSobolev_enorm_Iic (b s : ℝ) (hs : 0 ≤ s) (c : ℕ → ℝ)
    (hside : ∀ n, c n ≤ b) (hzero : c 0 = b) (hcof : ∀ d : ℝ, ∃ n, c n ≤ d) :
    let K : ℕ → SobolevSubinterval (Iic b) := fun n ↦ ⟨c n, b, hside n, fun _ hx ↦ hx.2⟩
    Topology.IsInducing (fun u : scalarIntervalSobolevFamily (Iic b) s ↦ fun n ↦ u.val (K n)) := by
  intro K
  apply intervalSobolevFamily_cofinal volume id measurable_id (Iic b) s _ K
  intro D
  obtain ⟨n, hn⟩ := hcof D.left
  exact ⟨n, hn, D.subset (right_mem_Icc.mpr D.ordered)⟩

/-- On the nonnegative axis the right endpoint controls the interval weight, and on the
negative axis the left endpoint does. -/
private theorem intervalSobolev_glue (s : ℝ) {a b c d : ℝ}
    (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) :
    ∃ L : CompactIntervalSobolev volume id c c s × CompactIntervalSobolev volume id d d s →L[ℂ]
        CompactIntervalSobolev volume id a b s,
      ∀ f g, (L (f, g) : ℝ → ℂ) =ᵐ[volume] fun x ↦ if 0 ≤ x then g x else f x := by
  let A := Iio (0 : ℝ)
  let B := Ici (0 : ℝ)
  let ρ (a b : ℝ) := intervalSobolevDensity a b s
  have hρ (a b : ℝ) := (continuous_intervalSobolevDensity' a b s).measurable
  have hp (a b x : ℝ) := intervalSobolevDensity_pos a b s x
  have hleft : ∀ x : ℝ, ‖A.indicator (fun _ : ℝ ↦ (1 : ℂ)) x‖ ^ 2 * ρ a b x ≤ ρ c c x := by
    intro x
    by_cases hx : x ∈ A
    · have hx' : x ≤ 0 := (show x < 0 from hx).le
      rw [indicator_of_mem hx, norm_one, one_pow, one_mul]
      dsimp only [ρ, intervalSobolevDensity]
      rw [max_self]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply max_le <;> apply Real.exp_le_exp.mpr <;>
        exact mul_le_mul_of_nonpos_right (by linarith) hx'
    · simpa only [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul] using (hp c c x).le
  have hright : ∀ x : ℝ, ‖B.indicator (fun _ : ℝ ↦ (1 : ℂ)) x‖ ^ 2 * ρ a b x ≤ ρ d d x := by
    intro x
    by_cases hx : x ∈ B
    · have hx' : 0 ≤ x := hx
      rw [indicator_of_mem hx, norm_one, one_pow, one_mul]
      dsimp only [ρ, intervalSobolevDensity]
      rw [max_self]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply max_le <;> apply Real.exp_le_exp.mpr <;>
        exact mul_le_mul_of_nonneg_right (by linarith) hx'
    · simpa only [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul] using (hp d d x).le
  obtain ⟨L, hL⟩ := weightedL2_multiply volume (hρ c c) (hρ a b) (hp c c) (hp a b)
    (A.indicator (fun _ ↦ 1)) (measurable_const.indicator measurableSet_Iio) hleft
  obtain ⟨R, hR⟩ := weightedL2_multiply volume (hρ d d) (hρ a b) (hp d d) (hp a b)
    (B.indicator (fun _ ↦ 1)) (measurable_const.indicator measurableSet_Ici) hright
  refine ⟨L.comp (ContinuousLinearMap.fst _ _ _) + R.comp (ContinuousLinearMap.snd _ _ _), fun f g ↦ ?_⟩
  have ha := withDensity_absolutelyContinuous' (hρ a b).ennreal_ofReal.aemeasurable
    (ae_of_all volume fun x ↦ (ENNReal.ofReal_pos.mpr (hp a b x)).ne')
  filter_upwards [(hL f).2, (hR g).2, ha.ae_eq (Lp.coeFn_add (L f) (R g))] with x hl hr h
  change (L f + R g) x = _
  rw [h, Pi.add_apply, hl, hr]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, indicator_of_notMem (show x ∉ A from not_lt.mpr hx),
      indicator_of_mem (show x ∈ B from hx), mul_zero, mul_one, zero_add]
  · rw [ite_eq_right hx, indicator_of_mem (show x ∈ A from lt_of_not_ge hx),
      indicator_of_notMem (show x ∉ B from hx), mul_one, mul_zero, add_zero]

/-- The unnormalized derivative traces on a single line induce its physical L² topology. -/
private theorem scalarLineSobolev_derivative_coordinates (b : ℝ) (N : ℕ) :
    ∃ T : ScalarLineSobolev b N →L[ℂ] (Fin (N+1) → Lp ℂ 2 (volume : Measure ℝ)),
      Topology.IsInducing T ∧
      ∀ (f : PositiveRealExponentialDecay univ) (u : ScalarLineSobolev b N),
        (u : ℝ → ℂ) =ᵐ[volume] f.val → ∀ k : Fin (N+1),
        (T u k : ℝ → ℂ) =ᵐ[volume] fun y ↦
          iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint b y) := by
  let V : Fin (N+1) → Type := fun _ ↦ Lp ℂ 2 (volume : Measure ℝ)
  let P := PiLp 2 (fun _ : Unit ↦ PiLp 2 V)
  let σ : Unit → ℝ := fun _ ↦ b
  let L : PositiveRealExponentialDecay univ →ₗ[ℂ] P :=
    scalarTraceFamily σ N univ (fun _ ↦ trivial) volume
  obtain ⟨j, _, hd, hj⟩ := scalarLineSobolev_dense b N
  let c := Real.sqrt (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let L₀ := ((c⁻¹ : ℝ) : ℂ) • L
  have hn (f : PositiveRealExponentialDecay univ) : ‖L₀ f‖ = ‖j f‖ := by
    have hEnergy : ‖L f‖ ^ 2 = (2 * Real.pi) * ‖j f‖ ^ 2 := by
      rw [(hj f).2.2, Real.sq_sqrt (integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (lineSobolevDensity_pos b N x).le)]
      have h := scalarTraceFamily_energy σ N (fun _ ↦ mem_univ _) volume 1 zero_le_one (by simp) f
      simpa only [Fintype.sum_unique, one_mul] using h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖((c⁻¹ : ℝ) : ℂ) • L f‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_pow,
      inv_pow, hEnergy, show c ^ 2 = 2 * Real.pi from Real.sq_sqrt (by positivity),
      ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]
  let M := L₀.extendOfIsometry (e := j.toLinearMap) hd hn
  have hM (f : PositiveRealExponentialDecay univ) : M (j f) = L₀ f :=
    LinearMap.extendOfIsometry_eq _ hd hn f
  let d (k : Fin (N+1)) : ℂ := (c : ℂ) / (Real.sqrt (N.choose k) : ℂ)
  have hchoose (k : Fin (N+1)) : 0 < Real.sqrt (N.choose k) :=
    Real.sqrt_pos_of_pos (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))
  have hd₀ (k : Fin (N+1)) : d k ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.ofReal_ne_zero.mpr (hchoose k).ne')
  let T : ScalarLineSobolev b N →L[ℂ] (∀ k, V k) :=
    ContinuousLinearMap.pi (fun k ↦ d k •
      ⟨{ toFun := fun u ↦ M u () k
         map_add' := fun u v ↦ by rw [map_add]; rfl
         map_smul' := fun t u ↦ by rw [map_smul]; rfl },
        (PiLp.continuous_apply 2 _ k).comp ((PiLp.continuous_apply 2 _ ()).comp M.continuous)⟩)
  let Q (u : ∀ k, V k) : P := WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 fun k ↦ (d k)⁻¹ • u k)
  have hQ : Continuous Q := (PiLp.homeomorph 2 _).symm.continuous.comp
    (continuous_pi fun _ ↦ (PiLp.homeomorph 2 _).symm.continuous.comp
      (continuous_pi fun k ↦ (continuous_apply k).const_smul ((d k)⁻¹)))
  have hQT : Q ∘ T = M := by
    funext u
    ext i k : 2
    cases i
    change (d k)⁻¹ • (d k • M u () k) = _
    rw [smul_smul, inv_mul_cancel₀ (hd₀ k), one_smul]
  refine ⟨T, Topology.IsInducing.of_comp T.continuous hQ (hQT.symm ▸ M.isometry.isUniformInducing.isInducing), ?_⟩
  intro f u hu k
  have he : u = j f := Lp.ext ((withDensity_absolutelyContinuous volume _).ae_eq (hu.trans (hj f).1.symm))
  subst u
  change (d k • (M (j f) () k) : Lp ℂ 2 volume) =ᵐ[volume] _
  rw [hM]
  have hr := scalarTraceFamily_rep σ N isOpen_univ (fun _ ↦ trivial) volume f () k
  have h₀ : L₀ f () k = ((c⁻¹ : ℝ) : ℂ) • L f () k := rfl
  rw [h₀, smul_smul]
  filter_upwards [Lp.coeFn_smul (d k * ((c⁻¹ : ℝ) : ℂ)) (L f () k), hr] with y h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, ← mul_assoc]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hk' : (Real.sqrt (N.choose k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hchoose k).ne'
  simp only [d, Complex.ofReal_inv]
  change ((c : ℂ) / (Real.sqrt (N.choose k) : ℂ) * ((c : ℂ)⁻¹) *
      (Real.sqrt (N.choose k) : ℂ)) * _ = _
  rw [show (c : ℂ) / (Real.sqrt (N.choose k) : ℂ) * ((c : ℂ)⁻¹) *
      (Real.sqrt (N.choose k) : ℂ) = 1 from by field_simp]
  exact one_mul _

/-- Paper: Lemma 10.2.2.2(3), p. 565. In even degree, line and derivative indices
vary independently. A family of lines controlling both endpoints of every compact
subinterval gives the physical topology through its unnormalized vertical derivative traces. -/
theorem scalarIntervalSobolevFamily_derivative_topology (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (N : ℕ) (c : ℕ → I)
    (hc : ∀ D : SobolevSubinterval I, ∃ i j, (c i).val ≤ D.left ∧ D.right ≤ (c j).val) :
    let W := scalarIntervalSobolevFamily I (2 * (N : ℝ))
    ∃ T : W →L[ℂ] (ℕ → Fin (N+1) → Lp ℂ 2 (volume : Measure ℝ)), Topology.IsInducing T ∧
      ∀ (f : PositiveRealExponentialDecay univ) (u : W), (∀ D, (u.val D : ℝ → ℂ) =ᵐ[volume] f.val) →
      ∀ j (k : Fin (N+1)), (T u j k : ℝ → ℂ) =ᵐ[volume] fun y ↦
        iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint (c j) y) := by
  intro W
  let S (j : ℕ) : SobolevSubinterval I := ⟨c j, c j, le_rfl, by simp⟩
  -- The line weight equality is a constant equality of measures, so cast the whole linear
  -- structure by stating the coordinate map with the singleton weight.
  have hW (j : ℕ) : intervalSobolevMeasure volume id (S j).left (S j).right (2 * (N : ℝ)) =
      (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (lineSobolevDensity (c j) N x)) := by
    change (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (intervalSobolevDensity (c j) (c j)
      (2 * (N : ℝ)) x)) = _
    simp only [lineSobolevDensity_le_interval]
  let X (j : ℕ) := CompactIntervalSobolev volume id (S j).left (S j).right (2 * (N : ℝ))
  have C (j : ℕ) : ∃ T' : X j →L[ℂ] (Fin (N+1) → Lp ℂ 2 (volume : Measure ℝ)),
      Topology.IsInducing T' ∧ ∀ (f : PositiveRealExponentialDecay univ) (u : X j),
        (u : ℝ → ℂ) =ᵐ[volume] f.val → ∀ k : Fin (N+1), (T' u k : ℝ → ℂ) =ᵐ[volume]
          fun y ↦ iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint (c j) y) := by
    let P (μ : Measure ℝ) : Prop :=
      ∃ T' : Lp ℂ 2 μ →L[ℂ] (Fin (N+1) → Lp ℂ 2 (volume : Measure ℝ)),
        Topology.IsInducing T' ∧ ∀ (f : PositiveRealExponentialDecay univ) (u : Lp ℂ 2 μ),
          (u : ℝ → ℂ) =ᵐ[volume] f.val → ∀ k : Fin (N+1), (T' u k : ℝ → ℂ) =ᵐ[volume]
            fun y ↦ iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t))) (verticalPoint (c j) y)
    have h : P (volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity (c j) N x)) :=
      scalarLineSobolev_derivative_coordinates (c j) N
    change P (intervalSobolevMeasure volume id (S j).left (S j).right (2 * (N : ℝ)))
    exact (hW j).symm ▸ h
  choose L hL hrep' using C
  let p : W →L[ℂ] ∀ j, X j := ContinuousLinearMap.pi
    (fun j ↦ (ContinuousLinearMap.proj (S j)).comp W.subtypeL)
  choose i j hij using hc
  choose R hR using fun K : SobolevSubinterval I ↦
    intervalSobolev_glue (2 * (N : ℝ)) K.ordered (hij K).1 (hij K).2
  let Q (u : ∀ j, X j) := fun K ↦ R K (u (i K), u (j K))
  have hQ : Continuous Q := continuous_pi fun K ↦
    (R K).continuous.comp ((continuous_apply (i K)).prodMk (continuous_apply (j K)))
  have hQp : Q ∘ p = (Subtype.val : W → _) := by
    funext u K
    obtain ⟨f, -, hf⟩ := scalarIntervalSobolevFamily_representative I hI hconn hne (2 * (N : ℝ)) (by positivity) u
    apply Lp.ext
    apply (withDensity_absolutelyContinuous volume _).ae_eq
    filter_upwards [hR K (u.val (S (i K))) (u.val (S (j K))), hf K, hf (S (i K)), hf (S (j K))] with x h₁ h₂ h₃ h₄
    change R K (u.val (S (i K)), u.val (S (j K))) x = _
    rw [h₁, h₂, h₃, h₄, ite_self]
  let A : W →L[ℂ] (ℕ → Fin (N+1) → Lp ℂ 2 (volume : Measure ℝ)) :=
    ContinuousLinearMap.pi (fun n ↦ (L n).comp ((ContinuousLinearMap.proj n).comp p))
  refine ⟨A, ?_, fun f u hu n k ↦ hrep' n f (u.val (S n)) (hu _) k⟩
  exact (Topology.IsInducing.piMap hL).comp
    (Topology.IsInducing.of_comp p.continuous hQ (hQp.symm ▸ Topology.IsInducing.subtypeVal))

/-- Paper: Definition 10.2.2.1, p. 565. A nonzero compactly supported test on the
positive log axis has infinite supremum of the right-half-line family. -/
theorem scalarIntervalSobolev_enorm_Ici_eq_top (a s : ℝ) (_hs : 0 ≤ s)
    (f : PositiveRealExponentialDecay univ) (_hf : f.val ≠ 0)
    (_hcompact : HasCompactSupport f.val) (_hsupport : tsupport f.val ⊆ Ioi 0) :
    intervalSobolevENorm volume id (Ici a) s f.val = ∞ := by
  have hcont : Continuous f.val := by
    have h : ⇑(logExponentialDecayTwist univ ⟨0, mem_univ 0⟩ f) = f.val := by
      funext x
      simpa only [Subtype.coe_mk, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
        logExponentialDecayTwist_apply univ ⟨0, mem_univ (0 : ℝ)⟩ f x
    rw [← h]
    exact SchwartzMap.continuous _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f.val x₀ ≠ 0 := by
    by_contra h
    exact _hf (funext fun x ↦ not_not.1 fun hx ↦ h ⟨x, hx⟩)
  have hx₀pos : 0 < x₀ := _hsupport (subset_tsupport _ hx₀)
  obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, 0 < c ∧ c < ‖f.val x₀‖ :=
    ⟨_, half_pos (norm_pos_iff.2 hx₀), half_lt_self (norm_pos_iff.2 hx₀)⟩
  -- An open set of positive measure on which `f` and the coordinate stay away from zero.
  obtain ⟨U, hUo, hx₀U, hUc, hUx⟩ : ∃ U : Set ℝ, IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, c < ‖f.val x‖) ∧ ∀ x ∈ U, x₀ / 2 < x :=
    ⟨{x | c < ‖f.val x‖} ∩ Ioi (x₀ / 2), (isOpen_lt continuous_const hcont.norm).inter isOpen_Ioi,
      ⟨hcx, half_lt_self hx₀pos⟩, fun x hx ↦ hx.1, fun x hx ↦ hx.2⟩
  have hUpos : volume U ≠ 0 := (hUo.measure_pos volume ⟨x₀, hx₀U⟩).ne'
  have hε : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  -- Chebyshev's inequality for the pair `(a, σ)` bounds an exponential in `σ` by the supremum.
  have hbound : ∀ σ : ℝ, max a 0 ≤ σ → ENNReal.ofReal (Real.exp (σ * x₀)) * volume U ≤
      (ENNReal.ofReal c)⁻¹ ^ (2 : ℝ≥0∞).toReal *
        intervalSobolevENorm volume id (Ici a) s f.val ^ (2 : ℝ≥0∞).toReal := by
    intro σ hσ
    have hσa : a ≤ σ := (le_max_left _ _).trans hσ
    have hσ0 : 0 ≤ σ := (le_max_right _ _).trans hσ
    have hle : eLpNorm f.val 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a σ s x)) ≤
        intervalSobolevENorm volume id (Ici a) s f.val := by
      unfold intervalSobolevENorm
      exact le_iSup₂_of_le (⟨a, self_mem_Ici⟩ : Ici a) (⟨σ, hσa⟩ : Ici a) le_rfl
    have hdens : ∀ x ∈ U, ENNReal.ofReal (Real.exp (σ * x₀)) ≤
        ENNReal.ofReal (intervalSobolevDensity a σ s x) := by
      intro x hx
      have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ (s / 2) :=
        Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by positivity)
      have h2 : Real.exp (σ * x₀) ≤ Real.exp (2 * σ * x) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hUx x hx).le hσ0])
      refine ENNReal.ofReal_le_ofReal ?_
      unfold intervalSobolevDensity
      exact (h2.trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (le_max_of_le_right (Real.exp_pos _).le) h1)
    calc ENNReal.ofReal (Real.exp (σ * x₀)) * volume U
        = ∫⁻ _ in U, ENNReal.ofReal (Real.exp (σ * x₀)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in U, ENNReal.ofReal (intervalSobolevDensity a σ s x) :=
          setLIntegral_mono' hUo.measurableSet hdens
      _ = (volume.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity a σ s x)) U :=
          (withDensity_apply _ hUo.measurableSet).symm
      _ ≤ (volume.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity a σ s x))
            {x | ENNReal.ofReal c ≤ ‖f.val x‖ₑ} := measure_mono fun x hx ↦ by
          rw [mem_ofPred_eq, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hUc x hx).le
      _ ≤ (ENNReal.ofReal c)⁻¹ ^ (2 : ℝ≥0∞).toReal * eLpNorm f.val 2 (volume.withDensity fun x ↦
            ENNReal.ofReal (intervalSobolevDensity a σ s x)) ^ (2 : ℝ≥0∞).toReal :=
          meas_ge_le_mul_pow_eLpNorm_eNorm _ two_ne_zero ENNReal.ofNat_ne_top hε
            fun h ↦ absurd h ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  by_contra htop
  have hBtop : (ENNReal.ofReal c)⁻¹ ^ (2 : ℝ≥0∞).toReal *
      intervalSobolevENorm volume id (Ici a) s f.val ^ (2 : ℝ≥0∞).toReal ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) (ENNReal.inv_ne_top.2 hε))
      (ENNReal.rpow_ne_top_of_nonneg (by simp) htop)
  obtain ⟨K, hK, hKle⟩ : ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ σ : ℝ, max a 0 ≤ σ → ENNReal.ofReal (Real.exp (σ * x₀)) ≤ K :=
    ⟨_, ENNReal.div_ne_top hBtop hUpos, fun σ hσ ↦
      (ENNReal.le_div_iff_mul_le (Or.inl hUpos) (Or.inr hBtop)).2 (hbound σ hσ)⟩
  have hlt : K.toReal < Real.exp (max (max a 0) (K.toReal / x₀) * x₀) := by
    have h := (div_le_iff₀ hx₀pos).1 (le_max_right (max a 0) (K.toReal / x₀))
    linarith [Real.add_one_le_exp (max (max a 0) (K.toReal / x₀) * x₀)]
  exact absurd (hKle _ (le_max_left _ _)) (not_le.2 ((ENNReal.lt_ofReal_iff_toReal_lt hK).2 hlt))

/-- An integrable function on the real line whose Fourier transform vanishes identically is
zero almost everywhere: pair it with the Fourier transforms of Schwartz functions. -/
private theorem ae_eq_zero_of_fourier_eq_zero {h : ℝ → ℂ} (hh : Integrable h)
    (hF : ∀ y : ℝ, FourierTransform.fourier h y = 0) : h =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable fun g hg hgc ↦ ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  let ψ : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  let φ : SchwartzMap ℝ ℂ := FourierTransform.fourierInv ψ
  have hφ : FourierTransform.fourier φ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have key : ∫ ξ, FourierTransform.fourier (φ : ℝ → ℂ) ξ • h ξ =
      ∫ x, φ x • FourierTransform.fourier h x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.lsmul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner φ.integrable hh
  calc ∫ x, g x • h x = ∫ x, ψ x • h x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        exact (Complex.coe_smul (g x) (h x)).symm
    _ = ∫ ξ, FourierTransform.fourier (φ : ℝ → ℂ) ξ • h ξ := by
        rw [← SchwartzMap.fourier_coe, hφ]
    _ = ∫ x, φ x • FourierTransform.fourier h x := key
    _ = 0 := by simp [hF]

/-- On the open strip of a compact base interval, each moment of a weighted L² class against
a real exponential is integrable. -/
private theorem intervalSobolev_integrable_moment (a b s : ℝ) (hs : 0 ≤ s)
    (f : CompactIntervalSobolev volume id a b s) {σ : ℝ} (hσ : σ ∈ Ioo a b) (n : ℕ) :
    Integrable (fun x : ℝ ↦ f x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) volume := by
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ σ - a ∧ δ ≤ b - σ :=
    ⟨min (σ - a) (b - σ), lt_min (sub_pos.2 hσ.1) (sub_pos.2 hσ.2),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨_, hΛ⟩ := weightedL2_moment_functional (continuous_intervalSobolevDensity' a b s)
    (intervalSobolevDensity_pos a b s) (σ : ℂ) n MeasurableSet.univ (δ := 2 * δ) (K := 1)
    (mul_pos two_pos hδ) zero_le_one fun x _ ↦ by
      have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ (s / 2) :=
        Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)
      rw [one_mul, Complex.ofReal_re]
      unfold intervalSobolevDensity
      refine le_trans ?_ (le_mul_of_one_le_right (le_max_of_le_left (Real.exp_pos _).le) h1)
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_max_of_le_right (Real.exp_le_exp.2
          (by nlinarith [mul_nonneg (sub_nonneg.2 hδb) hx]))
      · rw [abs_of_nonpos hx]
        exact le_max_of_le_left (Real.exp_le_exp.2
          (by nlinarith [mul_nonneg (sub_nonneg.2 hδa) (neg_nonneg.2 hx)]))
  simpa only [Set.indicator_univ, mul_assoc] using (hΛ f).1

/-- Paper: Definition 10.2.2.3, p. 567. The inverse angular Fourier transform of a
test function restricted to the vertical line uses the negative exponential and dy/(2π). -/
def hardySobolevInverseTrace {J : Set ℝ} (σ : J) (F : SchwartzBergman J) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F.val (verticalPoint σ y) * Complex.exp (-Complex.I * x * y)

/-- Paper: Definition 10.2.2.3, p. 567. The fractional line norm of an entire
Schwartz–Bergman test is the weighted L² norm of its inverse angular Fourier trace. -/
def hardySobolevLineNorm (σ s : ℝ) (F : SchwartzBergman (univ : Set ℝ)) : ℝ≥0∞ :=
  eLpNorm (hardySobolevInverseTrace ⟨σ, mem_univ _⟩ F) 2 (intervalSobolevMeasure volume id 0 0 s)

open scoped FourierTransform in
/-- Fourier inversion in angular frequency recovers the exponentially twisted log profile. -/
private theorem hardySobolevInverseTrace_mellin {J : Set ℝ} (hJ : IsOpen J)
    (hconn : OrdConnected J) (hne : J.Nonempty) (f : PositiveRealExponentialDecay J) (σ : J)
    (x : ℝ) :
    hardySobolevInverseTrace σ (positiveRealFourierMellin J hJ hconn hne f) x =
      (Real.exp ((σ : ℝ) * x) : ℂ) * f.val x := by
  let g := logExponentialDecayTwist J σ f
  let r := schwartzChangeVariable ℂ (F := ℂ)
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv g
  have hr (u : ℝ) : r u = g (-u) := rfl
  let d := (2 * Real.pi)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hg (y : ℝ) : (positiveRealFourierMellin J hJ hconn hne f).val (verticalPoint σ y) =
      𝓕 (r : ℝ → ℂ) (d * y) := by
    rw [positiveRealFourierMellin_apply J hJ hconn hne f _ (by simp)]
    have h := scalarMomentTrace_apply hJ σ 0 f y
    rw [iteratedDeriv_zero] at h
    rw [← h]
    change (𝓕 (schwartzChangeVariable ℂ (F := ℂ)
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv
      (scalarMomentTwist J σ 0 f)) : SchwartzMap ℝ ℂ) (d * y) = _
    have h0 : scalarMomentTwist J σ 0 f = g := by
      ext z
      change scalarMomentTwist J σ 0 f z = logExponentialDecayTwist J σ f z
      rw [scalarMomentTwist_apply, pow_zero, one_mul]
      exact (logExponentialDecayTwist_apply J σ f z).symm
    rw [h0, SchwartzMap.fourier_coe]
  let B (y : ℝ) := 𝓕 (r : ℝ → ℂ) y * Complex.exp (2 * (Real.pi : ℂ) * (-x : ℝ) * y * Complex.I)
  have hB (y : ℝ) : B (d * y) =
      𝓕 (r : ℝ → ℂ) (d * y) * Complex.exp (-Complex.I * x * y) := by
    dsimp only [B, d]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  change (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ,
    (positiveRealFourierMellin J hJ hconn hne f).val (verticalPoint σ y) * Complex.exp (-Complex.I * x * y)) = _
  have hscaled : (fun y : ℝ ↦ (positiveRealFourierMellin J hJ hconn hne f).val
      (verticalPoint σ y) * Complex.exp (-Complex.I * x * y)) = fun y ↦ B (d * y) :=
    funext fun y ↦ by rw [hg, hB]
  rw [hscaled, Measure.integral_comp_mul_left B, abs_of_pos (inv_pos.mpr hd), one_div, smul_smul]
  change (d * d⁻¹) • _ = _
  rw [mul_inv_cancel₀ hd.ne', one_smul]
  have hInv : (∫ y, B y) = r (-x) := by
    have h := congrArg (fun q : SchwartzMap ℝ ℂ ↦ q (-x))
      (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) r)
    change (𝓕⁻ (𝓕 r) : SchwartzMap ℝ ℂ) (-x) = r (-x) at h
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq'] at h
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans h
    simp only [B, smul_eq_mul, Real.inner_apply]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [hInv, hr, neg_neg]
  exact logExponentialDecayTwist_apply J σ f x

/-- Paper: Definition 10.2.2.3, p. 567. For even degree the square of the inverse
trace norm equals the binomial sum of the squared normalized derivative norms. -/
theorem hardySobolevLineNorm_even (σ : ℝ) (N : ℕ) (F : SchwartzBergman (univ : Set ℝ)) :
    hardySobolevLineNorm σ (2 * (N : ℝ)) F ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) *
        eLpNorm (fun y : ℝ ↦ iteratedDeriv k F.val (verticalPoint σ y)) 2
          (ENNReal.ofReal (1 / (2 * Real.pi)) • volume) ^ 2 := by
  let M := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty
  obtain ⟨f, rfl⟩ := M.surjective F
  let g := logExponentialDecayTwist univ ⟨σ, mem_univ _⟩ f
  let μ := intervalSobolevMeasure volume id 0 0 (2 * (N : ℝ))
  have hmu : μ = volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ N)) := by
    dsimp only [μ, intervalSobolevMeasure, id_eq]
    simp [intervalSobolevDensity]
  have hg (x : ℝ) : hardySobolevInverseTrace ⟨σ, mem_univ _⟩ (M f) x = g x :=
    (hardySobolevInverseTrace_mellin isOpen_univ ordConnected_univ univ_nonempty f _ x).trans
      (logExponentialDecayTwist_apply _ _ _ _).symm
  have hgLp : MemLp (g : ℝ → ℂ) 2 μ := by
    rw [hmu]
    apply (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mpr
    rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + (_ : ℝ) ^ 2) ^ N)] using
      integrable_schwartz_sq_mul_rpow g (2 * (N : ℝ))
  let ν : Measure ℝ := ENNReal.ofReal (1 / (2 * Real.pi)) • volume
  let : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' ENNReal.ofReal_ne_top
  let V (k : ℕ) := scalarMomentTrace univ ⟨σ, mem_univ _⟩ k f
  have hV (k : ℕ) : (V k : ℝ → ℂ) =ᵐ[ν] fun y ↦
      iteratedDeriv k (M f).val (verticalPoint σ y) := by
    have hM : (M f).val = mellin (fun t ↦ f.val (Real.log t)) :=
      funext fun z ↦ positiveRealFourierMellin_apply univ isOpen_univ ordConnected_univ univ_nonempty f z (mem_univ _)
    rw [hM]
    exact ae_of_all _ (scalarMomentTrace_apply isOpen_univ _ k f)
  have hn (k : ℕ) : ((N.choose k : ℝ≥0∞) * eLpNorm (V k : ℝ → ℂ) 2 ν ^ 2) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ((V k).memLp 2 ν).eLpNorm_ne_top)
  have hsum : (∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) * eLpNorm (V k : ℝ → ℂ) 2 ν ^ 2) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) * eLpNorm
        (fun y ↦ iteratedDeriv k (M f).val (verticalPoint σ y)) 2 ν ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [eLpNorm_congr_ae (hV k)]
  change eLpNorm (hardySobolevInverseTrace ⟨σ, mem_univ _⟩ (M f)) 2 μ ^ 2 =
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) * eLpNorm
      (fun y ↦ iteratedDeriv k (M f).val (verticalPoint σ y)) 2 ν ^ 2
  rw [← hsum, eLpNorm_congr_ae (ae_of_all _ hg)]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top hgLp.eLpNorm_ne_top)
    (ENNReal.sum_ne_top.mpr fun k _ ↦ hn k)).mp
  rw [ENNReal.toReal_sum (fun k _ ↦ hn k)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  have hnorm (k : ℕ) : (eLpNorm (V k : ℝ → ℂ) 2 ν).toReal ^ 2 =
      ∫ x : ℝ, ‖scalarMomentTwist univ ⟨σ, mem_univ _⟩ k f x‖ ^ 2 := by
    rw [← Lp.norm_toLp _ ((V k).memLp 2 ν)]
    change ‖(V k).toLp 2 ν‖ ^ 2 = _
    rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, ν,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)),
      smul_eq_mul, V, scalarMomentTrace_energy]
    rw [Real.sq_sqrt (by positivity), ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [hnorm]
  rw [← Fin.sum_univ_eq_sum_range, scalarMomentTwist_sum_energy]
  rw [hgLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), hmu,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (ENNReal.ofReal ((1 + x ^ 2) ^ N)).toReal • ‖g x‖ ^ 2 =
    ‖f.val x‖ ^ 2 * lineSobolevDensity σ N x
  have he : g x = (Real.exp (σ * x) : ℂ) * f.val x :=
    logExponentialDecayTwist_apply univ ⟨σ, mem_univ _⟩ f x
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, he,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  push_cast
  simp only [lineSobolevDensity]
  ring

/-- Paper: Definition 10.2.2.3, p. 567. The absolute Hardy–Sobolev space in inverse
Fourier coordinates is the simultaneous closure of entire Schwartz–Bergman traces.
The line norm of a completed element `u` at `σ` is the weighted L² norm `‖u.val σ‖`. -/
def hardySobolevIntervalTraces (I : Set ℝ) (s : ℝ) :
    Submodule ℂ (I → CompactIntervalSobolev volume id 0 0 s) :=
  (Submodule.span ℂ {v | ∃ F : SchwartzBergman (univ : Set ℝ), ∀ σ : I,
    (v σ : ℝ → ℂ) =ᵐ[volume] hardySobolevInverseTrace ⟨σ.val, mem_univ _⟩ F}).topologicalClosure

instance instCompleteSpaceHardySobolevIntervalTraces (I : Set ℝ) (s : ℝ) :
    CompleteSpace (hardySobolevIntervalTraces I s) := by
  unfold hardySobolevIntervalTraces
  infer_instance

/-- Multiplication by an exponential removes the corresponding singleton weight. -/
private theorem intervalSobolev_twist (c s : ℝ) :
    ∃ T : CompactIntervalSobolev volume id c c s ≃ₗᵢ[ℂ] CompactIntervalSobolev volume id 0 0 s,
      (∀ u, (T u : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (c * x) : ℂ) * u x) ∧
      (∀ v, (T.symm v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (-c * x) : ℂ) * v x) := by
  have hpow (d x : ℝ) : ‖(Real.exp (d * x) : ℂ)‖ ^ 2 = Real.exp (2 * d * x) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1
    ring
  have h (a b : ℝ) :
      ∃ L : CompactIntervalSobolev volume id a a s →L[ℂ] CompactIntervalSobolev volume id b b s,
        ∀ u, ‖L u‖ ≤ ‖u‖ ∧ (L u : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp ((a - b) * x) : ℂ) * u x := by
    obtain ⟨L, hL⟩ := weightedL2_multiply volume
      (continuous_intervalSobolevDensity' a a s).measurable
      (continuous_intervalSobolevDensity' b b s).measurable
      (intervalSobolevDensity_pos a a s) (intervalSobolevDensity_pos b b s)
      (fun x : ℝ ↦ (Real.exp ((a - b) * x) : ℂ)) (by fun_prop) (fun x ↦ by
        simp only [hpow, intervalSobolevDensity, max_self]
        rw [← mul_assoc, ← Real.exp_add]
        apply le_of_eq
        congr 2
        ring)
    exact ⟨L, fun u ↦ ⟨(hL u).1, (hL u).2.mono fun x hx ↦ hx.trans (mul_comm _ _)⟩⟩
  obtain ⟨T, hT⟩ := h c 0
  obtain ⟨R, hR⟩ := h 0 c
  simp only [sub_zero] at hT
  simp only [zero_sub] at hR
  have he (x : ℝ) : (Real.exp (c * x) : ℂ) * (Real.exp (-c * x) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hRT (u) : R (T u) = u := by
    apply Lp.ext
    apply (withDensity_absolutelyContinuous volume _).ae_eq
    filter_upwards [(hR (T u)).2, (hT u).2] with x h₁ h₂
    rw [h₁, h₂, ← mul_assoc, mul_comm (↑(Real.exp (-c * x)) : ℂ), he, one_mul]
  have hTR (v) : T (R v) = v := by
    apply Lp.ext
    apply (withDensity_absolutelyContinuous volume _).ae_eq
    filter_upwards [(hT (R v)).2, (hR v).2] with x h₁ h₂
    rw [h₁, h₂, ← mul_assoc, he, one_mul]
  let E : CompactIntervalSobolev volume id c c s ≃ₗᵢ[ℂ] CompactIntervalSobolev volume id 0 0 s :=
    { T.toLinearMap with
      invFun := R
      left_inv := hRT
      right_inv := hTR
      norm_map' := fun u ↦ by
        change ‖T u‖ = ‖u‖
        have h := (hR (T u)).1
        rw [hRT] at h
        exact le_antisymm (hT u).1 h }
  exact ⟨E, fun u ↦ (hT u).2, fun u ↦ (hR u).2⟩

/-- Paper: Definition 10.2.1.1, p. 556. On a singleton in even degree, the absolute
completion is continuously linearly equivalent to the line space with the same norm.
The equivalence sends the inverse profile of each entire test to its binomially scaled jet. -/
theorem hardySobolevIntervalTraces_singleton (b : ℝ) (N : ℕ) :
    let I : Set ℝ := {b}
    let σ : I := ⟨b, mem_singleton b⟩
    ∃ T : hardySobolevIntervalTraces I (2 * (N : ℝ)) ≃L[ℂ] ScalarLineHardySobolev b N,
      (∀ u, ‖T u‖ = ‖u.val σ‖) ∧
      ∀ F : SchwartzBergman (univ : Set ℝ), ∃ u : hardySobolevIntervalTraces I (2 * (N : ℝ)),
        (u.val σ : ℝ → ℂ) =ᵐ[volume] hardySobolevInverseTrace ⟨b, mem_univ _⟩ F ∧
        ∀ k : Fin (N + 1), ((T u).val () k : ℝ → ℂ) =ᵐ[volume] fun y ↦
          (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) F.val (verticalPoint b y) := by
  intro I σ
  let s := 2 * (N : ℝ)
  let E := CompactIntervalSobolev volume id 0 0 s
  let H := hardySobolevIntervalTraces I s
  have hTwist : ∃ T : ScalarLineSobolev b N ≃ₗᵢ[ℂ] E,
      ∀ u, (T u : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (b*x) : ℂ) * u x := by
    let P (μ : Measure ℝ) : Prop :=
      ∃ T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] E,
        ∀ u, (T u : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (b * x) : ℂ) * u x
    have h : P (intervalSobolevMeasure volume id b b s) := by
      obtain ⟨T, hT, -⟩ := intervalSobolev_twist b s
      exact ⟨T, hT⟩
    have he : intervalSobolevMeasure volume id b b s =
        (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x)) := by
      change (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (intervalSobolevDensity b b s x)) = _
      simp only [s, lineSobolevDensity_le_interval]
    change P (volume.withDensity fun x ↦ ENNReal.ofReal (lineSobolevDensity b N x))
    exact he ▸ h
  obtain ⟨T, hT⟩ := hTwist
  obtain ⟨j, _, hjd, hj⟩ := scalarLineSobolev_dense b N
  have hd : DenseRange (T ∘ j) := T.surjective.denseRange.comp hjd T.continuous
  let M₀ := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty
  have hi (t : I) : t = σ := Subtype.ext (mem_singleton_iff.mp t.property)
  have htest (f : PositiveRealExponentialDecay univ) (t : I) :
      (T (j f) : ℝ → ℂ) =ᵐ[volume] hardySobolevInverseTrace ⟨t.val, mem_univ _⟩ (M₀ f) := by
    rw [hi t]
    filter_upwards [hT (j f), (hj f).1] with x h₁ h₂
    rw [hardySobolevInverseTrace_mellin isOpen_univ ordConnected_univ univ_nonempty]
    rw [h₁, h₂]
  let Q : E →L[ℂ] (I → E) := ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.id ℂ E)
  have hQ (v : E) : Q v ∈ H := by
    apply hd.induction_on (p := fun v ↦ Q v ∈ H) v
      ((Submodule.isClosed_topologicalClosure _).preimage Q.continuous)
    intro f
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨M₀ f, htest f⟩)
  let q := Q.codRestrict H hQ
  let p : H →L[ℂ] E := (ContinuousLinearMap.proj σ).comp H.subtypeL
  let e : H ≃L[ℂ] E :=
    { p.toLinearMap with
      invFun := q
      left_inv := fun v ↦ Subtype.ext (funext fun t ↦ congrArg v.val (hi t).symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := p.continuous
      continuous_invFun := q.continuous }
  let S := (scalarLineSobolev_mellin b N).choose
  have hS := (scalarLineSobolev_mellin b N).choose_spec
  let B := (e.trans T.symm.toContinuousLinearEquiv).trans S.toContinuousLinearEquiv
  refine ⟨B, fun v ↦ ?_, fun F ↦ ?_⟩
  · change ‖S (T.symm (v.val σ))‖ = _
    rw [S.norm_map, T.symm.norm_map]
  · obtain ⟨f, rfl⟩ := M₀.surjective F
    refine ⟨q (T (j f)), htest f σ, fun k ↦ ?_⟩
    change ((S (T.symm (T (j f)))).val () k : ℝ → ℂ) =ᵐ[volume] _
    rw [T.symm_apply_apply]
    have hf : (M₀ f).val = mellin (fun t ↦ f.val (Real.log t)) :=
      funext fun z ↦ positiveRealFourierMellin_apply univ isOpen_univ ordConnected_univ univ_nonempty f z (mem_univ _)
    rw [hf]
    exact hS f (j f) (hj f).1 k

/-- In inverse Fourier coordinates the Mellin map changes each singleton coordinate by
its exponential twist. Gluing the two untwisted endpoint profiles recovers a compact
interval coordinate continuously. -/
private theorem scalarIntervalSobolev_mellin_family (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) :
    ∃ M : scalarIntervalSobolevFamily I s ≃L[ℂ] hardySobolevIntervalTraces I s,
      ∀ (u : scalarIntervalSobolevFamily I s) (σ : I),
        let D : SobolevSubinterval I := ⟨σ, σ, le_rfl, by simp⟩
        ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x := by
  let W := scalarIntervalSobolevFamily I s
  let H := hardySobolevIntervalTraces I s
  let E := CompactIntervalSobolev volume id 0 0 s
  let B := I → E
  let D (σ : I) : SobolevSubinterval I := ⟨σ, σ, le_rfl, by simp⟩
  choose T hT hTi using fun σ : I ↦ intervalSobolev_twist σ.val s
  let L : W →L[ℂ] B := ContinuousLinearMap.pi (fun σ ↦
    (T σ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (D σ)).comp W.subtypeL))
  have hL (u : W) (σ : I) : (L u σ : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (Real.exp (σ * x) : ℂ) * u.val (D σ) x := hT σ _
  let l (K : SobolevSubinterval I) : I := ⟨K.left, K.subset (left_mem_Icc.mpr K.ordered)⟩
  let r (K : SobolevSubinterval I) : I := ⟨K.right, K.subset (right_mem_Icc.mpr K.ordered)⟩
  choose R hR using fun K : SobolevSubinterval I ↦ intervalSobolev_glue s K.ordered le_rfl le_rfl
  let Q (v : B) := fun K ↦ R K ((T (l K)).symm (v (l K)), (T (r K)).symm (v (r K)))
  have hQ : Continuous Q := continuous_pi fun K ↦ (R K).continuous.comp
    (((T (l K)).symm.continuous.comp (continuous_apply (l K))).prodMk
      ((T (r K)).symm.continuous.comp (continuous_apply (r K))))
  have hQL : Q ∘ L = Subtype.val := by
    funext u K
    obtain ⟨f, -, hf⟩ := scalarIntervalSobolevFamily_representative I hI hconn hne s hs u
    apply Lp.ext
    apply (withDensity_absolutelyContinuous volume _).ae_eq
    change (R K ((T (l K)).symm (T (l K) (u.val (D (l K)))),
      (T (r K)).symm (T (r K) (u.val (D (r K))))) : ℝ → ℂ) =ᵐ[volume] u.val K
    rw [(T (l K)).symm_apply_apply, (T (r K)).symm_apply_apply]
    filter_upwards [hR K (u.val (D (l K))) (u.val (D (r K))), hf K,
      hf (D (l K)), hf (D (r K))] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, ite_self]
  have hLi : Topology.IsInducing L :=
    Topology.IsInducing.of_comp L.continuous hQ (hQL.symm ▸ Topology.IsInducing.subtypeVal)
  have hLj : Injective L := fun u v h ↦ Subtype.ext (by
    have hu := congrFun hQL u
    have hv := congrFun hQL v
    exact hu.symm.trans ((congrArg Q h).trans hv))
  let : IsUniformAddGroup W := W.toAddSubgroup.isUniformAddGroup
  have hLC : IsClosed (L.range : Set B) :=
    (AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := L.toLinearMap.toAddMonoidHom)
      ⟨hLi, hLj⟩).isClosedEmbedding.isClosed_range
  obtain ⟨j, _, hd, hj⟩ := scalarIntervalSobolev_dense I univ hI hconn hne s hs isOpen_univ
    ordConnected_univ (subset_univ _)
  let M₀ := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty
  have ht (f : PositiveRealExponentialDecay univ) (σ : I) : (L (j f) σ : ℝ → ℂ) =ᵐ[volume]
      hardySobolevInverseTrace ⟨σ.val, mem_univ _⟩ (M₀ f) := by
    filter_upwards [hL (j f) σ, hj f (D σ)] with x h₁ h₂
    rw [h₁, h₂, hardySobolevInverseTrace_mellin isOpen_univ ordConnected_univ univ_nonempty]
  have hLH : ∀ u : W, L u ∈ H := by
    intro u
    apply hd.induction_on (p := fun v ↦ L v ∈ H) u
      ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
    intro f
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨M₀ f, ht f⟩)
  have hHL : H ≤ L.range := by
    apply Submodule.topologicalClosure_minimal _ _ hLC
    apply Submodule.span_le.mpr
    rintro v ⟨F, hF⟩
    obtain ⟨f, rfl⟩ := M₀.surjective F
    refine ⟨j f, funext fun σ ↦ Lp.ext ?_⟩
    exact (withDensity_absolutelyContinuous volume _).ae_eq ((ht f σ).trans (hF σ).symm)
  let A : W →L[ℂ] H := L.codRestrict H hLH
  have hAs : Surjective A := fun v ↦ by
    obtain ⟨u, hu⟩ := hHL v.property
    exact ⟨u, Subtype.ext hu⟩
  let M := LinearEquiv.ofBijective A.toLinearMap ⟨fun u v h ↦ hLj (congrArg Subtype.val h), hAs⟩
  have hM : Topology.IsInducing M :=
    Topology.IsInducing.of_comp A.continuous continuous_subtype_val hLi
  let N : W ≃L[ℂ] H :=
    { M with
      continuous_toFun := A.continuous
      continuous_invFun := hM.continuous_iff.mpr (by
        change Continuous ((M : W → H) ∘ (M.symm : H → W))
        have e : (fun v ↦ M (M.symm v)) = id := funext M.apply_symm_apply
        rw [show (M : W → H) ∘ M.symm = id from e]
        exact continuous_id) }
  exact ⟨N, hL⟩

/-- Paper: Proposition 10.2.2.4(1), p. 567. Restriction to the endpoint lines of a
cofinal sequence of compact subintervals induces the absolute Hardy–Sobolev topology. -/
theorem hardySobolevIntervalTraces_endpoints (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (K : ℕ → SobolevSubinterval I)
    (hK : ∀ L : SobolevSubinterval I, ∃ n, (K n).left ≤ L.left ∧ L.right ≤ (K n).right) :
    let a (n : ℕ) : I := ⟨(K n).left, (K n).subset (left_mem_Icc.mpr (K n).ordered)⟩
    let b (n : ℕ) : I := ⟨(K n).right, (K n).subset (right_mem_Icc.mpr (K n).ordered)⟩
    Topology.IsInducing (fun u : hardySobolevIntervalTraces I s ↦ fun n ↦ (u.val (a n), u.val (b n))) := by
  intro a b
  let W := scalarIntervalSobolevFamily I s
  let H := hardySobolevIntervalTraces I s
  let P (u : H) := fun n ↦ (u.val (a n), u.val (b n))
  have hP : Continuous P := continuous_pi fun n ↦
    ((continuous_apply (a n)).prodMk (continuous_apply (b n))).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_family I hI hconn hne s hs
  choose T hT hTi using fun σ : I ↦ intervalSobolev_twist σ.val s
  choose R hR using fun n : ℕ ↦ intervalSobolev_glue s (K n).ordered le_rfl le_rfl
  let E := CompactIntervalSobolev volume id 0 0 s
  let Q (v : ℕ → E × E) := fun n ↦ R n
    ((T (a n)).symm (v n).1, (T (b n)).symm (v n).2)
  have hQ : Continuous Q := continuous_pi fun n ↦ (R n).continuous.comp
    (((T (a n)).symm.continuous.comp (continuous_fst.comp (continuous_apply n))).prodMk
      ((T (b n)).symm.continuous.comp (continuous_snd.comp (continuous_apply n))))
  have h : Q ∘ (P ∘ M) = (fun (u : W) n ↦ u.val (K n)) := by
    funext u n
    let A : SobolevSubinterval I := ⟨a n, a n, le_rfl, by simp⟩
    let B : SobolevSubinterval I := ⟨b n, b n, le_rfl, by simp⟩
    have hleft : (T (a n)).symm ((M u).val (a n)) = u.val A := by
      apply (T (a n)).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact Lp.ext ((withDensity_absolutelyContinuous volume _).ae_eq
        ((hM u (a n)).trans ((hT (a n) (u.val A)).symm)))
    have hright : (T (b n)).symm ((M u).val (b n)) = u.val B := by
      apply (T (b n)).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact Lp.ext ((withDensity_absolutelyContinuous volume _).ae_eq
        ((hM u (b n)).trans ((hT (b n) (u.val B)).symm)))
    change R n ((T (a n)).symm ((M u).val (a n)), (T (b n)).symm ((M u).val (b n))) =
      u.val (K n)
    rw [hleft, hright]
    obtain ⟨f, -, hf⟩ := scalarIntervalSobolevFamily_representative I hI hconn hne s hs u
    apply Lp.ext
    apply (withDensity_absolutelyContinuous volume _).ae_eq
    filter_upwards [hR n (u.val A) (u.val B), hf A, hf B, hf (K n)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, ite_self]
  have hcomp : Topology.IsInducing (P ∘ M) :=
    Topology.IsInducing.of_comp (hP.comp M.continuous) hQ
      (h.symm ▸ intervalSobolevFamily_cofinal volume id measurable_id I s _ K hK)
  have h' : (P ∘ M) ∘ M.symm = P := funext fun u ↦ congrArg P (M.apply_symm_apply u)
  change Topology.IsInducing P
  rw [← h']
  exact hcomp.comp M.symm.toHomeomorph.isInducing

/-- Paper: Proposition 10.2.2.4(3), p. 567. For every real nonnegative order,
Mellin on tests from a containing open interval extends to the compact-family completion.
In inverse Fourier coordinates its σ trace is the exponentially twisted physical profile. -/
theorem scalarIntervalSobolev_mellin_endpoints (I J : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J) :
    ∃ M : scalarIntervalSobolevFamily I s ≃L[ℂ] hardySobolevIntervalTraces I s,
      ∀ (f : PositiveRealExponentialDecay J) (u : scalarIntervalSobolevFamily I s),
        (∀ K, (u.val K : ℝ → ℂ) =ᵐ[volume] f.val) → ∀ σ : I,
        ((M u).val σ : ℝ → ℂ) =ᵐ[volume]
          hardySobolevInverseTrace ⟨σ.val, hIJ σ.property⟩
            (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f) ∧
        ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * f.val x := by
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_family I hI hconn hne s hs
  refine ⟨M, fun f u hu σ ↦ ?_⟩
  have h := (hM u σ).trans ((hu _).mono fun x hx ↦ congrArg ((Real.exp (σ * x) : ℂ) * ·) hx)
  refine ⟨h.trans (ae_of_all _ fun x ↦ ?_), h⟩
  exact (hardySobolevInverseTrace_mellin hJ hJconn (hne.mono hIJ) f ⟨σ, hIJ σ.property⟩ x).symm

/-- Paper: Proposition 10.2.2.4(2), p. 567. A weighted L² class on a nondegenerate
compact base interval gives a holomorphic Mellin transform on its open strip. -/
theorem scalarIntervalSobolev_mellin_holomorphic (a b s : ℝ) (_hab : a < b) (_hs : 0 ≤ s) :
    let E := CompactIntervalSobolev volume id a b s
    let strip := Complex.re ⁻¹' Ioo a b
    let M := fun (f : E) z ↦ ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))
    (∀ f : E, (∀ z ∈ strip, Integrable (fun x : ℝ ↦ f x * Complex.exp (z * (x : ℂ)))) ∧
      DifferentiableOn ℂ (M f) strip) ∧ Injective (fun f ↦ fun z : strip ↦ M f z.val) := by
  intro E strip M
  have hmom (f : E) (z : ℂ) (hz : z ∈ strip) :=
    iteratedDeriv_exp_moment (h := (f : ℝ → ℂ))
      (fun σ hσ n ↦ intervalSobolev_integrable_moment a b s _hs f hσ n) 0 (z := z) hz
  have hint (f : E) (z : ℂ) (hz : z ∈ strip) :
      Integrable (fun x : ℝ ↦ f x * Complex.exp (z * (x : ℂ))) := by
    simpa only [pow_zero, mul_one] using (hmom f z hz).2.1
  refine ⟨fun f ↦ ⟨hint f, fun z hz ↦ ?_⟩, fun f₁ f₂ heq ↦ ?_⟩
  · exact (hmom f z hz).1.differentiableAt.differentiableWithinAt
  · have hσ : ((a + b) / 2 : ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hzmem (y : ℝ) : (((a + b) / 2 : ℝ) : ℂ) + ((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I ∈
        strip := by
      change (_ : ℂ).re ∈ Ioo a b
      simpa using hσ
    have hσmem : (((a + b) / 2 : ℝ) : ℂ) ∈ strip := by
      change (_ : ℂ).re ∈ Ioo a b
      simpa using hσ
    have hh : Integrable (fun x : ℝ ↦ (f₁ x - f₂ x) *
        Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * (x : ℂ))) :=
      ((hint f₁ _ hσmem).sub (hint f₂ _ hσmem)).congr
        (ae_of_all _ fun x ↦ (sub_mul _ _ _).symm)
    have hzero := ae_eq_zero_of_fourier_eq_zero hh fun y ↦ by
      rw [Real.fourier_real_eq_integral_exp_smul]
      have hfun : (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * v * y : ℝ) : ℂ) * Complex.I) •
          ((f₁ v - f₂ v) * Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * (v : ℂ)))) = fun v : ℝ ↦
          f₁ v * Complex.exp (((((a + b) / 2 : ℝ) : ℂ) +
            ((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * (v : ℂ)) -
          f₂ v * Complex.exp (((((a + b) / 2 : ℝ) : ℂ) +
            ((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * (v : ℂ)) := by
        funext v
        have hz : ((((a + b) / 2 : ℝ) : ℂ) + ((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I) * (v : ℂ) =
            ((-2 * Real.pi * v * y : ℝ) : ℂ) * Complex.I + (((a + b) / 2 : ℝ) : ℂ) * (v : ℂ) := by
          push_cast
          ring
        rw [smul_eq_mul, hz, Complex.exp_add]
        ring
      rw [hfun, integral_sub (hint f₁ _ (hzmem y)) (hint f₂ _ (hzmem y))]
      exact sub_eq_zero.2 (congrFun heq ⟨_, hzmem y⟩)
    have hvol : (f₁ : ℝ → ℂ) =ᵐ[volume] f₂ := by
      filter_upwards [hzero] with x hx
      have hx' : (f₁ x - f₂ x) * Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * (x : ℂ)) = 0 := hx
      exact sub_eq_zero.1 ((mul_eq_zero.1 hx').resolve_right (Complex.exp_ne_zero _))
    exact Lp.ext ((withDensity_absolutelyContinuous _ _).ae_le hvol)

/-- Paper: Proposition 10.2.2.4(3), p. 567. For compact bases of even degree the
endpoint derivative traces give a topological realization of the Mellin transform. -/
theorem scalarIntervalSobolev_mellin_compact_derivatives (a b : ℝ) (_hab : a ≤ b) (N : ℕ)
    (J : Set ℝ) (_hJ : IsOpen J) (_hInt : OrdConnected J) (_hsub : Icc a b ⊆ J) :
    let E := CompactIntervalSobolev volume id a b (2 * (N : ℝ))
    let σ : Bool → ℝ := fun i ↦ if i then b else a
    ∃ M : E ≃L[ℂ] hardySobolevTraceClosure σ N volume,
      ∀ (f : PositiveRealExponentialDecay J) (u : E),
        (u : ℝ → ℂ) =ᵐ[volume] f.val →
        ∀ i (k : Fin (N + 1)), ((M u).val i k : ℝ → ℂ) =ᵐ[volume]
          fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t)))
            (verticalPoint (σ i) y) := by
  intro E σ
  have ha := _hsub (left_mem_Icc.mpr _hab)
  have hb := _hsub (right_mem_Icc.mpr _hab)
  have hσ (i) : σ i ∈ J := by cases i <;> assumption
  let T := scalarTraceFamily σ N J hσ volume
  let T₀ := scalarTraceFamily σ N univ (fun _ ↦ trivial) volume
  let H := hardySobolevTraceClosure σ N volume
  have he : T₀.range.topologicalClosure = H := scalarTraceFamily_closure σ N volume
  obtain ⟨j, _, hd, hj⟩ := scalarIntervalSobolev_dense_prev a b (2 * (N : ℝ)) _hab (by positivity) J _hJ _hInt _hsub
  have bounds (f : PositiveRealExponentialDecay J) := scalarTraceFamily_interval_bounds a b N ha hb f (j f) (hj f)
  let B := PiLp 2 (fun _ : Bool ↦ PiLp 2 (fun _ : Fin (N + 1) ↦ Lp ℂ 2 (volume : Measure ℝ)))
  let V : E →L[ℂ] B := T.extendOfNorm j.toLinearMap
  have hV (f : PositiveRealExponentialDecay J) : V (j f) = T f :=
    LinearMap.extendOfNorm_eq hd ⟨_, fun f ↦ (bounds f).2⟩ f
  let C : ℝ≥0 := ⟨Real.sqrt (2 ^ N / (2 * Real.pi)), Real.sqrt_nonneg _⟩
  have hlow : ∀ x : E, ‖x‖ ≤ (C : ℝ) * ‖V x‖ := by
    refine hd.induction ?_ ?_
    · rintro _ ⟨f, rfl⟩; rw [hV]; exact (bounds f).1
    · exact isClosed_le continuous_norm (continuous_const.mul V.continuous.norm)
  have hanti := V.antilipschitz_of_bound hlow
  have hclosed : IsClosed (V.toLinearMap.range : Set B) := hanti.isClosed_range V.uniformContinuous
  obtain ⟨j₀, _, hd₀, hj₀⟩ := scalarIntervalSobolev_dense_prev a b (2 * (N : ℝ)) _hab (by positivity)
    univ isOpen_univ ordConnected_univ (subset_univ _)
  have hμ : (volume.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity a b (2 * (N : ℝ)) x)) ≪ volume :=
    withDensity_absolutelyContinuous _ _
  have hV₀ (f : PositiveRealExponentialDecay univ) : V (j₀ f) = T₀ f := by
    let g : PositiveRealExponentialDecay J := ⟨f.val, (Submodule.mem_iInf _).2 fun c ↦
      (Submodule.mem_iInf _).1 f.property ⟨c, trivial⟩⟩
    have heq : j₀ f = j g := Lp.ext (hμ.ae_eq ((hj₀ f).trans (hj g).symm))
    rw [heq, hV]
    ext i k : 2
    exact Lp.ext ((scalarTraceFamily_rep σ N _hJ hσ volume g i k).trans
      (scalarTraceFamily_rep σ N isOpen_univ (fun _ ↦ trivial) volume f i k).symm)
  have hin : ∀ x : E, V x ∈ H := by
    refine hd₀.induction ?_ ?_
    · rintro _ ⟨f, rfl⟩; rw [hV₀, ← he]
      exact T₀.range.le_topologicalClosure (LinearMap.mem_range_self T₀ f)
    · exact (he ▸ T₀.range.isClosed_topologicalClosure).preimage V.continuous
  have hout : H ≤ V.toLinearMap.range := by
    rw [← he]
    refine T₀.range.topologicalClosure_minimal ?_ hclosed
    rintro _ ⟨f, rfl⟩
    exact ⟨_, hV₀ f⟩
  let : CompleteSpace H := (he ▸ T₀.range.isClosed_topologicalClosure).completeSpace_coe
  let L := V.codRestrict H hin
  let M := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr (fun x y h ↦ hanti.injective (congrArg Subtype.val h)))
    (LinearMap.range_eq_top.mpr (fun y ↦ by
      obtain ⟨x, hx⟩ := hout y.property
      exact ⟨x, Subtype.ext hx⟩))
  refine ⟨M, fun f u hu i k ↦ ?_⟩
  have huf : u = j f := Lp.ext (hμ.ae_eq (hu.trans (hj f).symm))
  change (V u i k : ℝ → ℂ) =ᵐ[volume] _
  rw [huf, hV]
  exact scalarTraceFamily_rep σ N _hJ hσ volume f i k

/-- The moment kernel, cut off to a measurable set on which the endpoint exponentials
dominate it exponentially, gives a continuous functional on the compact-interval space. -/
private theorem intervalSobolev_moment_functional (a b s : ℝ) (hs : 0 ≤ s) (z : ℂ) (k : ℕ)
    {U : Set ℝ} (hU : MeasurableSet U) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hlow : ∀ x ∈ U, Real.exp (2 * z.re * x + δ * |x|) ≤
      K * max (Real.exp (2 * a * x)) (Real.exp (2 * b * x))) :
    ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) →L[ℂ] ℂ,
      ∀ f, Integrable (fun x : ℝ ↦ f x *
          U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x) volume ∧
        Λ f = ∫ x : ℝ, f x *
          U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := by
  refine weightedL2_moment_functional (continuous_intervalSobolevDensity' a b s)
    (intervalSobolevDensity_pos a b s) z k hU hδ hK fun x hx ↦ (hlow x hx).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
  have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ (s / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)
  unfold intervalSobolevDensity
  exact le_mul_of_one_le_right (le_max_of_le_left (Real.exp_pos _).le) h1

/-- Paper: Corollary 10.2.2.5(1), p. 568. On a compact base interval, every
interior derivative evaluation has a continuous extension given by the Mellin moment.
Deviation: State it in the weighted source model, which also allows nonintegral degree. -/
theorem scalarIntervalSobolev_eval_interior (a b s : ℝ) (_hs : 0 ≤ s)
    (z : ℂ) (_hz : z.re ∈ Ioo a b) (k : ℕ) :
    ∃ Λ : CompactIntervalSobolev volume id a b s →L[ℂ] ℂ,
      ∀ f, Integrable (fun x : ℝ ↦ f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) volume ∧
        Λ f = ∫ x : ℝ, f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) := by
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ z.re - a ∧ δ ≤ b - z.re :=
    ⟨min (z.re - a) (b - z.re), lt_min (sub_pos.2 _hz.1) (sub_pos.2 _hz.2),
      min_le_left _ _, min_le_right _ _⟩
  change ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦
      ENNReal.ofReal (intervalSobolevDensity a b s x)) →L[ℂ] ℂ,
    ∀ f, Integrable (fun x : ℝ ↦ f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) volume ∧
      Λ f = ∫ x : ℝ, f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))
  obtain ⟨Λ, hΛ⟩ := intervalSobolev_moment_functional a b s _hs z k MeasurableSet.univ
    (δ := 2 * δ) (K := 1) (mul_pos two_pos hδ) zero_le_one fun x _ ↦ by
      rw [one_mul]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_max_of_le_right (Real.exp_le_exp.2
          (by nlinarith [mul_nonneg (sub_nonneg.2 hδb) hx]))
      · rw [abs_of_nonpos hx]
        exact le_max_of_le_left (Real.exp_le_exp.2
          (by nlinarith [mul_nonneg (sub_nonneg.2 hδa) (neg_nonneg.2 hx)]))
  refine ⟨Λ, fun f ↦ ?_⟩
  simpa only [Set.indicator_univ, mul_assoc] using hΛ f

private def endpointFourierInput (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2*Real.pi : ℝ) * f (-(2*Real.pi)*x) * (Real.exp (c * (-(2*Real.pi)*x)) : ℂ)

private theorem endpointFourierInput_mem (a b s : ℝ) (hs : 0 ≤ s) (c : ℝ) (hc : c ∈ ({a,b} : Set ℝ))
    (f : CompactIntervalSobolev volume id a b s) :
    let g := endpointFourierInput c f
    MemLp g 2 volume ∧ MemLp g 2 (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + x^2) ^ (s/2))) := by
  intro g
  let θ (x : ℝ) := (1+x^2)^(s/2)
  let t := -(2*Real.pi)
  have ht : t ≠ 0 := by dsimp [t]; exact neg_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
  have hpi : 0 < 2*Real.pi := by positivity
  have hθ₁ (x : ℝ) : 1 ≤ θ x := Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)
  have hθ (x : ℝ) : θ x ≤ θ (t*x) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have h : 1 ≤ t^2 := by dsimp [t]; nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x)]
  have hm : Measurable (f : ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hg : Measurable g := by
    change Measurable (fun x : ℝ ↦ ((2*Real.pi : ℝ) : ℂ) * f (t*x) * (Real.exp (c*(t*x)) : ℂ))
    fun_prop
  have hmθ : Measurable θ := by dsimp [θ]; fun_prop
  have he (z : ℝ) : Real.exp (2*c*z) ≤ max (Real.exp (2*a*z)) (Real.exp (2*b*z)) := by
    rcases hc with (rfl | hc)
    · exact le_max_left _ _
    · rw [Set.mem_singleton_iff.mp hc]
      exact le_max_right _ _
  have hf := (weightedL2_norm_eq volume (continuous_intervalSobolevDensity' a b s).measurable
    (intervalSobolevDensity_pos a b s) f).1
  have H : Integrable (fun x ↦ ‖g x‖^2 * θ x) := by
    apply ((hf.comp_mul_left' ht).const_mul ((2*Real.pi)^2)).mono'
      ((hg.norm.pow_const 2).mul hmθ).aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans (hθ₁ x)))]
    change ‖((2*Real.pi : ℝ) : ℂ) * f (t*x) * (Real.exp (c*(t*x)) : ℂ)‖^2 * θ x ≤
      (2*Real.pi)^2 * (‖f (t*x)‖^2 * intervalSobolevDensity a b s (t*x))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpi.le,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, ← Real.exp_nat_mul]
    change ((2*Real.pi)^2 * ‖f (t*x)‖^2) * Real.exp ((2 : ℝ)*(c*(t*x))) * θ x ≤ _
    rw [← mul_assoc (2 : ℝ) c, mul_assoc _ (Real.exp _) (θ x), intervalSobolevDensity, ← mul_assoc ((2*Real.pi)^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (he _) (hθ x) (zero_le_one.trans (hθ₁ x)) (le_max_of_le_left (Real.exp_pos _).le)) (by positivity)
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 (H.mono' (hg.norm.pow_const 2).aestronglyMeasurable ?_),
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_⟩
  · filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_right (sq_nonneg _) (hθ₁ x)
  · apply (integrable_withDensity_iff hmθ.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [Pi.mul_apply, ENNReal.toReal_ofReal (zero_le_one.trans (hθ₁ _))] using H

private theorem endpointFourierInput_abel (c : ℝ) (f : ℝ → ℂ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) (hv : (v : ℝ → ℂ) =ᵐ[volume] endpointFourierInput c f)
    (δ y : ℝ) :
    (∫ x : ℝ, v x * Complex.exp (↑(-(2*Real.pi*δ*|x|) : ℝ) - ↑(2*Real.pi*y*x : ℝ)*Complex.I)) =
      ∫ t : ℝ, f t * Complex.exp (↑(c*t-δ*|t| : ℝ) + ↑(y*t : ℝ)*Complex.I) := by
  let C := 2*Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  let F (t : ℝ) := f t * Complex.exp (↑(c*t-δ*|t| : ℝ) + ↑(y*t : ℝ)*Complex.I)
  calc
    _ = ∫ x : ℝ, C • F (-C*x) := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx, endpointFourierInput, Complex.real_smul, Complex.ofReal_exp]
      change ((C : ℂ)*f (-C*x)*Complex.exp (↑(c*(-C*x) : ℝ))) *
        Complex.exp (↑(-(C*δ*|x|) : ℝ) - ↑(C*y*x : ℝ)*Complex.I) =
          (C : ℂ)*(f (-C*x)*Complex.exp (↑(c*(-C*x)-δ*|-C*x| : ℝ) + ↑(y*(-C*x) : ℝ)*Complex.I))
      rw [mul_assoc _ (Complex.exp _) _, ← Complex.exp_add, abs_mul, abs_neg, abs_of_pos hC, ← mul_assoc (C : ℂ) (f (-C*x))]
      congr 2
      push_cast
      ring
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_mul_left F, smul_smul, inv_neg, abs_neg,
        abs_of_pos (inv_pos.mpr hC), mul_inv_cancel₀ hC.ne', one_smul]

private theorem strip_abel_comparison {a b c σ : ℝ} (hab : a < b) (hc : c ∈ ({a,b} : Set ℝ))
    (hσ : σ ∈ Ioo a b) (hnear : |σ-c| < (b-a)/2) (x : ℝ) :
    σ*x = c*x - |σ-c| * |x| ∨
      (σ*x ≤ ((a+b)/2)*x ∧ c*x - |σ-c| * |x| ≤ ((a+b)/2)*x) := by
  rcases hc with (rfl | hc)
  · rw [abs_of_nonneg (sub_nonneg.mpr hσ.1.le)] at *
    rcases le_total 0 x with hx | hx
    · right
      constructor
      · exact mul_le_mul_of_nonneg_right (by linarith) hx
      · exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hσ.1.le) (abs_nonneg _))).trans
          (mul_le_mul_of_nonneg_right (by linarith) hx)
    · left
      rw [abs_of_nonpos hx]
      ring
  · obtain rfl := Set.mem_singleton_iff.mp hc
    rw [abs_of_nonpos (sub_nonpos.mpr hσ.2.le)] at *
    rcases le_total 0 x with hx | hx
    · left
      rw [abs_of_nonneg hx]
      ring
    · right
      constructor
      · exact mul_le_mul_of_nonpos_right (by linarith) hx
      · exact (sub_le_self _ (mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hσ.2.le)) (abs_nonneg _))).trans
          (mul_le_mul_of_nonpos_right (by linarith) hx)

private theorem strip_abel_boundary {a b c : ℝ} (hab : a < b) (hc : c ∈ ({a,b} : Set ℝ))
    (f : ℝ → ℂ) (hm : Measurable f) (y : ℝ)
    (hin : ∀ d ∈ Ioo a b, Integrable (fun x : ℝ ↦ f x * Complex.exp (verticalPoint d y * (x : ℂ))))
    (w : ℂ) (hw : Tendsto (fun δ : ℝ ↦ ∫ x : ℝ, f x *
      Complex.exp (↑(c*x-δ*|x| : ℝ) + ↑(y*x : ℝ)*Complex.I)) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun d : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (verticalPoint d y * (x : ℂ))) (𝓝[Ioo a b] c) (𝓝 w) := by
  let l := 𝓝[Ioo a b] c
  let m := (a+b)/2
  let K (r x : ℝ) := Complex.exp ((r : ℂ) + ↑(y*x : ℝ)*Complex.I)
  have hK (r x : ℝ) : ‖K r x‖ = Real.exp r := by simp [K, Complex.norm_exp]
  have hM (d x : ℝ) : Complex.exp (verticalPoint d y * (x : ℂ)) = K (d*x) x := by
    unfold K
    congr 1
    push_cast
    ring
  let F (d x : ℝ) := f x * K (d*x) x - f x * K (c*x-|d-c| * |x|) x
  have hδ : Tendsto (fun d : ℝ ↦ |d-c|) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun d : ℝ ↦ |d-c|) := by fun_prop
      simpa only [sub_self, abs_zero] using (hcont.tendsto c).mono_left nhdsWithin_le_nhds
    · filter_upwards [show ∀ᶠ d in l, d ∈ Ioo a b from self_mem_nhdsWithin] with d hd
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      rcases hc with (rfl | hc)
      · exact hd.1.ne'
      · exact (Set.mem_singleton_iff.mp hc).symm ▸ hd.2.ne
  have near : ∀ᶠ d in l, d ∈ Ioo a b ∧ |d-c| < (b-a)/2 :=
    (show ∀ᶠ d in l, d ∈ Ioo a b from self_mem_nhdsWithin).and
      ((tendsto_nhdsWithin_iff.mp hδ).1.eventually (gt_mem_nhds (by linarith)))
  let H (x : ℝ) := 2*(‖f x‖*Real.exp (m*x))
  have hH : Integrable H := by
    have hi := (hin m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩).norm.const_mul 2
    simpa only [H, norm_mul, hM, hK] using hi
  have hFm (d : ℝ) : Measurable (F d) := by dsimp [F,K]; fun_prop
  have hBd {d : ℝ} (hd : d ∈ Ioo a b ∧ |d-c| < (b-a)/2) (x : ℝ) : ‖F d x‖ ≤ H x := by
    rcases strip_abel_comparison hab hc hd.1 hd.2 x with heq | ⟨h₁,h₂⟩
    · simp only [F, heq, sub_self, norm_zero, H]
      positivity
    · refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, hK, H, two_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (norm_nonneg _))
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := l) (F := F) (f := fun _ ↦ (0 : ℂ)) H
    (Eventually.of_forall fun d ↦ (hFm d).aestronglyMeasurable) (near.mono fun _ hd ↦ ae_of_all _ (hBd hd))
    hH (ae_of_all _ fun x ↦ ?_)
  · have hsum := (hlim.add (hw.comp hδ))
    simp only [integral_zero, zero_add] at hsum
    apply hsum.congr' (near.mono fun d hd ↦ ?_)
    let M (x : ℝ) := f x * K (d*x) x
    let D (x : ℝ) := f x * K (c*x-|d-c| * |x|) x
    have hiM : Integrable M := (hin d hd.1).congr (ae_of_all _ fun x ↦ by simp only [M,hM])
    have hiF := hH.mono' (hFm d).aestronglyMeasurable (ae_of_all _ (hBd hd))
    have hiD : Integrable D := (hiM.sub hiF).congr (ae_of_all _ fun x ↦ by dsimp [M,F,D]; abel)
    change (∫ x, M x-D x) + (∫ x, D x) = _
    rw [integral_sub hiM hiD, sub_add_cancel]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [M,hM])
  · have hcont : Continuous (fun d : ℝ ↦ F d x) := by dsimp [F,K]; fun_prop
    simpa only [F, sub_self, abs_zero, zero_mul, sub_zero] using (hcont.tendsto c).mono_left nhdsWithin_le_nhds

/-- Paper: Proposition 10.2.2.4(2), p. 567. On either endpoint line of a
nondegenerate compact base interval, the interior Mellin integral has an almost-everywhere
limit, whose inverse Fourier transform has the required Sobolev weight. -/
theorem scalarIntervalSobolev_boundary_values (a b s : ℝ) (_hab : a < b) (_hs : 0 ≤ s)
    (c : ℝ) (_hc : c ∈ ({a, b} : Set ℝ)) (f : CompactIntervalSobolev volume id a b s) :
    ∃ u : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ y : ℝ ∂volume, Tendsto
        (fun σ : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (verticalPoint σ y * (x : ℂ)))
        (𝓝[Ioo a b] c) (𝓝 (u y))) ∧
      MemLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm u : ℝ → ℂ) 2
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ (s / 2))) := by
  obtain ⟨hg, hg'⟩ := endpointFourierInput_mem a b s _hs c _hc f
  let v := hg.toLp (endpointFourierInput c f)
  let u := (Lp.fourierTransformₗᵢ ℝ ℂ) v
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [fourier_L2_abel_limit v] with y hy
    apply strip_abel_boundary _hab _hc _ (Lp.stronglyMeasurable f).measurable y _ (u y)
    · exact hy.congr (fun δ ↦ endpointFourierInput_abel c f v hg.coeFn_toLp δ y)
    · intro d hd
      obtain ⟨_, hΛ⟩ := scalarIntervalSobolev_eval_interior a b s _hs (verticalPoint d y) (by simpa using hd) 0
      simpa only [pow_zero, mul_one] using (hΛ f).1
  · rw [show (Lp.fourierTransformₗᵢ ℝ ℂ).symm u = v from (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _]
    exact hg'.ae_eq ((withDensity_absolutelyContinuous volume _).ae_eq hg.coeFn_toLp.symm)

private theorem boundaryMoment_le {a b d : ℝ} (hd : d ∈ Icc a b) (N : ℕ) (k : Fin (N + 1)) (x : ℝ) :
    ‖boundaryMoment d k x‖ ^ 2 ≤ intervalSobolevDensity a b (2 * (N : ℝ)) x := by
  have he : Real.exp (2 * d * x) ≤ max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
    rcases le_total 0 x with hx | hx
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hd.2]) hx)).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith [hd.1]) hx)).trans (le_max_left _ _)
  have hk : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
  have hp : (|x| ^ (k : ℕ)) ^ 2 ≤ (1 + x ^ 2) ^ N := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) (by linarith) (k : ℕ)).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) hk)
  rw [boundaryMoment, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, intervalSobolevDensity,
    mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast, mul_comm _ ((1 + x ^ 2) ^ N)]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul hp he (Real.exp_pos _).le (by positivity)

private theorem boundaryMoment_operator (a b d : ℝ) (hd : d ∈ Icc a b) (N : ℕ) (k : Fin (N + 1)) :
    let E := CompactIntervalSobolev volume id a b (2 * (N : ℝ))
    ∃ L : E →L[ℂ] Lp ℂ 2 (volume : Measure ℝ), ∀ f,
      (L f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment d k x := by
  intro E
  have h := weightedL2_multiply volume (θ := fun _ ↦ 1) (continuous_intervalSobolevDensity' a b _).measurable
    measurable_const (intervalSobolevDensity_pos _ _ _) (fun _ ↦ zero_lt_one) (boundaryMoment d k)
    (continuous_boundaryMoment _ _).measurable (fun x ↦ (mul_one _).le.trans (boundaryMoment_le hd N k x))
  have hη : volume.withDensity (fun _ : ℝ ↦ ENNReal.ofReal 1) = volume := by simp
  rw [hη] at h
  exact ⟨h.choose, fun f ↦ (h.choose_spec f).2⟩

private theorem intervalSobolev_base_ac {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (hr : Measurable r) (a b s : ℝ) :
    μ ≪ intervalSobolevMeasure μ r a b s := by
  exact withDensity_absolutelyContinuous'
    ((continuous_intervalSobolevDensity' a b s).measurable.comp hr).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (intervalSobolevDensity_pos a b s (r x))).ne')

private theorem intervalSobolev_exp_le {a b d : ℝ} (hd : d ∈ Icc a b) (x : ℝ) :
    Real.exp (2 * d * x) ≤ max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
  rcases le_total 0 x with hx | hx
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hd.2]) hx))
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith [hd.1]) hx))

private theorem intervalSobolev_line_twist (a b s d : ℝ) (hd : d ∈ Icc a b) :
    ∃ L : CompactIntervalSobolev volume id a b s →L[ℂ] CompactIntervalSobolev volume id 0 0 s,
      ∀ f, (L f : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (d * x) : ℂ) * f x := by
  obtain ⟨L, hL⟩ := weightedL2_multiply volume (continuous_intervalSobolevDensity' a b s).measurable
    (continuous_intervalSobolevDensity' 0 0 s).measurable (intervalSobolevDensity_pos a b s)
    (intervalSobolevDensity_pos 0 0 s) (fun x : ℝ ↦ (Real.exp (d * x) : ℂ)) (by fun_prop)
    (fun x ↦ by
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
        intervalSobolevDensity, mul_zero, zero_mul, Real.exp_zero, max_self, one_mul, Nat.cast_ofNat]
      rw [← mul_assoc (2 : ℝ) d x]
      exact mul_le_mul_of_nonneg_right (intervalSobolev_exp_le hd x) (by positivity))
  exact ⟨L, fun f ↦ (hL f).2.mono fun x hx ↦ hx.trans (mul_comm _ _)⟩

/-- The Mellin equivalence acts by twisting the common physical representative on each line. -/
private theorem scalarIntervalSobolev_mellin_twist (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) :
    ∃ M : scalarIntervalSobolevFamily I s ≃L[ℂ] hardySobolevIntervalTraces I s,
      ∀ u (σ : I) (D : SobolevSubinterval I),
        ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x := by
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_endpoints I univ hI hconn hne s hs
    isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨j, -, hj, hjrep⟩ := scalarIntervalSobolev_dense I univ hI hconn hne s hs
    isOpen_univ ordConnected_univ (subset_univ _)
  refine ⟨M, fun u σ D ↦ ?_⟩
  let S : SobolevSubinterval I := ⟨σ, σ, le_rfl, fun x hx ↦
    show x ∈ I from (le_antisymm hx.2 hx.1) ▸ σ.property⟩
  obtain ⟨L, hL⟩ := intervalSobolev_line_twist σ σ s σ ⟨le_rfl, le_rfl⟩
  have heq (w : scalarIntervalSobolevFamily I s) : (M w).val σ = L (w.val S) := by
    refine hj.induction_on w (isClosed_eq
      ((continuous_apply σ).comp (continuous_subtype_val.comp M.continuous))
      (L.continuous.comp ((continuous_apply S).comp continuous_subtype_val))) fun f ↦ ?_
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
    filter_upwards [(hM f (j f) (hjrep f) σ).2, hjrep f S, hL ((j f).val S)] with x hx hfx hLx
    rw [hx, hLx, hfx]
  obtain ⟨f, -, hf⟩ := scalarIntervalSobolevFamily_representative I hI hconn hne s hs u
  rw [heq]
  exact (hL (u.val S)).trans ((hf S).trans (hf D).symm |>.mono
    fun x hx ↦ congrArg ((Real.exp (σ * x) : ℂ) * ·) hx)

private theorem intervalSobolev_twist_continuous {a b s : ℝ}
    (f : CompactIntervalSobolev volume id a b s)
    (v : Icc a b → CompactIntervalSobolev volume id 0 0 s)
    (hv : ∀ d, (v d : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (d * x) : ℂ) * f x) :
    Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro c
  let ρ (x : ℝ) := intervalSobolevDensity a b s x
  let θ (x : ℝ) := intervalSobolevDensity 0 0 s x
  let W (d x : ℝ) := (Real.exp (d * x) : ℂ) * f x
  let B (d x : ℝ) := ‖W d x - W c x‖ ^ 2 * θ x
  have hρ := (weightedL2_norm_eq volume (continuous_intervalSobolevDensity' a b s).measurable
    (intervalSobolevDensity_pos a b s) f).1
  have hθ (x : ℝ) : 0 < θ x := intervalSobolevDensity_pos _ _ _ _
  have hbound (d : Icc a b) (x : ℝ) : ‖W d x‖ ^ 2 * θ x ≤ ‖f x‖ ^ 2 * ρ x := by
    simp only [W, θ, ρ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul, intervalSobolevDensity, mul_zero, zero_mul, Real.exp_zero, max_self, one_mul,
      Nat.cast_ofNat, ← mul_assoc (2 : ℝ) (d : ℝ) x]
    rw [mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (intervalSobolev_exp_le d.property x)
        (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)
  have hmeas (d : Icc a b) : AEStronglyMeasurable (B d) volume := by
    have hW (e : ℝ) : Measurable (W e) :=
      (by fun_prop : Measurable (fun x : ℝ ↦ (Real.exp (e * x) : ℂ))).mul
        (Lp.stronglyMeasurable f).measurable
    exact ((((hW d).sub (hW c)).norm.pow_const 2).mul
      (continuous_intervalSobolevDensity' 0 0 s).measurable).aestronglyMeasurable
  have hB (d : Icc a b) (x : ℝ) : ‖B d x‖ ≤ 4 * (‖f x‖ ^ 2 * ρ x) := by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hθ x).le)]
    have h := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_sub_le (W d x) (W c x))) (hθ x).le
    have hp := mul_nonneg (sq_nonneg (‖W d x‖ - ‖W c x‖)) (hθ x).le
    nlinarith [hbound d x, hbound c x]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 c) (F := fun d : Icc a b ↦ B d) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ 4 * (‖f x‖ ^ 2 * ρ x)) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun d ↦ ae_of_all _ (hB d)) (hρ.const_mul 4) (ae_of_all _ fun x ↦ ?_)
  · have hnorm (d : Icc a b) : dist (v d) (v c) = √(∫ x, B d x) := by
      rw [dist_eq_norm, (weightedL2_norm_eq volume (continuous_intervalSobolevDensity' 0 0 s).measurable
        (intervalSobolevDensity_pos 0 0 s) (v d - v c)).2]
      congr 1
      apply integral_congr_ae
      filter_upwards [(intervalSobolev_base_ac volume id measurable_id 0 0 s).ae_eq
        (Lp.coeFn_sub (v d) (v c)), hv d, hv c] with x hx hd hc
      simp only [B, θ, Pi.sub_apply] at hx ⊢
      rw [hx, hd, hc]
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, integral_zero, Real.sqrt_zero, ← hnorm] using
      (Real.continuous_sqrt.tendsto (∫ _ : ℝ, (0 : ℝ))).comp ht
  · have hcont : Continuous (fun d : Icc a b ↦ B d x) := by dsimp [B,W]; fun_prop
    simpa only [B, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] using hcont.tendsto c

private theorem intervalSobolev_line_unweighted (s : ℝ) (hs : 0 ≤ s) :
    ∃ L : CompactIntervalSobolev volume id 0 0 s →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f, (L f : ℝ → ℂ) =ᵐ[volume] f := by
  have h := weightedL2_multiply volume (θ := fun _ : ℝ ↦ 1)
    (continuous_intervalSobolevDensity' 0 0 s).measurable measurable_const
    (intervalSobolevDensity_pos _ _ _) (fun _ ↦ zero_lt_one)
    (fun _ ↦ (1 : ℂ)) measurable_const (fun x ↦ by
      simp only [norm_one, one_pow, one_mul, intervalSobolevDensity, mul_zero, zero_mul, Real.exp_zero, max_self]
      exact Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith))
  rw [show volume.withDensity (fun _ : ℝ ↦ ENNReal.ofReal 1) = volume by simp] at h
  exact ⟨h.choose, fun f ↦ by simpa only [mul_one] using (h.choose_spec f).2⟩

private theorem angularFourier_mellin_line {f : ℝ → ℂ} (d : ℝ)
    (v : Lp ℂ 2 (volume : Measure ℝ))
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (d * x) : ℂ) * f x)
    (hf : Integrable (fun x ↦ f x * Complex.exp ((d : ℂ) * (x : ℂ)))) :
    (angularFourier v : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ ∫ x : ℝ, f x * Complex.exp (verticalPoint d y * (x : ℂ)) := by
  have hi : Integrable (fun x ↦ (Real.exp (d * x) : ℂ) * f x) :=
    hf.congr (ae_of_all _ fun x ↦ by
      change f x * Complex.exp ((d : ℂ) * (x : ℂ)) = (Real.exp (d * x) : ℂ) * f x
      rw [Complex.ofReal_exp, Complex.ofReal_mul, mul_comm])
  have h := (angularFourier_apply v hi hv).trans (ae_of_all _ fun y ↦ integral_congr_ae
    (ae_of_all _ fun x ↦ by
      change (Real.exp (d * x) : ℂ) * f x * Complex.exp ((y * x : ℝ) * Complex.I) =
        f x * Complex.exp (verticalPoint d y * (x : ℂ))
      rw [show (Real.exp (d * x) : ℂ) * f x = f x * boundaryMoment d 0 x by
        simp only [boundaryMoment, pow_zero, one_mul, mul_comm]]
      simpa only [pow_zero, mul_one] using boundaryMoment_kernel (f x) d y x 0))
  have hae : ae sobolevAngularHaar = ae (volume : Measure ℝ) :=
    Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' _
  simpa only [Filter.EventuallyEq, hae] using h

private theorem angularFourier_mellin_boundary {a b s : ℝ} (hab : a < b) (hs : 0 ≤ s)
    (c : Icc a b) (hc : c.val ∈ ({a,b} : Set ℝ))
    (f : CompactIntervalSobolev volume id a b s) (v : Icc a b → Lp ℂ 2 (volume : Measure ℝ))
    (hcont : Continuous v)
    (hv : ∀ d, (v d : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (d * x) : ℂ) * f x) :
    ∀ᵐ y ∂volume, Tendsto
      (fun d : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (verticalPoint d y * (x : ℂ)))
      (𝓝[Ioo a b] c.val) (𝓝 (angularFourier (v c) y)) := by
  have hcl : c.val ∈ closure (Ioo a b) := (closure_Ioo hab.ne).symm ▸ c.property
  obtain ⟨d, hd, hdc⟩ := mem_closure_iff_seq_limit.mp hcl
  let e (n : ℕ) : Icc a b := ⟨d n, (Ioo_subset_Icc_self (hd n))⟩
  have he : Tendsto e atTop (𝓝 c) := tendsto_subtype_rng.mpr hdc
  obtain ⟨ψ, hψ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (angularFourier.continuous.tendsto (v c) |>.comp (hcont.tendsto c |>.comp he))).exists_seq_tendsto_ae
  let M (d y : ℝ) := ∫ x : ℝ, f x * Complex.exp (verticalPoint d y * (x : ℂ))
  have hline (n : ℕ) : (angularFourier (v (e n)) : ℝ → ℂ) =ᵐ[volume] M (d n) := by
    obtain ⟨_, hL⟩ := scalarIntervalSobolev_eval_interior a b s hs (d n : ℂ)
      (by simpa using hd n) 0
    exact angularFourier_mellin_line (d n) _ (hv (e n))
      (by simpa only [pow_zero, mul_one] using (hL f).1)
  have hae : ae sobolevAngularHaar = ae (volume : Measure ℝ) :=
    Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' _
  rw [hae] at hlim
  obtain ⟨w, hw, -⟩ := scalarIntervalSobolev_boundary_values a b s hab hs c hc f
  have hseq := (tendsto_nhdsWithin_iff.mpr ⟨hdc, Eventually.of_forall hd⟩).comp hψ.tendsto_atTop
  filter_upwards [ae_all_iff.mpr hline, hlim, hw] with y hy hy' hwy
  have hboundary : w y = angularFourier (v c) y := tendsto_nhds_unique (hwy.comp hseq)
    (hy'.congr fun i ↦ hy (ψ i))
  simpa only [hboundary] using hwy

private theorem intervalSobolev_interior_bracket {I : Set ℝ} (hconn : OrdConnected I)
    {x : ℝ} (hx : x ∈ interior I) :
    ∃ D : SobolevSubinterval I, x ∈ Ioo D.left D.right := by
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have ha : x - ε / 2 ∈ I := hεI (by
    rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
    linarith)
  have hb : x + ε / 2 ∈ I := hεI (by
    rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
      abs_of_pos (by positivity)]
    linarith)
  exact ⟨⟨x - ε / 2, x + ε / 2, by linarith, hconn.out ha hb⟩, by constructor <;> linarith⟩

private theorem intervalSobolev_boundary_bracket {I : Set ℝ}
    (hconn : OrdConnected I) (hint : (interior I).Nonempty) (c : I) (hc : c.val ∈ frontier I) :
    ∃ (D : SobolevSubinterval I) (_hcD : c.val ∈ Icc D.left D.right),
      D.left < D.right ∧ c.val ∈ ({D.left, D.right} : Set ℝ) ∧
        Ioo D.left D.right ∈ 𝓝[interior I] c.val ∧
        (Subtype.val ⁻¹' Icc D.left D.right : Set I) ∈ 𝓝 c := by
  obtain ⟨d, hd⟩ := hint
  have hci : c.val ∉ interior I := hc.2
  have hdI := interior_subset hd
  have hne : c.val ≠ d := fun h ↦ hci (h ▸ hd)
  rcases hne.lt_or_gt with h | h
  · have hlo : ∀ x ∈ I, c.val ≤ x := fun x hx ↦ le_of_not_gt fun hxc ↦
      hci (interior_maximal (Ioo_subset_Icc_self.trans (hconn.out hx hdI)) isOpen_Ioo ⟨hxc, h⟩)
    let D : SobolevSubinterval I := ⟨c, d, h.le, hconn.out c.property hdI⟩
    refine ⟨D, ⟨le_rfl, h.le⟩, h, by simp [D], ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin (s := interior I) (a := c.val),
        nhdsWithin_le_nhds (Iio_mem_nhds h)] with x hx hxd
      exact ⟨lt_of_le_of_ne (hlo x (interior_subset hx)) (fun he ↦ hci ((show c.val = x from he).symm ▸ hx)), hxd⟩
    · filter_upwards [continuous_subtype_val.tendsto c (Iio_mem_nhds h)] with x hx
      exact ⟨hlo x x.property, hx.le⟩
  · have hhi : ∀ x ∈ I, x ≤ c.val := fun x hx ↦ le_of_not_gt fun hcx ↦
      hci (interior_maximal (Ioo_subset_Icc_self.trans (hconn.out hdI hx)) isOpen_Ioo ⟨h, hcx⟩)
    let D : SobolevSubinterval I := ⟨d, c, h.le, hconn.out hdI c.property⟩
    refine ⟨D, ⟨h.le, le_rfl⟩, h, by simp [D], ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin (s := interior I) (a := c.val),
        nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx hdx
      exact ⟨hdx, lt_of_le_of_ne (hhi x (interior_subset hx)) (fun he ↦ hci ((show x = c.val from he) ▸ hx))⟩
    · filter_upwards [continuous_subtype_val.tendsto c (Ioi_mem_nhds h)] with x hx
      exact ⟨hx.le, hhi x x.property⟩

/-- Paper: Proposition 10.2.2.4(2), p. 567. The interior representative is
holomorphic. Its line values and almost-everywhere endpoint limits are the angular Fourier
transforms of the stored inverse traces. Those inverse traces converge in fractional norm. -/
theorem hardySobolevIntervalTraces_boundary_values (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hint : (interior I).Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (u : hardySobolevIntervalTraces I s) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Complex.re ⁻¹' interior I) ∧
      (∀ σ : I, ∃ v : Lp ℂ 2 (volume : Measure ℝ), (v : ℝ → ℂ) =ᵐ[volume] u.val σ ∧
        (σ.val ∈ interior I → (angularFourier v : ℝ → ℂ) =ᵐ[volume] fun y ↦ F (verticalPoint σ y)) ∧
        (σ.val ∈ frontier I → ∀ᵐ y : ℝ ∂volume, Tendsto (fun d ↦ F (verticalPoint d y))
          (𝓝[interior I] σ.val) (𝓝 (angularFourier v y)))) ∧
      ∀ b : I, b.val ∈ frontier I →
        Tendsto (fun d : I ↦ u.val d) (𝓝[Subtype.val ⁻¹' interior I] b) (𝓝 (u.val b)) := by
  have hne : I.Nonempty := hint.mono interior_subset
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_twist I hI hconn hne s hs
  let w := M.symm u
  have hw (σ : I) (D : SobolevSubinterval I) :
      (u.val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * w.val D x := by
    simpa only [w, M.apply_symm_apply] using hM w σ D
  obtain ⟨f, -, hf⟩ := scalarIntervalSobolevFamily_representative I hI hconn hne s hs w
  let F (z : ℂ) := ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))
  have hF (D : SobolevSubinterval I) (z : ℂ) :
      (∫ x : ℝ, w.val D x * Complex.exp (z * (x : ℂ))) = F z :=
    integral_congr_ae ((hf D).mono fun x hx ↦ congrArg (· * Complex.exp (z * (x : ℂ))) hx)
  obtain ⟨L, hL⟩ := intervalSobolev_line_unweighted s hs
  have hcont (D : SobolevSubinterval I) :
      Continuous (fun d : Icc D.left D.right ↦ u.val ⟨d, D.subset d.property⟩) :=
    intervalSobolev_twist_continuous (w.val D) _ (fun d ↦ hw ⟨d, D.subset d.property⟩ D)
  refine ⟨F, ?_, fun c ↦ ⟨L (u.val c), hL _, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨D, hD⟩ := intervalSobolev_interior_bracket hconn hz
    rw [← funext (hF D)]
    have hdiff := ((scalarIntervalSobolev_mellin_holomorphic D.left D.right s
      (hD.1.trans hD.2) hs).1 (w.val D)).2
    exact (hdiff.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hD)).differentiableWithinAt
  · intro hc
    obtain ⟨D, hD⟩ := intervalSobolev_interior_bracket hconn hc
    obtain ⟨_, hΛ⟩ := scalarIntervalSobolev_eval_interior D.left D.right s hs (c.val : ℂ)
      (by simpa using hD) 0
    exact (angularFourier_mellin_line c (L (u.val c)) ((hL _).trans (hw c D))
      (by simpa only [pow_zero, mul_one] using (hΛ (w.val D)).1)).trans
        (ae_of_all _ fun y ↦ hF D (verticalPoint c y))
  · intro hc
    obtain ⟨D, hcD, hD, hce, hnear, -⟩ := intervalSobolev_boundary_bracket hconn hint c hc
    let v (d : Icc D.left D.right) := L (u.val ⟨d, D.subset d.property⟩)
    have hb := angularFourier_mellin_boundary hD hs ⟨c, hcD⟩ hce (w.val D) v
      (L.continuous.comp (hcont D)) (fun d ↦ (hL _).trans (hw ⟨d, D.subset d.property⟩ D))
    filter_upwards [hb] with y hy
    exact (hy.congr fun d ↦ hF D (verticalPoint d y)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnear))
  · intro c hc
    obtain ⟨D, hcD, -, -, -, hnear⟩ := intervalSobolev_boundary_bracket hconn hint c hc
    let T : Set I := Subtype.val ⁻¹' Icc D.left D.right
    have hloc : ContinuousOn (fun d : I ↦ u.val d) T := by
      rw [continuousOn_iff_continuous_domRestrict]
      let e (x : T) : Icc D.left D.right := ⟨x.val.val, x.property⟩
      have he : Continuous e :=
        (continuous_subtype_val.comp (continuous_subtype_val : Continuous (Subtype.val : T → I))).subtype_mk _
      exact (hcont D).comp he
    exact ((hloc c hcD).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds hnear))

private theorem boundaryMoment_limit_exists (a b : ℝ) (hab : a < b) (N : ℕ)
    (c : ℝ) (hc : c ∈ ({a,b} : Set ℝ))
    (f : CompactIntervalSobolev volume id a b (2 * (N : ℝ))) (k : Fin (N+1)) :
    ∃ w : Lp ℂ 2 (volume : Measure ℝ), ∀ᵐ y ∂volume, Tendsto
      (fun d : ℝ ↦ ∫ x : ℝ, f x * (x : ℂ) ^ (k : ℕ) * Complex.exp (verticalPoint d y * (x : ℂ)))
      (𝓝[Ioo a b] c) (𝓝 (w y)) := by
  have hp (x : ℝ) : (|x| ^ (k : ℕ)) ^ 2 ≤ (1 + x ^ 2) ^ N := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) (by linarith) (k : ℕ)).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) (Nat.lt_succ_iff.mp k.isLt))
  have h := weightedL2_multiply volume (continuous_intervalSobolevDensity' a b (2 * (N : ℝ))).measurable
    (continuous_intervalSobolevDensity' a b 0).measurable (intervalSobolevDensity_pos _ _ _)
    (intervalSobolevDensity_pos _ _ _) (fun x : ℝ ↦ (x : ℂ) ^ (k : ℕ)) (by fun_prop) (fun x ↦ ?_)
  · let q := h.choose f
    obtain ⟨w, hw, -⟩ := scalarIntervalSobolev_boundary_values a b 0 hab le_rfl c hc q
    refine ⟨w, hw.mono fun y hy ↦ ?_⟩
    apply hy.congr fun d ↦ integral_congr_ae ?_
    exact ((h.choose_spec f).2).mono fun x hx ↦ congrArg (· * Complex.exp (verticalPoint d y * (x : ℂ))) hx
  · simp only [intervalSobolevDensity, zero_div, Real.rpow_zero, mul_one, show 2 * (N : ℝ) / 2 = (N : ℝ) by ring,
      Real.rpow_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hp x) (le_max_of_le_left (Real.exp_pos _).le)

private theorem boundaryMoment_tendsto {a b c : ℝ} (hc : c ∈ Icc a b) (N : ℕ) (k : Fin (N+1))
    (f : CompactIntervalSobolev volume id a b (2 * (N : ℝ))) {d : ℕ → ℝ}
    (hd : ∀ n, d n ∈ Icc a b) (hdc : Tendsto d atTop (𝓝 c))
    (u : ℕ → Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure ℝ))
    (hu : ∀ n, (u n : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment (d n) k x)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment c k x) : Tendsto u atTop (𝓝 v) := by
  let ρ := intervalSobolevDensity a b (2 * (N : ℝ))
  have hρ := (weightedL2_norm_eq volume (continuous_intervalSobolevDensity' a b _).measurable
    (intervalSobolevDensity_pos a b _) f).1
  have hb (e : ℝ) (he : e ∈ Icc a b) (x : ℝ) : ‖f x * boundaryMoment e k x‖^2 ≤ ‖f x‖^2 * ρ x := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (boundaryMoment_le he N k x) (sq_nonneg _)
  let F (n : ℕ) (x : ℝ) := ‖(u n - v) x‖ ^ 2
  have hrep (n : ℕ) : ∀ᵐ x : ℝ, (u n - v) x = f x * boundaryMoment (d n) k x - f x * boundaryMoment c k x := by
    filter_upwards [Lp.coeFn_sub (u n) v, hu n, hv] with x h₁ h₂ h₃
    simpa only [Pi.sub_apply, h₂, h₃] using h₁
  have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ 4 * (‖f x‖^2 * ρ x)) (fun n ↦ (Lp.aestronglyMeasurable (u n - v)).norm.pow 2)
    (hρ.const_mul 4) (fun n ↦ ?_) ?_
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, F, L2.integral_sq_norm (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _),
      integral_zero, Real.sqrt_zero, dist_eq_norm] using ht
  · filter_upwards [hrep n] with x hx
    simp only [F, Real.norm_of_nonneg (sq_nonneg _), hx]
    have hh := sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.2
      (norm_sub_le (f x * boundaryMoment (d n) k x) (f x * boundaryMoment c k x))
    nlinarith [hb _ (hd n) x, hb _ hc x,
      sq_nonneg (‖f x * boundaryMoment (d n) k x‖ - ‖f x * boundaryMoment c k x‖)]
  · filter_upwards [ae_all_iff.mpr hrep] with x hx
    have hcont : Continuous (fun e : ℝ ↦ ‖f x * boundaryMoment e k x - f x * boundaryMoment c k x‖ ^ 2) := by
      unfold boundaryMoment
      fun_prop
    have hh := (hcont.tendsto c).comp hdc
    simpa only [Function.comp_def, F, hx, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hh

private theorem boundaryMoment_mem_trace (a b : ℝ) (hab : a ≤ b) (N : ℕ) (c : ℝ)
    (L : Fin (N+1) → CompactIntervalSobolev volume id a b (2 * (N : ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hL : ∀ k f, (L k f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment c k x)
    (f : CompactIntervalSobolev volume id a b (2 * (N : ℝ))) :
    (WithLp.toLp 2 (fun _ : Unit ↦ WithLp.toLp 2 (fun k : Fin (N + 1) ↦ (Real.sqrt (N.choose k) : ℂ) • angularFourier (L k f)))) ∈
      hardySobolevTraceClosure (fun _ : Unit ↦ c) N sobolevAngularHaar := by
  let ν := sobolevAngularHaar
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  let : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  let E := CompactIntervalSobolev volume id a b (2 * (N : ℝ))
  let T (v : E) := WithLp.toLp 2 (fun _ : Unit ↦ WithLp.toLp 2 (fun k : Fin (N + 1) ↦ (Real.sqrt (N.choose k) : ℂ) • angularFourier (L k v)))
  have ht : Continuous T := by
    dsimp only [T]
    fun_prop
  let H := hardySobolevTraceClosure (fun _ : Unit ↦ c) N ν
  have hclosed : IsClosed (H : Set (PiLp 2 (fun _ : Unit ↦ PiLp 2 (fun _ : Fin (N+1) ↦ Lp ℂ 2 ν)))) := by
    apply Submodule.isClosed_topologicalClosure
  obtain ⟨j, -, hj, hrep⟩ := scalarIntervalSobolev_dense_prev a b (2 * (N : ℝ)) hab (by positivity)
    univ isOpen_univ ordConnected_univ (subset_univ _)
  apply hj.induction_on (p := fun v ↦ T v ∈ H) f (hclosed.preimage ht)
  intro φ
  let S := scalarTraceFamily (fun _ : Unit ↦ c) N univ (fun _ ↦ trivial) ν
  have heq : T (j φ) = S φ := by
    ext i k : 2
    apply Lp.ext
    have hφ (x : ℝ) : scalarMomentTwist univ ⟨c, trivial⟩ k φ x = φ.val x * boundaryMoment c k x := by
      rw [scalarMomentTwist_apply, boundaryMoment]
      ring
    have hi : Integrable (fun x ↦ φ.val x * boundaryMoment c k x) :=
      (scalarMomentTwist univ ⟨c, trivial⟩ k φ).integrable.congr (ae_of_all _ hφ)
    have hinput := (hL k (j φ)).trans ((hrep φ).mono fun x hx ↦ congrArg (· * boundaryMoment c k x) hx)
    apply (Lp.coeFn_smul _ _).trans
    have hs := scalarTraceFamily_rep (fun _ : Unit ↦ c) N isOpen_univ (fun _ ↦ trivial) ν φ i k
    apply Filter.EventuallyEq.trans _ hs.symm
    filter_upwards [angularFourier_apply (L k (j φ)) hi hinput] with y hy
    rw [Pi.smul_apply, smul_eq_mul, hy, scalarDecay_mellin_deriv isOpen_univ φ k (mem_univ _),
      mellin_logProfile (fun x : ℝ ↦ (x : ℂ)^(k : ℕ) * φ.val x)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ (boundaryMoment_kernel _ _ _ _ _).trans (by ring))
  rw [heq]
  have he := scalarTraceFamily_closure (fun _ : Unit ↦ c) N ν
  change S φ ∈ hardySobolevTraceClosure _ _ _
  rw [← he]
  exact S.range.le_topologicalClosure (LinearMap.mem_range_self S φ)

private theorem boundaryMoment_identify (a b : ℝ) (hab : a < b) (N : ℕ)
    (c : ℝ) (hc : c ∈ ({a,b} : Set ℝ)) (hc' : c ∈ Icc a b)
    (f : CompactIntervalSobolev volume id a b (2 * (N : ℝ))) (k : Fin (N+1))
    (v : Lp ℂ 2 (volume : Measure ℝ)) (hv : (v : ℝ → ℂ) =ᵐ[volume] fun x ↦ f x * boundaryMoment c k x) :
    ∀ᵐ y ∂volume, Tendsto
      (fun d : ℝ ↦ ∫ x : ℝ, f x * (x : ℂ) ^ (k : ℕ) * Complex.exp (verticalPoint d y * (x : ℂ)))
      (𝓝[Ioo a b] c) (𝓝 (angularFourier v y)) := by
  have hcl : c ∈ closure (Ioo a b) := (closure_Ioo hab.ne).symm ▸ hc'
  obtain ⟨d, hd, hdc⟩ := mem_closure_iff_seq_limit.mp hcl
  have hd' (n) : d n ∈ Icc a b := ⟨(hd n).1.le, (hd n).2.le⟩
  let u (n : ℕ) := (boundaryMoment_operator a b (d n) (hd' n) N k).choose f
  have hu (n) := (boundaryMoment_operator a b (d n) (hd' n) N k).choose_spec f
  have hl := boundaryMoment_tendsto hc' N k f hd' hdc u v hu hv
  obtain ⟨ψ, hψ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ((angularFourier.continuous.tendsto v).comp hl)).exists_seq_tendsto_ae
  let M (d y : ℝ) := ∫ x : ℝ, f x * (x : ℂ) ^ (k : ℕ) * Complex.exp (verticalPoint d y * (x : ℂ))
  have hi (n) : (angularFourier (u n) : ℝ → ℂ) =ᵐ[sobolevAngularHaar] M (d n) := by
    obtain ⟨_, hn⟩ := scalarIntervalSobolev_eval_interior a b (2 * (N : ℝ)) (by positivity) (d n : ℂ)
      (by simpa using hd n) k
    have hg : Integrable (fun x ↦ f x * boundaryMoment (d n) k x) := by
      apply (hn f).1.congr (ae_of_all _ fun x ↦ ?_)
      rw [boundaryMoment, Complex.ofReal_exp, Complex.ofReal_mul]
      exact mul_assoc _ _ _
    exact (angularFourier_apply _ hg (hu n)).trans (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun x ↦ boundaryMoment_kernel _ _ _ _ _))
  have hae : ae sobolevAngularHaar = ae (volume : Measure ℝ) :=
    Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' _
  have hi' (n) : ∀ᵐ y ∂volume, angularFourier (u n) y = M (d n) y := by
    simpa only [Filter.EventuallyEq, hae] using hi n
  rw [hae] at hlim
  obtain ⟨w, hw⟩ := boundaryMoment_limit_exists a b hab N c hc f k
  have hseq := (tendsto_nhdsWithin_iff.mpr ⟨hdc, Eventually.of_forall hd⟩).comp hψ.tendsto_atTop
  filter_upwards [ae_all_iff.mpr hi', hlim, hw] with y hy hy' hw'
  have hboundary : w y = angularFourier v y := tendsto_nhds_unique (hw'.comp hseq)
    (hy'.congr fun i ↦ hy (ψ i))
  rwa [← hboundary]

/-- Paper: Proposition 10.2.2.4(2), p. 567. At even degree the almost-everywhere endpoint
limits of the moments from order zero through N are the traces of one element of the
Hardy–Sobolev space on that line. -/
theorem scalarIntervalSobolev_boundary_traces (a b : ℝ) (_hab : a < b) (N : ℕ)
    (c : ℝ) (_hc : c ∈ ({a, b} : Set ℝ))
    (f : CompactIntervalSobolev volume id a b (2 * (N : ℝ))) :
    ∃ u : ScalarLineHardySobolev c N,
      ∀ k : Fin (N + 1), ∀ᵐ y : ℝ ∂volume, Tendsto
        (fun σ : ℝ ↦ (Real.sqrt (N.choose k) : ℂ) * ∫ x : ℝ, f x * (x : ℂ) ^ (k : ℕ) *
          Complex.exp (verticalPoint σ y * (x : ℂ)))
        (𝓝[Ioo a b] c) (𝓝 (u.val () k y)) := by
  have hc : c ∈ Icc a b := by
    rcases _hc with (rfl | hc)
    · exact left_mem_Icc.mpr _hab.le
    · rw [Set.mem_singleton_iff.mp hc]
      exact right_mem_Icc.mpr _hab.le
  let L (k : Fin (N+1)) := (boundaryMoment_operator a b c hc N k).choose
  have hL (k : Fin (N+1)) := (boundaryMoment_operator a b c hc N k).choose_spec
  refine ⟨⟨_, boundaryMoment_mem_trace a b _hab.le N c L hL f⟩, fun k ↦ ?_⟩
  have he := Lp.coeFn_smul (Real.sqrt (N.choose k) : ℂ) (angularFourier (L k f))
  have hae : ae sobolevAngularHaar = ae (volume : Measure ℝ) :=
    Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' _
  change ∀ᵐ y ∂sobolevAngularHaar, _ at he
  rw [hae] at he
  filter_upwards [boundaryMoment_identify a b _hab N c _hc hc f k _ (hL k f),
    he] with y hy hval
  exact hval.symm ▸ tendsto_const_nhds.mul hy

/-- Paper: Corollary 10.2.2.5(1), p. 568. The kth complex derivative of the
Mellin integral on the open strip equals the absolutely convergent kth moment.
Deviation: State the compact-base assertion in logarithmic coordinates. -/
theorem scalarIntervalSobolev_iteratedDeriv_mellin (a b s : ℝ) (_hs : 0 ≤ s)
    (f : CompactIntervalSobolev volume id a b s) (k : ℕ) (z : ℂ) (_hz : z.re ∈ Ioo a b) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (w * (x : ℂ))) z ∧
      Integrable (fun x : ℝ ↦ f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) ∧
      iteratedDeriv k (fun w : ℂ ↦ ∫ x : ℝ, f x * Complex.exp (w * (x : ℂ))) z =
        ∫ x : ℝ, f x * (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) := by
  refine iteratedDeriv_exp_moment (fun σ hσ n ↦ ?_) k _hz
  obtain ⟨_, hΛ⟩ := scalarIntervalSobolev_eval_interior a b s _hs (σ : ℂ)
    (by rwa [Complex.ofReal_re]) n
  exact (hΛ f).1

/-- A class that agrees almost everywhere with a test profile vanishing outside `U` has the
Mellin derivative of the profile as its moment against the kernel cut off to `U`. -/
private theorem integral_cutoff_moment_eq_iteratedDeriv_mellin
    (f : PositiveRealExponentialDecay univ) {u : ℝ → ℂ} (hu : u =ᵐ[volume] f.val)
    {U : Set ℝ} (hU : ∀ x, x ∉ U → f.val x = 0) (k : ℕ) (z : ℂ) :
    ∫ x : ℝ, u x * U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x =
      iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z := by
  have hint : ∀ σ ∈ Ioo (z.re - 1) (z.re + 1), ∀ n : ℕ, Integrable
      (fun x : ℝ ↦ f.val x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) volume :=
    fun σ _ n ↦ integrable_logExponentialDecay_moment f σ n
  have hmel : mellin (fun t ↦ f.val (Real.log t)) =
      fun w : ℂ ↦ ∫ x : ℝ, f.val x * Complex.exp (w * (x : ℂ)) :=
    funext fun w ↦ mellin_comp_log_eq f.val w
  rw [hmel, (iteratedDeriv_exp_moment hint k ⟨by linarith, by linarith⟩).2.2]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  by_cases hmem : x ∈ U
  · rw [Set.indicator_of_mem hmem, hx, mul_assoc]
  · rw [Set.indicator_of_notMem hmem, hU x hmem, mul_zero, zero_mul, zero_mul]

/-- The squared modulus of the moment kernel. -/
private theorem norm_sq_moment_kernel (k : ℕ) (z : ℂ) (x : ℝ) :
    ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 = x ^ (2 * k) * Real.exp (2 * z.re * x) := by
  have hre : (z * (x : ℂ)).re = z.re * x := by simp
  have h1 : ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ = |x| ^ k * Real.exp (z.re * x) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
  have h2 : (|x| ^ k) ^ 2 = x ^ (2 * k) := by
    rw [← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]
  have h3 : Real.exp (z.re * x) ^ 2 = Real.exp (2 * z.re * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, mul_pow, h2, h3]

/-- For an abscissa in the base interval, the squared moment kernel divided by the
compact-interval density is at most a quotient of powers. -/
private theorem sq_moment_kernel_div_density_le {a b s : ℝ} (k : ℕ) (z : ℂ)
    (hz : z.re ∈ Icc a b) (x : ℝ) :
    ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 * (intervalSobolevDensity a b s x)⁻¹ ≤
      x ^ (2 * k) * ((1 + x ^ 2) ^ (s / 2))⁻¹ := by
  have hy : 0 < (1 + x ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hmpos : 0 < max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) :=
    lt_max_of_lt_left (Real.exp_pos _)
  have hm : Real.exp (2 * z.re * x) ≤ max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
    rcases le_total 0 x with hx | hx
    · exact le_max_of_le_right (Real.exp_le_exp.2
        (by nlinarith [mul_nonneg (sub_nonneg.2 hz.2) hx]))
    · exact le_max_of_le_left (Real.exp_le_exp.2
        (by nlinarith [mul_nonneg (sub_nonneg.2 hz.1) (neg_nonneg.2 hx)]))
  rw [norm_sq_moment_kernel]
  unfold intervalSobolevDensity
  rw [mul_inv, mul_assoc, ← mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Even.pow_nonneg (even_two_mul k) x)
  refine mul_le_of_le_one_left (inv_nonneg.2 hy.le) ?_
  rw [← div_eq_mul_inv]
  exact (div_le_one hmpos).2 hm

/-- On the half-line where the exponential of an endpoint abscissa is the larger endpoint
weight, the squared moment kernel divided by the density is a quotient of powers. -/
private theorem sq_moment_kernel_div_density_eq {a b s : ℝ} (hab : a ≤ b) (k : ℕ) (z : ℂ)
    {x : ℝ} (hx : (z.re = b ∧ 0 ≤ x) ∨ (z.re = a ∧ x ≤ 0)) :
    ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 * (intervalSobolevDensity a b s x)⁻¹ =
      x ^ (2 * k) * ((1 + x ^ 2) ^ (s / 2))⁻¹ := by
  have hmax : max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) = Real.exp (2 * z.re * x) := by
    rcases hx with ⟨h, hx⟩ | ⟨h, hx⟩
    · rw [h]
      exact max_eq_right (Real.exp_le_exp.2
        (by nlinarith [mul_nonneg (sub_nonneg.2 hab) hx]))
    · rw [h]
      exact max_eq_left (Real.exp_le_exp.2
        (by nlinarith [mul_nonneg (sub_nonneg.2 hab) (neg_nonneg.2 hx)]))
  rw [norm_sq_moment_kernel]
  unfold intervalSobolevDensity
  rw [hmax, mul_inv, mul_assoc, ← mul_assoc (Real.exp _),
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- The quotient of powers is integrable exactly above the critical degree: sufficiency. -/
private theorem integrable_pow_mul_rpow_inv {k : ℕ} {s : ℝ} (h : 2 * (k : ℝ) + 1 < s) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k) * ((1 + x ^ 2) ^ (s / 2))⁻¹) volume := by
  have hr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < s - 2 * k := by
    rw [Module.finrank_self]
    push_cast
    linarith
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr).mono'
    ((measurable_id.pow_const (2 * k)).mul
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const
        (s / 2)).inv).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hy : 0 < 1 + x ^ 2 := by positivity
  have h1 : x ^ (2 * k) ≤ (1 + x ^ 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg x) (by linarith) k
  have h2 : (1 + x ^ 2) ^ (-(s - 2 * k) / 2) = (1 + x ^ 2) ^ k * ((1 + x ^ 2) ^ (s / 2))⁻¹ := by
    rw [← Real.rpow_natCast (1 + x ^ 2) k, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
    congr 1
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul k) x)
    (inv_nonneg.2 (Real.rpow_nonneg hy.le _))), Real.norm_eq_abs, sq_abs, h2]
  exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (Real.rpow_nonneg hy.le _))

/-- The quotient of powers is integrable exactly above the critical degree: necessity. -/
private theorem lt_of_integrableOn_pow_mul_rpow_inv {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * ((1 + x ^ 2) ^ (s / 2))⁻¹) (Ioi 1)) :
    2 * (k : ℝ) + 1 < s := by
  have key : IntegrableOn (fun x : ℝ ↦ x ^ (2 * (k : ℝ) - s)) (Ioi 1) := by
    refine Integrable.mono' (Integrable.const_mul h ((2 : ℝ) ^ (s / 2)))
      (measurable_id.pow_const _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_))
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    have hpos : 0 < (1 + x ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hcast : ((2 : ℕ) : ℝ) * (s / 2) = s := by
      push_cast
      ring
    have h1 : (1 + x ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * x ^ s :=
      calc (1 + x ^ 2) ^ (s / 2) ≤ (2 * x ^ 2) ^ (s / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        _ = 2 ^ (s / 2) * x ^ s := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x 2,
              ← Real.rpow_mul hx0.le, hcast]
    have e : x ^ (2 * (k : ℝ) - s) = x ^ (2 * k) / x ^ s := by
      rw [Real.rpow_sub hx0, ← Real.rpow_natCast x (2 * k)]
      push_cast
      rfl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), e, div_eq_mul_inv, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Even.pow_nonneg (even_two_mul k) x)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, ← div_eq_inv_mul,
      div_le_iff₀ (Real.rpow_pos_of_pos hx0 s)]
    exact h1
  have hlt := (integrableOn_Ioi_rpow_iff zero_lt_one).1 key
  linarith

/-- At an abscissa of the base interval and above the critical degree, the moment kernel cut
off to a measurable set gives a continuous functional on the compact-interval space. -/
private theorem intervalSobolev_boundary_moment_functional (a b s : ℝ) (k : ℕ) (z : ℂ)
    (hz : z.re ∈ Icc a b) (hk : 2 * (k : ℝ) + 1 < s) {U : Set ℝ} (hU : MeasurableSet U) :
    ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) →L[ℂ] ℂ,
      ∀ f, Integrable (fun x : ℝ ↦ f x *
          U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x) volume ∧
        Λ f = ∫ x : ℝ, f x *
          U.indicator (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := by
  have hker : Continuous fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) :=
    (Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hρm := (continuous_intervalSobolevDensity' a b s).measurable
  refine weightedL2_pairing volume hρm (intervalSobolevDensity_pos a b s)
    (hker.measurable.indicator hU).aestronglyMeasurable ?_
  refine (integrable_pow_mul_rpow_inv hk).mono'
    (((hker.measurable.indicator hU).norm.pow_const 2).mul hρm.inv).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hpos := intervalSobolevDensity_pos a b s x
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hpos.le))]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (norm_indicator_le_norm_self _ _) 2) (inv_nonneg.2 hpos.le)).trans
    (sq_moment_kernel_div_density_le k z hz x)

/-- Below the upper endpoint, the moment kernel cut off above a point gives a continuous
functional on the compact-interval space. -/
private theorem intervalSobolev_cutoff_moment_functional (a b s : ℝ) (hs : 0 ≤ s) {A : ℝ}
    (hA : 1 < A) (z : ℂ) (hz : z.re < b) (k : ℕ) :
    ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) →L[ℂ] ℂ,
      ∀ f, Integrable (fun x : ℝ ↦ f x * (Ici (-Real.log A)).indicator
          (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x) volume ∧
        Λ f = ∫ x : ℝ, f x * (Ici (-Real.log A)).indicator
          (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hbz : 0 < b - z.re := sub_pos.2 hz
  exact intervalSobolev_moment_functional a b s hs z k
    (measurableSet_Ici (a := -Real.log A)) (δ := 2 * (b - z.re))
    (K := Real.exp (4 * (b - z.re) * Real.log A)) (mul_pos two_pos hbz) (Real.exp_pos _).le
    fun x hx ↦ by
      have hx' : -Real.log A ≤ x := hx
      have hle : 2 * z.re * x + 2 * (b - z.re) * |x| ≤
          4 * (b - z.re) * Real.log A + 2 * b * x := by
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0]
          nlinarith [mul_pos hbz hlogA]
        · rw [abs_of_nonpos h0]
          nlinarith [mul_nonneg hbz.le (by linarith : 0 ≤ Real.log A + x)]
      calc Real.exp (2 * z.re * x + 2 * (b - z.re) * |x|)
          ≤ Real.exp (4 * (b - z.re) * Real.log A + 2 * b * x) := Real.exp_le_exp.2 hle
        _ = Real.exp (4 * (b - z.re) * Real.log A) * Real.exp (2 * b * x) := Real.exp_add _ _
        _ ≤ Real.exp (4 * (b - z.re) * Real.log A) *
            max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

/-- If a continuous functional on the compact-interval space evaluates the Mellin derivative
of each test supported in an open set, then the squared moment kernel is integrable on that
set against the reciprocal density: the functional is integration against a class of the dual
space, and this class agrees with the kernel almost everywhere on the set. -/
private theorem integrableOn_sq_moment_kernel_of_eval (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (k : ℕ) (z : ℂ) {V : Set ℝ} (hV : IsOpen V)
    (Λ : CompactIntervalSobolev volume id a b s →L[ℂ] ℂ)
    (hΛ : ∀ (f : PositiveRealExponentialDecay univ)
      (u : CompactIntervalSobolev volume id a b s),
      tsupport f.val ⊆ V → (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z) :
    IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 *
      (intervalSobolevDensity a b s x)⁻¹) V := by
  have hρc := continuous_intervalSobolevDensity' a b s
  have hρpos := intervalSobolevDensity_pos a b s
  have hρi : Measurable fun x ↦ (intervalSobolevDensity a b s x)⁻¹ := hρc.measurable.inv
  have hρipos : ∀ x, 0 < (intervalSobolevDensity a b s x)⁻¹ := fun x ↦ inv_pos.2 (hρpos x)
  have hker : Continuous fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) :=
    (Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  obtain ⟨T, hT, -⟩ := scalarIntervalSobolev_dual a b s hab hs
  have hv2 := (weightedL2_norm_eq volume hρi hρipos (T Λ)).1
  have hvloc : LocallyIntegrable (T Λ : ℝ → ℂ) volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    obtain ⟨_, hpair⟩ := weightedL2_pairing volume hρi hρipos
      (w := K.indicator fun _ ↦ (1 : ℂ))
      (measurable_const.indicator hK.measurableSet).aestronglyMeasurable
      (((integrable_indicator_iff hK.measurableSet).2
        (hρc.continuousOn.integrableOn_compact hK (μ := volume))).congr
        (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ K
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]))
    refine (integrable_indicator_iff hK.measurableSet).1
      ((hpair (T Λ)).1.congr (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ K
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hloc : LocallyIntegrableOn
      (fun x : ℝ ↦ T Λ x - (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) V volume :=
    (hvloc.sub hker.locallyIntegrable).locallyIntegrableOn V
  have hae := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgV ↦ by
    have hg₁ : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
    have hcont : Continuous fun x ↦ (g x : ℂ) := Complex.continuous_ofReal.comp hg.continuous
    let fT : PositiveRealExponentialDecay univ := ⟨fun x ↦ (g x : ℂ),
      mem_logExponentialDecaySubmodule_of_hasCompactSupport univ hg₁
        (Complex.ofRealCLM.contDiff.comp hg)⟩
    have : IsLocallyFiniteMeasure (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) :=
      IsLocallyFiniteMeasure.withDensity_ofReal hρc
    have hmem : MemLp (fun x ↦ (g x : ℂ)) 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) :=
      hcont.memLp_of_hasCompactSupport hg₁
    have hbase : (volume : Measure ℝ) ≪ volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x) :=
      withDensity_absolutelyContinuous' hρc.measurable.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hρpos x)).ne')
    let u : CompactIntervalSobolev volume id a b s := hmem.toLp _
    have hu : (u : ℝ → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) := hbase.ae_le hmem.coeFn_toLp
    have h1 := hΛ fT u ((tsupport_comp_subset Complex.ofReal_zero g).trans hgV) hu
    have h3 := integral_cutoff_moment_eq_iteratedDeriv_mellin fT
      (u := fun x ↦ (g x : ℂ)) (ae_eq_refl _) (U := univ)
      (fun x hx ↦ absurd (mem_univ x) hx) k z
    have hint1 : Integrable (fun x ↦ (g x : ℂ) * T Λ x) volume :=
      (hT Λ u).1.congr (hu.mono fun x hx ↦ congrArg (· * T Λ x) hx)
    have hint2 : Integrable (fun x : ℝ ↦ (g x : ℂ) *
        ((x : ℂ) ^ k * Complex.exp (z * (x : ℂ)))) volume :=
      (hcont.mul hker).integrable_of_hasCompactSupport hg₁.mul_right
    have heq : ∫ x, (g x : ℂ) * T Λ x =
        ∫ x : ℝ, (g x : ℂ) * ((x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) :=
      calc ∫ x, (g x : ℂ) * T Λ x = ∫ x, u x * T Λ x :=
            (integral_congr_ae (hu.mono fun x hx ↦ congrArg (· * T Λ x) hx)).symm
        _ = Λ u := (hT Λ u).2.symm
        _ = iteratedDeriv k (mellin (fun t ↦ fT.val (Real.log t))) z := h1
        _ = ∫ x : ℝ, (g x : ℂ) * (univ : Set ℝ).indicator
              (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := h3.symm
        _ = _ := by simp only [Set.indicator_univ]
    calc ∫ x, g x • (T Λ x - (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)))
        = ∫ x, ((g x : ℂ) * T Λ x -
            (g x : ℂ) * ((x : ℂ) ^ k * Complex.exp (z * (x : ℂ)))) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            simp only [Complex.real_smul, mul_sub])
      _ = 0 := by rw [integral_sub hint1 hint2, heq, sub_self]
  refine hv2.integrableOn.congr
    ((ae_restrict_iff' hV.measurableSet).2 (hae.mono fun x hx hxV ↦ ?_))
  beta_reduce
  rw [sub_eq_zero.1 (hx hxV)]

/-- On supported tests the Mellin derivative evaluation at an endpoint abscissa extends
continuously exactly below the upper endpoint or above the critical degree. -/
private theorem intervalSobolev_cutoff_eval_endpoints_iff (a b A s : ℝ)
    (hab : a ≤ b) (hA : 1 < A) (hs : 0 ≤ s) (k : ℕ) (z : ℂ)
    (hz : z.re ∈ ({a, b} : Set ℝ)) :
    (∃ Λ : CompactIntervalSobolev volume id a b s →L[ℂ] ℂ,
      ∀ (f : PositiveRealExponentialDecay univ) (u : CompactIntervalSobolev volume id a b s),
      tsupport f.val ⊆ Ioi (-Real.log A) → (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z) ↔
      z.re < b ∨ 2 * (k : ℝ) + 1 < s := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hzI : z.re ∈ Icc a b := by
    rcases hz with h | h
    · rw [h]
      exact ⟨le_rfl, hab⟩
    · rw [show z.re = b from h]
      exact ⟨hab, le_rfl⟩
  constructor
  · rintro ⟨Λ, hΛ⟩
    by_cases hzb : z.re < b
    · exact Or.inl hzb
    · have h : z.re = b := le_antisymm hzI.2 (not_lt.1 hzb)
      have hint := integrableOn_sq_moment_kernel_of_eval a b s hab hs k z (V := Ioi 1)
        isOpen_Ioi Λ fun f u hsupp hu ↦
          hΛ f u (hsupp.trans (Ioi_subset_Ioi (by linarith))) hu
      exact Or.inr (lt_of_integrableOn_pow_mul_rpow_inv hs (hint.congr_fun (fun x hx ↦
        sq_moment_kernel_div_density_eq hab k z
          (Or.inl ⟨h, by linarith [show (1 : ℝ) < x from hx]⟩)) measurableSet_Ioi))
  · intro h
    have hfun : ∃ Λ : Lp ℂ 2 (volume.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s x)) →L[ℂ] ℂ,
        ∀ f, Integrable (fun x : ℝ ↦ f x * (Ici (-Real.log A)).indicator
            (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x) volume ∧
          Λ f = ∫ x : ℝ, f x * (Ici (-Real.log A)).indicator
            (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (z * (x : ℂ))) x := by
      rcases h with h | h
      · exact intervalSobolev_cutoff_moment_functional a b s hs hA z h k
      · exact intervalSobolev_boundary_moment_functional a b s k z hzI h measurableSet_Ici
    obtain ⟨Λ, hΛ⟩ := hfun
    refine ⟨Λ, fun f u hsupp hu ↦ ?_⟩
    exact (hΛ u).2.trans (integral_cutoff_moment_eq_iteratedDeriv_mellin f hu (fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h' ↦ hx (Ioi_subset_Ici_self (hsupp h'))) k z)

private theorem intervalSobolev_density_mono {a b c d s : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (x : ℝ) :
    intervalSobolevDensity c d s x ≤ intervalSobolevDensity a b s x :=
  mul_le_mul_of_nonneg_right (max_le (intervalSobolev_exp_le hc x) (intervalSobolev_exp_le hd x))
    (Real.rpow_nonneg (by positivity) _)

private theorem weightedL2_inclusion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ρ θ : X → ℝ} (hρ : Measurable ρ) (hθ : Measurable θ)
    (hρpos : ∀ x, 0 < ρ x) (hθpos : ∀ x, 0 < θ x) (hle : ∀ x, θ x ≤ ρ x) :
    ∃ L : Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) →L[ℂ]
        Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (θ x)),
      ∀ f, ‖L f‖ ≤ ‖f‖ ∧ (L f : X → ℂ) =ᵐ[μ] f := by
  simpa only [norm_one, one_pow, one_mul, mul_one] using
    weightedL2_multiply μ hρ hθ hρpos hθpos (fun _ ↦ (1 : ℂ)) measurable_const
      (by simpa only [norm_one, one_pow, one_mul] using hle)

private theorem intervalSobolev_restrict_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (hr : Measurable r) {I : Set ℝ} (s : ℝ)
    {D L : SobolevSubinterval I} (hDL : Icc L.left L.right ⊆ Icc D.left D.right) :
    ∃ R : CompactIntervalSobolev μ r D.left D.right s →L[ℂ] CompactIntervalSobolev μ r L.left L.right s,
      ∀ f, ‖R f‖ ≤ ‖f‖ ∧ (R f : X → ℂ) =ᵐ[μ] f :=
  weightedL2_inclusion μ ((continuous_intervalSobolevDensity' _ _ _).measurable.comp hr)
    ((continuous_intervalSobolevDensity' _ _ _).measurable.comp hr)
    (fun x ↦ intervalSobolevDensity_pos _ _ _ (r x)) (fun x ↦ intervalSobolevDensity_pos _ _ _ (r x))
    fun x ↦ intervalSobolev_density_mono
      (hDL (left_mem_Icc.mpr L.ordered)) (hDL (right_mem_Icc.mpr L.ordered)) (r x)

private theorem intervalSobolev_family_hull {I : Set ℝ} (hconn : OrdConnected I)
    (D₀ : SobolevSubinterval I) (S : Set (SobolevSubinterval I)) (hS : S.Finite) :
    ∃ D : SobolevSubinterval I,
      Icc D₀.left D₀.right ⊆ Icc D.left D.right ∧
      ∀ L ∈ S, Icc L.left L.right ⊆ Icc D.left D.right := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨D₀, Subset.rfl, by simp⟩
  | @insert L S hL hS ih =>
    obtain ⟨D, hD₀, hD⟩ := ih
    let a := min L.left D.left
    let b := max L.right D.right
    have ha : a ∈ I := by
      rcases min_choice L.left D.left with h | h <;> rw [show a = _ from h]
      · exact L.subset (left_mem_Icc.mpr L.ordered)
      · exact D.subset (left_mem_Icc.mpr D.ordered)
    have hb : b ∈ I := by
      rcases max_choice L.right D.right with h | h <;> rw [show b = _ from h]
      · exact L.subset (right_mem_Icc.mpr L.ordered)
      · exact D.subset (right_mem_Icc.mpr D.ordered)
    have hLD : Icc L.left L.right ⊆ Icc a b :=
      Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    have hDD : Icc D.left D.right ⊆ Icc a b :=
      Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
    exact ⟨⟨a, b, (min_le_left _ _).trans (L.ordered.trans (le_max_left _ _)), hconn.out ha hb⟩,
      hD₀.trans hDD, fun M hM ↦ (mem_insert_iff.mp hM).elim (fun h ↦ h ▸ hLD)
        (fun h ↦ (hD M h).trans hDD)⟩

/-- Two coordinates of any family element represent the same Haar class. -/
private theorem intervalSobolev_family_ae_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (hr : Measurable r) {I : Set ℝ} (s : ℝ) (tests : Set (X → ℂ))
    (u : intervalSobolevFamily μ r I s tests) (D L : SobolevSubinterval I) :
    (u.val D : X → ℂ) =ᵐ[μ] u.val L := by
  let ρ (x : X) := intervalSobolevDensity D.left D.right s (r x)
  let θ (x : X) := intervalSobolevDensity L.left L.right s (r x)
  have hρ : Measurable ρ := (continuous_intervalSobolevDensity' _ _ _).measurable.comp hr
  have hθ : Measurable θ := (continuous_intervalSobolevDensity' _ _ _).measurable.comp hr
  have hρp (x : X) : 0 < ρ x := intervalSobolevDensity_pos _ _ _ _
  have hθp (x : X) : 0 < θ x := intervalSobolevDensity_pos _ _ _ _
  let η := μ.withDensity fun x ↦ ENNReal.ofReal (min (ρ x) (θ x))
  have hη : μ ≪ η := withDensity_absolutelyContinuous' (hρ.min hθ).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lt_min (hρp x) (hθp x))).ne')
  obtain ⟨A, hA⟩ := weightedL2_inclusion μ hρ (hρ.min hθ) hρp
    (fun x ↦ lt_min (hρp x) (hθp x)) (fun _ ↦ min_le_left _ _)
  obtain ⟨B, hB⟩ := weightedL2_inclusion μ hθ (hρ.min hθ) hθp
    (fun x ↦ lt_min (hρp x) (hθp x)) (fun _ ↦ min_le_right _ _)
  let E := ∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s
  let T : E →L[ℂ] Lp ℂ 2 η := A.comp (ContinuousLinearMap.proj D) - B.comp (ContinuousLinearMap.proj L)
  have hT (v : E) : v ∈ T.ker ↔ (v D : X → ℂ) =ᵐ[μ] v L := by
    change A (v D) - B (v L) = 0 ↔ _
    rw [sub_eq_zero]
    refine ⟨fun h ↦ (hA _).2.symm.trans (h ▸ (hB (v L)).2), fun h ↦ Lp.ext ?_⟩
    exact (withDensity_absolutelyContinuous _ _).ae_eq ((hA _).2.trans (h.trans (hB _).2.symm))
  have hsub : intervalSobolevFamily μ r I s tests ≤ T.ker := by
    unfold intervalSobolevFamily
    refine Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker
    apply Submodule.span_le.mpr
    rintro v ⟨f, -, hf⟩
    exact (hT v).2 ((hf D).trans (hf L).symm)
  exact (hT _).1 (hsub u.property)

/-- A continuous scalar functional on the simultaneous completion factors through any
sufficiently large compact coordinate. -/
private theorem scalarIntervalSobolev_factor (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (D₀ : SobolevSubinterval I) (Λ : scalarIntervalSobolevFamily I s →L[ℂ] ℂ) :
    ∃ (D : SobolevSubinterval I) (L : CompactIntervalSobolev volume id D.left D.right s →L[ℂ] ℂ),
      Icc D₀.left D₀.right ⊆ Icc D.left D.right ∧ ∀ u, Λ u = L (u.val D) := by
  let W := scalarIntervalSobolevFamily I s
  have h₀ : {u : W | ‖Λ u‖ < 1} ∈ 𝓝 (0 : W) :=
    Λ.continuous.norm.tendsto 0 (show Iio (1 : ℝ) ∈ 𝓝 ‖Λ 0‖ by simp [Iio_mem_nhds])
  rw [nhds_subtype] at h₀
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp h₀
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨F, hF, U, hU, hUV⟩ := hV
  obtain ⟨D, hD₀, hD⟩ := intervalSobolev_family_hull hconn D₀ F hF
  choose R hR using (fun (K : F) ↦ intervalSobolev_restrict_of_subset volume id measurable_id s (hD K K.property))
  have hcoord (u : W) (K : F) : R K (u.val D) = u.val K := by
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq _)
    exact (hR K _).2.trans (intervalSobolev_family_ae_eq volume id measurable_id _ _ u D K)
  let V₀ := ⋂ K : F, R K ⁻¹' U K
  have hV₀ : V₀ ∈ 𝓝 (0 : CompactIntervalSobolev volume id D.left D.right s) := by
    let := hF.fintype
    apply Filter.iInter_mem.mpr
    intro K
    exact (R K).continuous.tendsto 0 (by simpa only [map_zero, Submodule.coe_zero, Pi.zero_apply] using hU K)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV₀
  let P : W →L[ℂ] CompactIntervalSobolev volume id D.left D.right s :=
    (ContinuousLinearMap.proj D).comp W.subtypeL
  have hsmall (u : W) (hu : ‖P u‖ < ε) : ‖Λ u‖ < 1 := by
    apply hsub (hUV fun K hK ↦ ?_)
    have huV : P u ∈ V₀ := hεV (by simpa only [Metric.mem_ball, dist_zero_right] using hu)
    have h := mem_iInter.mp huV ⟨K, hK⟩
    change R ⟨K,hK⟩ (u.val D) ∈ U K at h
    rwa [hcoord u ⟨K,hK⟩] at h
  have hnorm (u : W) : ‖Λ u‖ ≤ (2 / ε) * ‖P u‖ := by
    by_cases hu : ‖P u‖ = 0
    · have hu' : u = 0 := by
        apply Subtype.ext
        funext K
        apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq _)
        have he := intervalSobolev_family_ae_eq volume id measurable_id _ _ u K D
        rw [show u.val D = 0 from norm_eq_zero.mp hu] at he
        rw [Submodule.coe_zero, Pi.zero_apply]
        exact he.trans (((intervalSobolev_base_ac volume id measurable_id D.left D.right s).ae_eq
          (Lp.coeFn_zero ℂ 2 _)).trans ((intervalSobolev_base_ac volume id measurable_id K.left K.right s).ae_eq
          (Lp.coeFn_zero ℂ 2 _)).symm)
      simp [hu']
    · let p := (normSeminorm ℂ _).comp P.toLinearMap
      let q := (normSeminorm ℂ ℂ).comp Λ.toLinearMap
      have hp : p u ≠ 0 := hu
      refine p.bound_of_shell q hε (c := (2 : ℂ)) (by norm_num) (fun w hlo hhi ↦ ?_) hp
      have hlo' : ε / 2 ≤ ‖P w‖ := by
        change ε / ‖(2 : ℂ)‖ ≤ ‖P w‖ at hlo
        simpa using hlo
      exact (hsmall w hhi).le.trans (by
        change 1 ≤ (2 / ε) * ‖P w‖
        calc
          1 = (2 / ε) * (ε / 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo' (by positivity))
  obtain ⟨j, -, hj, hjrep⟩ := scalarIntervalSobolev_dense I univ hI hconn hne s hs
    isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨jD, -, hjD, hjDrep⟩ := scalarIntervalSobolev_dense_prev D.left D.right s D.ordered hs
    univ isOpen_univ ordConnected_univ (subset_univ _)
  have hproj (f : PositiveRealExponentialDecay univ) : P (j f) = jD f :=
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hjrep f D).trans (hjDrep f).symm))
  let T := (Λ.comp j).toLinearMap
  let L := T.extendOfNorm jD.toLinearMap
  have hL (f : PositiveRealExponentialDecay univ) : L (jD f) = Λ (j f) :=
    LinearMap.extendOfNorm_eq hjD ⟨2 / ε, fun f ↦ hproj f ▸ hnorm (j f)⟩ f
  refine ⟨D, L, hD₀, fun u ↦ ?_⟩
  refine hj.induction_on u (isClosed_eq Λ.continuous (L.continuous.comp P.continuous)) fun f ↦ ?_
  change Λ (j f) = L (P (j f))
  rw [hproj, hL]

/-- Paper: Corollary 10.2.2.5, p. 568. On the absolute completion of an arbitrary
closed interval every interior jet extends. At a finite endpoint the strict degree
condition characterizes extendibility from the entire test space. -/
theorem hardySobolevIntervalTraces_eval_iff (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : z.re ∈ I) (k : ℕ) :
    (∃ Λ : hardySobolevIntervalTraces I s →L[ℂ] ℂ, ∀ (F : SchwartzBergman (univ : Set ℝ))
        (v : hardySobolevIntervalTraces I s),
        (∀ σ : I, (v.val σ : ℝ → ℂ) =ᵐ[volume] hardySobolevInverseTrace ⟨σ.val, mem_univ _⟩ F) →
        Λ v = iteratedDeriv k F.val z) ↔ z.re ∈ interior I ∨ 2 * (k : ℝ) + 1 < s := by
  have hne : I.Nonempty := ⟨z.re, hz⟩
  let D₀ : SobolevSubinterval I := ⟨z.re, z.re, le_rfl,
    fun x hx ↦ (le_antisymm hx.2 hx.1 : x = z.re).symm ▸ hz⟩
  let E := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty
  have hE (f : PositiveRealExponentialDecay univ) :
      (E f).val = mellin (fun t ↦ f.val (Real.log t)) :=
    funext fun w ↦ positiveRealFourierMellin_apply univ isOpen_univ ordConnected_univ univ_nonempty f w (mem_univ _)
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_endpoints I univ hI hconn hne s hs
    isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨j, -, -, hj⟩ := scalarIntervalSobolev_dense I univ hI hconn hne s hs
    isOpen_univ ordConnected_univ (subset_univ _)
  constructor
  · rintro ⟨Λ, hΛ⟩
    by_cases hin : z.re ∈ interior I
    · exact Or.inl hin
    · right
      obtain ⟨D, L, hDD, hL⟩ := scalarIntervalSobolev_factor I hI hconn hne s hs D₀ (Λ.comp M.toContinuousLinearMap)
      have hzD : z.re ∈ Icc D.left D.right := hDD ⟨le_rfl, le_rfl⟩
      have hpair (f : PositiveRealExponentialDecay univ)
          (u : CompactIntervalSobolev volume id D.left D.right s) (hu : (u : ℝ → ℂ) =ᵐ[volume] f.val) :
          L u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z := by
        have he : u = (j f).val D := Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq
          (hu.trans (hj f D).symm))
        rw [he, ← hL]
        change Λ (M (j f)) = _
        rw [← hE]
        exact hΛ (E f) (M (j f)) (fun σ ↦ (hM f (j f) (hj f) σ).1)
      by_cases ha : z.re = D.left
      · have hL' := integrableOn_sq_moment_kernel_of_eval D.left D.right s D.ordered hs k z
          isOpen_Iio L (fun f u _ hu ↦ hpair f u hu) (V := Iio (-1))
        have htail := hL'.congr_fun (fun x hx ↦ sq_moment_kernel_div_density_eq D.ordered k z
          (Or.inr ⟨ha, by linarith [show x < -1 from hx]⟩)) measurableSet_Iio
        exact lt_of_integrableOn_pow_mul_rpow_inv hs
          (htail.comp_neg_Ioi.congr_fun (fun x _ ↦ by simp only [Even.neg_pow (even_two_mul k), neg_sq])
            measurableSet_Ioi)
      · have hb : z.re = D.right := by
          by_contra hb
          exact hin (interior_maximal (Ioo_subset_Icc_self.trans D.subset) isOpen_Ioo
            ⟨lt_of_le_of_ne hzD.1 (Ne.symm ha), lt_of_le_of_ne hzD.2 hb⟩)
        have hL' := integrableOn_sq_moment_kernel_of_eval D.left D.right s D.ordered hs k z
          isOpen_Ioi L (fun f u _ hu ↦ hpair f u hu) (V := Ioi 1)
        exact lt_of_integrableOn_pow_mul_rpow_inv hs (hL'.congr_fun (fun x hx ↦
          sq_moment_kernel_div_density_eq D.ordered k z
            (Or.inl ⟨hb, by linarith [show (1 : ℝ) < x from hx]⟩)) measurableSet_Ioi)
  · intro h
    have hfun : ∃ (D : SobolevSubinterval I)
        (L : CompactIntervalSobolev volume id D.left D.right s →L[ℂ] ℂ),
        ∀ u, L u = ∫ x : ℝ, u x * ((univ : Set ℝ).indicator
          (fun x : ℝ ↦ (x : ℂ)^k * Complex.exp (z * (x : ℂ)))) x := by
      rcases h with h | h
      · obtain ⟨D, hD⟩ := intervalSobolev_interior_bracket hconn h
        obtain ⟨L, hL⟩ := scalarIntervalSobolev_eval_interior D.left D.right s hs z hD k
        exact ⟨D, L, fun u ↦ by simpa only [indicator_univ, mul_assoc] using (hL u).2⟩
      · obtain ⟨L, hL⟩ := intervalSobolev_boundary_moment_functional z.re z.re s k z
          ⟨le_rfl, le_rfl⟩ h MeasurableSet.univ
        exact ⟨D₀, L, fun u ↦ (hL u).2⟩
    obtain ⟨D, L, hL⟩ := hfun
    let P := (ContinuousLinearMap.proj D).comp (scalarIntervalSobolevFamily I s).subtypeL
    refine ⟨L.comp (P.comp M.symm.toContinuousLinearMap), fun F v hv ↦ ?_⟩
    let f := E.symm F
    have hf : E f = F := E.apply_symm_apply F
    have he : v = M (j f) := by
      apply Subtype.ext
      funext σ
      exact Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hv σ).trans
        (hf ▸ (hM f (j f) (hj f) σ).1).symm))
    rw [he]
    change L ((M.symm (M (j f))).val D) = _
    rw [M.symm_apply_apply, hL, ← hf, hE]
    exact integral_cutoff_moment_eq_iteratedDeriv_mellin f (hj f D) (fun x hx ↦ absurd (mem_univ x) hx) k z

/-- Paper: Corollary 10.2.2.5(2), p. 568. At either endpoint, a Mellin derivative
evaluation on the unrestricted tests extends continuously exactly when the degree
exceeds twice the derivative order plus one. -/
theorem scalarIntervalSobolev_eval_boundary_iff (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s)
    (k : ℕ) (z : ℂ) (_hz : z.re ∈ ({a, b} : Set ℝ)) :
    let E := CompactIntervalSobolev volume id a b s
    (∃ Λ : E →L[ℂ] ℂ, ∀ (f : PositiveRealExponentialDecay univ) (u : E),
      (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z) ↔ 2 * (k : ℝ) + 1 < s :=
  by
  intro E
  have hzI : z.re ∈ Icc a b := by
    rcases _hz with h | h
    · rw [h]
      exact ⟨le_rfl, _hab⟩
    · rw [show z.re = b from h]
      exact ⟨_hab, le_rfl⟩
  constructor
  · rintro ⟨Λ, hΛ⟩
    rcases _hz with h | h
    · have hint := integrableOn_sq_moment_kernel_of_eval a b s _hab _hs k z (V := Iio (-1))
        isOpen_Iio Λ fun f u _ hu ↦ hΛ f u hu
      have hG : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * ((1 + x ^ 2) ^ (s / 2))⁻¹)
          (Iio (-1)) :=
        hint.congr_fun (fun x hx ↦ sq_moment_kernel_div_density_eq _hab k z
          (Or.inr ⟨h, by linarith [show x < -1 from hx]⟩)) measurableSet_Iio
      refine lt_of_integrableOn_pow_mul_rpow_inv _hs
        (hG.comp_neg_Ioi.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi)
      simp only [Even.neg_pow (even_two_mul k), neg_sq]
    · have hint := integrableOn_sq_moment_kernel_of_eval a b s _hab _hs k z (V := Ioi 1)
        isOpen_Ioi Λ fun f u _ hu ↦ hΛ f u hu
      exact lt_of_integrableOn_pow_mul_rpow_inv _hs (hint.congr_fun (fun x hx ↦
        sq_moment_kernel_div_density_eq _hab k z
          (Or.inl ⟨h, by linarith [show (1 : ℝ) < x from hx]⟩)) measurableSet_Ioi)
  · intro hk
    obtain ⟨Λ, hΛ⟩ := intervalSobolev_boundary_moment_functional a b s k z hzI hk
      MeasurableSet.univ
    refine ⟨Λ, fun f u hu ↦ ?_⟩
    exact (hΛ u).2.trans (integral_cutoff_moment_eq_iteratedDeriv_mellin f hu
      (fun x hx ↦ absurd (mem_univ x) hx) k z)

/-- Paper: Theorem 10.2.2.6, p. 568. The closed support summand of a product of
weighted L² spaces is generated by elements of the given space supported in U in every
coordinate. This also describes support in inverse Fourier coordinates. -/
def sobolevFamilySupport {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    {ν : ι → Measure X} (W : Submodule ℂ (∀ i, Lp ℂ 2 (ν i))) (U : Set X) :
    Submodule ℂ (∀ i, Lp ℂ 2 (ν i)) :=
  (Submodule.span ℂ {u | u ∈ W ∧ ∀ i, (u i : X → ℂ) =ᵐ[μ] U.indicator (u i : X → ℂ)}).topologicalClosure

instance instCompleteSpaceSobolevFamilySupport {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) {ν : ι → Measure X} (W : Submodule ℂ (∀ i, Lp ℂ 2 (ν i))) (U : Set X) :
    CompleteSpace (sobolevFamilySupport μ W U) := by
  unfold sobolevFamilySupport
  infer_instance

/-- Paper: Theorem 10.2.2.6, p. 568. A closed support summand consists exactly
of the elements of W fixed coordinatewise by the indicator. -/
theorem mem_sobolevFamilySupport_iff {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    {ν : ι → Measure X} (hν : ∀ i, μ ≪ ν i) (W : Submodule ℂ (∀ i, Lp ℂ 2 (ν i)))
    (hW : IsClosed (W : Set (∀ i, Lp ℂ 2 (ν i)))) (U : Set X) (hU : MeasurableSet U)
    (u : ∀ i, Lp ℂ 2 (ν i)) :
    u ∈ sobolevFamilySupport μ W U ↔ u ∈ W ∧ ∀ i,
      (u i : X → ℂ) =ᵐ[μ] U.indicator (u i : X → ℂ) := by
  let V (i : ι) : Submodule ℂ (Lp ℂ 2 (ν i)) :=
    { carrier := {f | (f : X → ℂ) =ᵐ[μ] U.indicator (f : X → ℂ)}
      zero_mem' := by
        change ((0 : Lp ℂ 2 (ν i)) : X → ℂ) =ᵐ[μ] _
        filter_upwards [(hν i).ae_eq (Lp.coeFn_zero ℂ 2 (ν i))] with x hx
        by_cases hm : x ∈ U
        · rw [indicator_of_mem hm]
        · simpa only [indicator_of_notMem hm, Pi.zero_apply] using hx
      add_mem' := by
        intro f g hf hg
        change (f : X → ℂ) =ᵐ[μ] U.indicator (f : X → ℂ) at hf
        change (g : X → ℂ) =ᵐ[μ] U.indicator (g : X → ℂ) at hg
        change ((f + g : Lp ℂ 2 (ν i)) : X → ℂ) =ᵐ[μ] _
        filter_upwards [hf, hg, (hν i).ae_eq (Lp.coeFn_add f g)] with x hfx hgx hx
        by_cases hm : x ∈ U
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm] at hfx hgx ⊢
          rw [hx, Pi.add_apply, hfx, hgx, add_zero]
      smul_mem' := by
        intro c f hf
        change (f : X → ℂ) =ᵐ[μ] U.indicator (f : X → ℂ) at hf
        change ((c • f : Lp ℂ 2 (ν i)) : X → ℂ) =ᵐ[μ] _
        filter_upwards [hf, (hν i).ae_eq (Lp.coeFn_smul c f)] with x hfx hx
        by_cases hm : x ∈ U
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm] at hfx ⊢
          rw [hx, Pi.smul_apply, hfx, smul_zero] }
  have hV (i : ι) : IsClosed (V i : Set (Lp ℂ 2 (ν i))) := by
    apply IsSeqClosed.isClosed
    intro f g hf hg
    obtain ⟨ψ, -, h⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    change ∀ n, (f n : X → ℂ) =ᵐ[μ] U.indicator (f n : X → ℂ) at hf
    change (g : X → ℂ) =ᵐ[μ] U.indicator (g : X → ℂ)
    filter_upwards [(hν i).ae_le h, ae_all_iff.mpr hf] with x hx hfx
    by_cases hm : x ∈ U
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n ↦ by
        simpa only [indicator_of_notMem hm] using (hfx (ψ n)).symm)
  let T := W ⊓ ⨅ i, (V i).comap (LinearMap.proj i)
  have hT (v : ∀ i, Lp ℂ 2 (ν i)) : v ∈ T ↔ v ∈ W ∧ ∀ i,
      (v i : X → ℂ) =ᵐ[μ] U.indicator (v i : X → ℂ) := by
    rw [Submodule.mem_inf, Submodule.mem_iInf]
    rfl
  have hTc : IsClosed (T : Set (∀ i, Lp ℂ 2 (ν i))) := by
    rw [show (T : Set (∀ i, Lp ℂ 2 (ν i))) =
      (W : Set _) ∩ ⋂ i, (fun v ↦ v i) ⁻¹' (V i : Set _) from Set.ext fun v ↦ by
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
        exact hT v]
    exact hW.inter (isClosed_iInter fun i ↦ (hV i).preimage (continuous_apply i))
  constructor
  · intro hu
    apply (hT u).mp
    have hle : sobolevFamilySupport μ W U ≤ T := by
      unfold sobolevFamilySupport
      exact Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun v hv ↦ (hT v).mpr hv) hTc
    exact hle hu
  · intro hu
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hu)

/-- Paper: Definition 10.2.2.7, p. 569. The Paley–Wiener subspace of weight a is
the finite-interval summand in inverse Fourier coordinates. -/
def hardySobolevPaleyWiener (I : Set ℝ) (s a : ℝ) :=
  sobolevFamilySupport volume (hardySobolevIntervalTraces I s) (Icc (-Real.log a) 0)

instance instCompleteSpaceHardySobolevPaleyWiener (I : Set ℝ) (s a : ℝ) :
    CompleteSpace (hardySobolevPaleyWiener I s a) := by
  unfold hardySobolevPaleyWiener
  infer_instance

/-- Paper: Theorem 10.2.2.6(2), p. 568. Membership in the finite-interval summand
is equivalent to the existence of an entire representative on the defining lines with
the whole-plane growth bound. This criterion also applies on a singleton base. -/
theorem mem_hardySobolevPaleyWiener_iff (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s a : ℝ) (hs : 0 ≤ s) (ha : 1 < a) (u : hardySobolevIntervalTraces I s) :
    u.val ∈ hardySobolevPaleyWiener I s a ↔ ∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧ HasSobolevPaleyWienerGrowth a F ∧ ∀ σ : I,
      ∃ v : Lp ℂ 2 (volume : Measure ℝ), (v : ℝ → ℂ) =ᵐ[volume] u.val σ ∧
        (angularFourier v : ℝ → ℂ) =ᵐ[volume] fun y ↦ F (verticalPoint σ y) := by
  let K := Icc (-Real.log a) 0
  have hν (_ : I) := intervalSobolev_base_ac volume id measurable_id 0 0 s
  change u.val ∈ sobolevFamilySupport volume (hardySobolevIntervalTraces I s) K ↔ _
  have hclosed : IsClosed ((hardySobolevIntervalTraces I s) : Set (I → CompactIntervalSobolev volume id 0 0 s)) :=
    Submodule.isClosed_topologicalClosure _
  rw [mem_sobolevFamilySupport_iff volume hν (hardySobolevIntervalTraces I s) hclosed K measurableSet_Icc u.val]
  obtain ⟨L, hL⟩ := intervalSobolev_line_unweighted s hs
  have hae : ae sobolevAngularHaar = ae (volume : Measure ℝ) :=
    Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * Real.pi))).ne' _
  constructor
  · rintro ⟨-, hu⟩
    obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_twist I hI hconn hne s hs
    let w := M.symm u
    obtain ⟨f, hf, hw⟩ := scalarIntervalSobolevFamily_representative I hI hconn hne s hs w
    obtain ⟨b, hb⟩ := hne
    let D : SobolevSubinterval I := ⟨b, b, le_rfl, fun x hx ↦
      (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
    have htrace (σ : I) : (u.val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * f x := by
      have h := hM w σ D
      rw [M.apply_symm_apply] at h
      exact h.trans ((hw D).mono fun x hx ↦ congrArg ((Real.exp (σ * x) : ℂ) * ·) hx)
    let b₀ : I := ⟨b, hb⟩
    let v₀ := L (u.val b₀)
    have hv₀ : (v₀ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (b * x) : ℂ) * f x :=
      (hL _).trans (htrace b₀)
    have hfU : f =ᵐ[volume] K.indicator f := by
      filter_upwards [htrace b₀, hu b₀] with x hx hux
      by_cases h : x ∈ K
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h] at hux ⊢
        exact (mul_eq_zero.mp (hx.symm.trans hux)).resolve_left
          (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have hC : Continuous (fun x : ℝ ↦ Real.exp (-(b * x))) := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Real.log a) (b := 0)).bddAbove_image hC.continuousOn
    have hf₂ : MemLp f 2 (volume.restrict K) := by
      apply (((Lp.memLp v₀).restrict K).norm.const_mul C).mono' hf.aestronglyMeasurable
      filter_upwards [(ae_restrict_mem (μ := volume) measurableSet_Icc),
        (Measure.restrict_le_self (s := K)).absolutelyContinuous.ae_eq hv₀] with x hx hvx
      have he : Real.exp (-(b * x)) * ‖v₀ x‖ = ‖f x‖ := by
        rw [hvx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      exact he ▸ mul_le_mul_of_nonneg_right (hC ⟨x, hx, rfl⟩) (norm_nonneg _)
    let F (z : ℂ) := ∫ x : ℝ, f x * Complex.exp (z * (x : ℂ))
    have hint (σ : ℝ) (k : ℕ) : Integrable (fun x ↦ f x * boundaryMoment σ k x) volume :=
      (cutoffLaplace_compact_integrable measurableSet_Icc isCompact_Icc Subset.rfl hf₂ σ k).congr
        (hfU.symm.mono fun x hx ↦ congrArg (· * boundaryMoment σ k x) hx)
    refine ⟨F, fun z ↦ (cutoffLaplace_analytic isOpen_univ (fun σ _ ↦ hint σ) 0 (mem_univ z.re)).1.differentiableAt,
      ?_, fun σ ↦ ⟨L (u.val σ), hL _, ?_⟩⟩
    · have hF : (fun z : ℂ ↦ ∫ x in K, f x * Complex.exp (z * (x : ℂ))) = F := by
        funext z
        rw [cutoffLaplace_integral_indicator measurableSet_Icc]
        exact integral_congr_ae (hfU.symm.mono fun x hx ↦ congrArg (· * Complex.exp (z * (x : ℂ))) hx)
      rw [← hF]
      exact cutoffLaplace_compact_growth a Subset.rfl hf₂
    · exact angularFourier_mellin_line σ _ ((hL _).trans (htrace σ))
        ((hint σ 0).congr (ae_of_all _ fun x ↦ by
          simp only [boundaryMoment, pow_zero, one_mul, Complex.ofReal_exp, Complex.ofReal_mul]))
  · rintro ⟨F, hF, hGrow, hline⟩
    refine ⟨u.property, fun σ ↦ ?_⟩
    obtain ⟨v, hv, hσ⟩ := hline σ
    let A := Real.log a / 2
    let G (z : ℂ) := Complex.exp ((A : ℂ) * (z * Complex.I)) * F ((σ.val : ℂ) + z * Complex.I)
    have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
    have hFb := (memLp_angularFourier_volume v).ae_eq hσ
    have hm : MemLp (fun x : ℝ ↦ G x) 2 volume := by
      refine hFb.mono (hG.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ le_of_eq ?_)
      change ‖Complex.exp ((A : ℂ) * ((x : ℂ) * Complex.I)) * F (verticalPoint σ x)‖ = _
      rw [norm_mul, Complex.norm_exp, show (((A : ℂ) * ((x : ℂ) * Complex.I))).re = 0 by simp,
        Real.exp_zero, one_mul]
    obtain ⟨g, hg, hgF⟩ := (paleyWiener_interval A (div_pos (Real.log_pos ha) two_pos) G hG).2
      ⟨paleyWiener_centered_growth a σ ha hGrow, hm⟩
    obtain ⟨f, hf, hEq⟩ := scalarLineSobolev_of_centered_interval a σ 0 F g hg hgF
    obtain ⟨Q, hQ⟩ := lineSobolev_boundaryMoment_operator σ 0 0
    have hQf : (Q f : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * f x := by
      simpa only [boundaryMoment, Fin.val_zero, pow_zero, one_mul, mul_comm] using (hQ f).2
    have hσf : Integrable (fun x ↦ f x * Complex.exp ((σ.val : ℂ) * (x : ℂ))) := by
      have hk := scalarLineSobolev_memLp_restrict_compact σ 0 f (isCompact_Icc (a := -Real.log a) (b := 0))
      exact (cutoffLaplace_compact_integrable measurableSet_Icc isCompact_Icc Subset.rfl hk σ 0).congr
        (hf.symm.mono fun x hx ↦ by
          simp only [boundaryMoment, pow_zero, one_mul, Complex.ofReal_exp, Complex.ofReal_mul]
          exact congrArg (· * Complex.exp ((σ.val : ℂ) * (x : ℂ))) hx)
    have hvQ : v = Q f := by
      obtain ⟨T, hT⟩ := angularFourier_equiv
      apply T.injective
      rw [hT, hT]
      apply Lp.ext
      rw [hae]
      exact hσ.trans ((angularFourier_mellin_line σ (Q f) hQf hσf).trans
        (ae_of_all _ fun y ↦ (hEq (verticalPoint σ y)).symm)).symm
    filter_upwards [hv, hQf, hf] with x hx hqx hfx
    rw [hvQ, hqx] at hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK] at hfx ⊢
      rw [← hx, hfx, mul_zero]

/-- Paper: Theorem 10.2.2.6(2), p. 568. The Mellin map between physical support
summands and analytic support summands multiplies by the line twist in inverse Fourier
coordinates, including on lines of an enlarged base. -/
def IsSobolevFamilyMellin {I J : Set ℝ} {s : ℝ}
    {W : Submodule ℂ (∀ D : SobolevSubinterval I,
      CompactIntervalSobolev volume id D.left D.right s)}
    {H : Submodule ℂ (J → CompactIntervalSobolev volume id 0 0 s)} (M : W ≃L[ℂ] H) : Prop :=
  ∀ (u : W) (σ : J) (D : SobolevSubinterval I),
    ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x

/-- Approximation in one compact hull suffices for every finite product neighborhood. -/
private theorem intervalSobolev_family_mem_closure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (hr : Measurable r) {I : Set ℝ} (hconn : OrdConnected I)
    (D₀ : SobolevSubinterval I) (s : ℝ)
    (S : Set (∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s))
    (v : ∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s)
    (hv : ∀ D L, (v D : X → ℂ) =ᵐ[μ] v L)
    (hS : ∀ u ∈ S, ∀ D L, (u D : X → ℂ) =ᵐ[μ] u L)
    (hcl : ∀ D, v D ∈ closure ((fun w ↦ w D) '' S)) :
    v ∈ closure S := by
  refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨F, hF, U, hU, hUV⟩ := hV
  obtain ⟨D, -, hD⟩ := intervalSobolev_family_hull hconn D₀ F hF
  choose R hR using (fun (K : F) ↦ intervalSobolev_restrict_of_subset μ r hr s (hD K K.property))
  have hcoord (w : ∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s)
      (hw : ∀ D L, (w D : X → ℂ) =ᵐ[μ] w L) (K : F) : R K (w D) = w K := by
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq _)
    exact (hR K (w D)).2.trans (hw D K)
  let B := ⋂ K : F, R K ⁻¹' U K
  have hB : B ∈ 𝓝 (v D) := by
    let := hF.fintype
    apply Filter.iInter_mem.mpr
    intro K
    exact (R K).continuous.tendsto (v D) (hcoord v hv K ▸ hU K)
  obtain ⟨_, hwB, w, hwS, rfl⟩ := mem_closure_iff_nhds.mp (hcl D) B hB
  refine ⟨w, hUV (fun K hK ↦ ?_), hwS⟩
  have h := (mem_iInter.mp hwB ⟨K,hK⟩)
  change R ⟨K,hK⟩ (w D) ∈ U K at h
  rwa [hcoord w (hS w hwS)] at h

private theorem intervalSobolev_family_of_compatible {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (hr : Measurable r) {I : Set ℝ} (hconn : OrdConnected I)
    (D₀ : SobolevSubinterval I) (s : ℝ) (tests : Set (X → ℂ))
    (hdense : ∀ D : SobolevSubinterval I, Dense {g : CompactIntervalSobolev μ r D.left D.right s |
      ∃ f ∈ tests, (g : X → ℂ) =ᵐ[μ] f})
    (hall : ∀ f ∈ tests, ∀ D : SobolevSubinterval I, MemLp f 2 (intervalSobolevMeasure μ r D.left D.right s))
    (v : ∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s)
    (hv : ∀ D L, (v D : X → ℂ) =ᵐ[μ] v L) :
    v ∈ intervalSobolevFamily μ r I s tests := by
  let S := {w : ∀ K : SobolevSubinterval I, CompactIntervalSobolev μ r K.left K.right s |
    ∃ f ∈ tests, ∀ K, (w K : X → ℂ) =ᵐ[μ] f}
  have hV : v ∈ closure S := by
    refine intervalSobolev_family_mem_closure μ r hr hconn D₀ s S v hv ?_ ?_
    · rintro u ⟨f, hf, hu⟩ D L
      exact (hu D).trans (hu L).symm
    · intro D
      refine closure_mono ?_ ((hdense D) (v D))
      rintro g ⟨f, hf, hg⟩
      let w (K : SobolevSubinterval I) := (hall f hf K).toLp f
      have hw (K : SobolevSubinterval I) : (w K : X → ℂ) =ᵐ[μ] f :=
        (intervalSobolev_base_ac μ r hr K.left K.right s).ae_eq (hall f hf K).coeFn_toLp
      exact ⟨w, ⟨f, hf, hw⟩,
        Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hw D).trans hg.symm))⟩
  change v ∈ closure (Submodule.span ℂ S : Set _)
  exact closure_mono Submodule.subset_span hV

private theorem scalarIntervalSobolev_mem_of_compatible (I : Set ℝ) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (v : ∀ D : SobolevSubinterval I, CompactIntervalSobolev volume id D.left D.right s)
    (hv : ∀ D L, (v D : ℝ → ℂ) =ᵐ[volume] v L) :
    v ∈ scalarIntervalSobolevFamily I s := by
  obtain ⟨b, hb⟩ := hne
  let D₀ : SobolevSubinterval I := ⟨b, b, le_rfl, fun x hx ↦
    (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
  choose j _ hd hj using (fun D : SobolevSubinterval I ↦ scalarIntervalSobolev_dense_prev
    D.left D.right s D.ordered hs univ isOpen_univ ordConnected_univ (subset_univ _))
  refine intervalSobolev_family_of_compatible volume id measurable_id hconn D₀ s _ ?_ ?_ v hv
  · intro D x
    exact closure_mono (by rintro _ ⟨f, rfl⟩; exact ⟨f.val, mem_range_self f, hj D f⟩) (hd D x)
  · rintro _ ⟨f, rfl⟩ D
    exact (Lp.memLp (j D f)).ae_eq ((withDensity_absolutelyContinuous _ _).ae_eq (hj D f))

private theorem scalarIntervalSobolev_cutoff_operator (I : Set ℝ) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) (U : Set ℝ) (hU : MeasurableSet U) :
    ∃ P : scalarIntervalSobolevFamily I s →L[ℂ] scalarIntervalSobolevFamily I s,
      ∀ u D, ((P u).val D : ℝ → ℂ) =ᵐ[volume] U.indicator (u.val D : ℝ → ℂ) := by
  let W := scalarIntervalSobolevFamily I s
  choose P _ hP using (fun D : SobolevSubinterval I ↦ hardySobolevCutoff_spec
    (μ := intervalSobolevMeasure volume id D.left D.right s) hU)
  let T := ContinuousLinearMap.pi fun D ↦ (P D).comp ((ContinuousLinearMap.proj D).comp W.subtypeL)
  have hT (u : W) (D : SobolevSubinterval I) :
      (T u D : ℝ → ℂ) =ᵐ[volume] U.indicator (u.val D : ℝ → ℂ) :=
    (intervalSobolev_base_ac volume id measurable_id D.left D.right s).ae_eq (hP D (u.val D)).2.2
  have hin (u : W) : T u ∈ W := by
    apply scalarIntervalSobolev_mem_of_compatible I hconn hne s hs
    intro D E
    refine (hT u D).trans ?_ |>.trans (hT u E).symm
    filter_upwards [intervalSobolev_family_ae_eq volume id measurable_id _ _ u D E] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h, hx]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  exact ⟨T.codRestrict W hin, hT⟩

private theorem scalarIntervalSobolev_support_iff (I : Set ℝ) (s : ℝ)
    {U : Set ℝ} (hU : MeasurableSet U)
    (u : ∀ D : SobolevSubinterval I, CompactIntervalSobolev volume id D.left D.right s) :
    u ∈ sobolevFamilySupport volume (scalarIntervalSobolevFamily I s) U ↔
      u ∈ scalarIntervalSobolevFamily I s ∧ ∀ D, (u D : ℝ → ℂ) =ᵐ[volume] U.indicator (u D : ℝ → ℂ) := by
  let E := ∀ D : SobolevSubinterval I, CompactIntervalSobolev volume id D.left D.right s
  let W := scalarIntervalSobolevFamily I s
  have hclosed : IsClosed (W : Set E) := Submodule.isClosed_topologicalClosure _
  exact mem_sobolevFamilySupport_iff volume (fun D : SobolevSubinterval I ↦
    intervalSobolev_base_ac volume id measurable_id D.left D.right s) W hclosed U hU u

private theorem scalarIntervalSobolev_mellin_support (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (U : Set ℝ) (hU : MeasurableSet U) :
    let W := sobolevFamilySupport volume (scalarIntervalSobolevFamily I s) U
    let H := sobolevFamilySupport volume (hardySobolevIntervalTraces I s) U
    ∃ M : W ≃L[ℂ] H, IsSobolevFamilyMellin M := by
  intro W H
  let E := scalarIntervalSobolevFamily I s
  let B := hardySobolevIntervalTraces I s
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_twist I hI hconn hne s hs
  have hW (u : W) := (scalarIntervalSobolev_support_iff I s hU u.val).mp u.property
  have hH (v : I → CompactIntervalSobolev volume id 0 0 s) :
      v ∈ H ↔ v ∈ B ∧ ∀ σ, (v σ : ℝ → ℂ) =ᵐ[volume] U.indicator (v σ : ℝ → ℂ) :=
    mem_sobolevFamilySupport_iff volume (fun _ ↦ intervalSobolev_base_ac volume id measurable_id 0 0 s)
      B (Submodule.isClosed_topologicalClosure _) U hU v
  let A : W →L[ℂ] E := W.subtypeL.codRestrict E (fun u ↦ (hW u).1)
  let C : H →L[ℂ] B := H.subtypeL.codRestrict B (fun u ↦ ((hH u.val).mp u.property).1)
  obtain ⟨r, hr⟩ := hne
  let D₀ : SobolevSubinterval I := ⟨r, r, le_rfl, fun x hx ↦
    (le_antisymm hx.2 hx.1 : x = r).symm ▸ hr⟩
  have hfor (u : W) : (M (A u)).val ∈ H := by
    refine (hH _).mpr ⟨(M (A u)).property, fun σ ↦ ?_⟩
    filter_upwards [hM (A u) σ D₀, (hW u).2 D₀] with x hx hux
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hux ⊢
      rw [hx]
      change (Real.exp (σ * x) : ℂ) * u.val D₀ x = 0
      rw [hux, mul_zero]
  have hback (v : H) : (M.symm (C v)).val ∈ W := by
    apply (scalarIntervalSobolev_support_iff I s hU _).mpr
    refine ⟨(M.symm (C v)).property, fun D ↦ ?_⟩
    have htwist := hM (M.symm (C v)) ⟨r, hr⟩ D
    rw [M.apply_symm_apply] at htwist
    filter_upwards [htwist, ((hH v.val).mp v.property).2 ⟨r, hr⟩] with x hx hvx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hvx ⊢
      change v.val ⟨r,hr⟩ x = _ at hx
      exact (mul_eq_zero.mp (hx.symm.trans hvx)).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  let P := (B.subtypeL.comp (M.toContinuousLinearMap.comp A)).codRestrict H hfor
  let Q := (E.subtypeL.comp (M.symm.toContinuousLinearMap.comp C)).codRestrict W hback
  have hPQ : LeftInverse Q P := by
    intro u
    apply Subtype.ext
    change (M.symm (M (A u))).val = u.val
    rw [M.symm_apply_apply]
    rfl
  have hQP : LeftInverse P Q := by
    intro v
    apply Subtype.ext
    change (M (M.symm (C v))).val = v.val
    rw [M.apply_symm_apply]
    rfl
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hPQ hQP, fun u σ D ↦ hM (A u) σ D⟩

private theorem scalarIntervalSobolev_split_support (I : Set ℝ) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) {l : ℝ} (hl : l < 0) :
    let W := sobolevFamilySupport volume (scalarIntervalSobolevFamily I s)
    ∃ p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0), ∀ u D,
      ((p u).1.val D : ℝ → ℂ) =ᵐ[volume] (Ico l 0).indicator (u.val D : ℝ → ℂ) ∧
      ((p u).2.val D : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator (u.val D : ℝ → ℂ) := by
  intro W
  let E := scalarIntervalSobolevFamily I s
  let i : W (Ici l) →L[ℂ] E := (W (Ici l)).subtypeL.codRestrict E
    (fun u ↦ ((scalarIntervalSobolev_support_iff I s measurableSet_Ici _).mp u.property).1)
  have restrict {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
      ∃ P : W (Ici l) →L[ℂ] W B, ∀ u D,
        ((P u).val D : ℝ → ℂ) =ᵐ[volume] A.indicator (u.val D : ℝ → ℂ) := by
    obtain ⟨P, hP⟩ := scalarIntervalSobolev_cutoff_operator I hconn hne s hs A hA
    have hin (u : W (Ici l)) : (P (i u)).val ∈ W B := by
      apply (scalarIntervalSobolev_support_iff I s hB _).mpr
      refine ⟨(P (i u)).property, fun D ↦ ?_⟩
      filter_upwards [hP (i u) D] with x hx
      by_cases h : x ∈ B
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hx, indicator_of_notMem (fun h' ↦ h (hAB h'))]
    exact ⟨(E.subtypeL.comp (P.comp i)).codRestrict (W B) hin, fun u D ↦ hP (i u) D⟩
  obtain ⟨A, hA⟩ := restrict measurableSet_Ico measurableSet_Icc Ico_subset_Icc_self
  obtain ⟨B, hB⟩ := restrict (measurableSet_Ici (a := 0)) measurableSet_Ici Subset.rfl
  let P := A.prod B
  have hinc {U : Set ℝ} (hU : MeasurableSet U) (hUl : U ⊆ Ici l) :
      W U ≤ W (Ici l) := by
    intro u hu
    obtain ⟨huE, hsupp⟩ := (scalarIntervalSobolev_support_iff I s hU u).mp hu
    refine (scalarIntervalSobolev_support_iff I s measurableSet_Ici u).mpr ⟨huE, fun D ↦ ?_⟩
    filter_upwards [hsupp D] with x hx
    by_cases h : x ∈ Ici l
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx, indicator_of_notMem (fun h' ↦ h (hUl h'))]
  let j : W (Icc l 0) →L[ℂ] W (Ici l) :=
    (W (Icc l 0)).subtypeL.codRestrict _ (fun u ↦ hinc measurableSet_Icc Icc_subset_Ici_self u.property)
  let k : W (Ici 0) →L[ℂ] W (Ici l) :=
    (W (Ici 0)).subtypeL.codRestrict _ (fun u ↦ hinc measurableSet_Ici (Ici_subset_Ici.mpr hl.le) u.property)
  let Q := j.coprod k
  have hQP : LeftInverse Q P := by
    intro u
    apply Subtype.ext
    funext D
    have hu := ((scalarIntervalSobolev_support_iff I s measurableSet_Ici _).mp u.property).2 D
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
    change ((A u).val D + (B u).val D : CompactIntervalSobolev volume id D.left D.right s) =ᵐ[volume] _
    filter_upwards [hA u D, hB u D, hu,
      (intervalSobolev_base_ac volume id measurable_id D.left D.right s).ae_eq
        (Lp.coeFn_add ((A u).val D) ((B u).val D))] with x hAx hBx hux hx
    rw [hx, Pi.add_apply, hAx, hBx]
    by_cases h : 0 ≤ x
    · rw [indicator_of_notMem (fun h' : x ∈ Ico l 0 ↦ h'.2.not_ge h), indicator_of_mem h, zero_add]
    · rw [indicator_of_notMem (show x ∉ Ici 0 from h), add_zero]
      by_cases hlx : l ≤ x
      · rw [indicator_of_mem (show x ∈ Ico l 0 from ⟨hlx, lt_of_not_ge h⟩)]
      · rw [indicator_of_notMem (fun hx' : x ∈ Ico l 0 ↦ hlx hx'.1),
          ← indicator_of_notMem (show x ∉ Ici l from hlx), ← hux]
  have hPQ : LeftInverse P Q := by
    rintro ⟨u, v⟩
    have hu := ((scalarIntervalSobolev_support_iff I s measurableSet_Icc _).mp u.property).2
    have hv := ((scalarIntervalSobolev_support_iff I s measurableSet_Ici _).mp v.property).2
    apply Prod.ext
    · apply Subtype.ext
      funext D
      apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
      change ((A (Q (u,v))).val D : ℝ → ℂ) =ᵐ[volume] u.val D
      filter_upwards [hA (Q (u,v)) D, hu D, hv D, volume.ae_ne (0 : ℝ),
        (intervalSobolev_base_ac volume id measurable_id D.left D.right s).ae_eq
          (Lp.coeFn_add (u.val D) (v.val D))] with x hAx hux hvx hx₀ hx
      rw [hAx]
      by_cases h : x ∈ Ico l 0
      · have hno : x ∉ Ici (0 : ℝ) := h.2.not_ge
        rw [indicator_of_mem h]
        change (u.val D + v.val D) x = u.val D x
        rw [hx, Pi.add_apply, hvx, indicator_of_notMem hno, add_zero]
      · rw [indicator_of_notMem h, hux, indicator_of_notMem
          (fun hx' : x ∈ Icc l 0 ↦ h ⟨hx'.1, lt_of_le_of_ne hx'.2 hx₀⟩)]
    · apply Subtype.ext
      funext D
      apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
      change ((B (Q (u,v))).val D : ℝ → ℂ) =ᵐ[volume] v.val D
      filter_upwards [hB (Q (u,v)) D, hu D, hv D, volume.ae_ne (0 : ℝ),
        (intervalSobolev_base_ac volume id measurable_id D.left D.right s).ae_eq
          (Lp.coeFn_add (u.val D) (v.val D))] with x hBx hux hvx hx₀ hx
      rw [hBx]
      by_cases h : x ∈ Ici (0 : ℝ)
      · have hno : x ∉ Icc l 0 := fun h' ↦ hx₀ (le_antisymm h'.2 h)
        rw [indicator_of_mem h]
        change (u.val D + v.val D) x = v.val D x
        rw [hx, Pi.add_apply, hux, indicator_of_notMem hno, zero_add]
      · rw [indicator_of_notMem h, hvx, indicator_of_notMem h]
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hQP hPQ, fun u D ↦ ⟨hA u D, hB u D⟩⟩

private theorem scalarIntervalSobolev_positive_support (I J : Set ℝ) (hconnI : OrdConnected I)
    (hconnJ : OrdConnected J) (hne : I.Nonempty) (hIJ : I ⊆ J) (hJ : ∀ d ∈ J, ∃ c ∈ I, d ≤ c)
    (s : ℝ) (hs : 0 ≤ s) :
    let W (S : Set ℝ) := sobolevFamilySupport volume (scalarIntervalSobolevFamily S s) (Ici 0)
    ∃ e : W I ≃L[ℂ] W J, ∀ u D E,
      ((e u).val E : ℝ → ℂ) =ᵐ[volume] u.val D := by
  intro W
  let U := Ici (0 : ℝ)
  let ν (S : Set ℝ) (D : SobolevSubinterval S) :=
    intervalSobolevMeasure volume id D.left D.right s
  have hW (S : Set ℝ) (u : W S) :=
    (scalarIntervalSobolev_support_iff S s (U := U) measurableSet_Ici _).mp u.property
  have hrep (S : Set ℝ) (u : W S) (D E : SobolevSubinterval S) :
      (u.val D : ℝ → ℂ) =ᵐ[volume] u.val E :=
    intervalSobolev_family_ae_eq volume id measurable_id _ _ ⟨u.val, (hW S u).1⟩ D E
  have hD (D : SobolevSubinterval J) : ∃ c ∈ I, D.right ≤ c :=
    hJ D.right (D.subset (right_mem_Icc.mpr D.ordered))
  choose c hc hcd using hD
  let S (D : SobolevSubinterval J) : SobolevSubinterval I :=
    ⟨c D, c D, le_rfl, fun x hx ↦ (le_antisymm hx.2 hx.1 : x = c D).symm ▸ hc D⟩
  have hR (D : SobolevSubinterval J) : ∃ R : Lp ℂ 2 (ν I (S D)) →L[ℂ] Lp ℂ 2 (ν J D),
      ∀ f, (R f : ℝ → ℂ) =ᵐ[volume] U.indicator (f : ℝ → ℂ) := by
    let χ := U.indicator (fun _ : ℝ ↦ (1 : ℂ))
    obtain ⟨R, hR⟩ := weightedL2_multiply volume
      (continuous_intervalSobolevDensity' (c D) (c D) s).measurable
      (continuous_intervalSobolevDensity' D.left D.right s).measurable
      (intervalSobolevDensity_pos _ _ _) (intervalSobolevDensity_pos _ _ _) χ
      (measurable_const.indicator measurableSet_Ici) (fun x ↦ by
        by_cases hx : x ∈ U
        · simp only [χ, indicator_of_mem hx, norm_one, one_pow, one_mul, intervalSobolevDensity, max_self]
          exact mul_le_mul_of_nonneg_right (max_le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [D.ordered, hcd D]) hx))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hcd D]) hx)))
            (Real.rpow_nonneg (by positivity) _)
        · simp only [χ, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul]
          exact (intervalSobolevDensity_pos _ _ _ _).le)
    refine ⟨R, fun f ↦ (hR f).2.mono fun x hx ↦ ?_⟩
    change R f x = f x * U.indicator (fun _ ↦ (1 : ℂ)) x at hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, mul_one] at hx
      rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h, mul_zero] at hx
      rwa [indicator_of_notMem h]
  choose R hR using hR
  let T := ContinuousLinearMap.pi fun D ↦ (R D).comp ((ContinuousLinearMap.proj (S D)).comp (W I).subtypeL)
  have hT (u : W I) (D : SobolevSubinterval J) (E : SobolevSubinterval I) :
      (T u D : ℝ → ℂ) =ᵐ[volume] u.val E :=
    (hR D _).trans (((hW I u).2 (S D)).symm.trans (hrep I u (S D) E))
  have hTin (u : W I) : T u ∈ W J := by
    let D₀ := Classical.choice (show Nonempty (SobolevSubinterval I) from by
      obtain ⟨x,hx⟩ := hne
      exact ⟨⟨x,x,le_rfl,fun y hy ↦ (le_antisymm hy.2 hy.1 : y = x).symm ▸ hx⟩⟩)
    apply (scalarIntervalSobolev_support_iff J s measurableSet_Ici _).mpr
    refine ⟨scalarIntervalSobolev_mem_of_compatible J hconnJ (hne.mono hIJ) s hs _ (fun D E ↦
      (hT u D D₀).trans (hT u E D₀).symm), fun D ↦ ?_⟩
    filter_upwards [hT u D D₀, (hW I u).2 D₀] with x hx hux
    change T u D x = U.indicator (T u D : ℝ → ℂ) x
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hux ⊢
      exact hx.trans hux
  let d (D : SobolevSubinterval I) : SobolevSubinterval J :=
    ⟨D.left,D.right,D.ordered,D.subset.trans hIJ⟩
  let V := ContinuousLinearMap.pi fun D ↦ (ContinuousLinearMap.proj (d D)).comp (W J).subtypeL
  have hVin (v : W J) : V v ∈ W I :=
    (scalarIntervalSobolev_support_iff I s measurableSet_Ici _).mpr
      ⟨scalarIntervalSobolev_mem_of_compatible I hconnI hne s hs _ (fun D E ↦ hrep J v (d D) (d E)),
        fun D ↦ (hW J v).2 (d D)⟩
  let P := T.codRestrict (W J) hTin
  let Q := V.codRestrict (W I) hVin
  have hQP : LeftInverse Q P := fun u ↦ Subtype.ext (funext fun D ↦
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq (hT u (d D) D)))
  have hPQ : LeftInverse P Q := fun v ↦ Subtype.ext (funext fun D ↦
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq
      ((hT (Q v) D (S D)).trans (hrep J v (d (S D)) D))))
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hQP hPQ, fun u D E ↦ hT u E D⟩

/-- Paper: Theorem 10.2.2.6(2), p. 568. Both rows split as products. The Mellin
maps intertwine these splittings, with the right analytic term supported on positive log
radius on the downward closure of I. -/
theorem scalarIntervalSobolev_cutoff_diagram (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s a : ℝ) (hs : 0 ≤ s) (ha : 1 < a) :
    let J := {d : ℝ | ∃ b ∈ I, d ≤ b}
    let l := -Real.log a
    let W := sobolevFamilySupport volume (scalarIntervalSobolevFamily I s)
    let H := sobolevFamilySupport volume (hardySobolevIntervalTraces I s)
    let R := sobolevFamilySupport volume (hardySobolevIntervalTraces J s) (Ici 0)
    let P := hardySobolevPaleyWiener I s a
    ∃ (L : W (Icc l 0) ≃L[ℂ] P) (M : W (Ici l) ≃L[ℂ] H (Ici l)) (T : W (Ici 0) ≃L[ℂ] R)
      (p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0)) (q : H (Ici l) ≃L[ℂ] P × R),
      IsSobolevFamilyMellin L ∧ IsSobolevFamilyMellin M ∧ IsSobolevFamilyMellin T ∧
      ∀ u, q (M u) = (L (p u).1, T (p u).2) ∧ ∀ D,
        ((p u).1.val D : ℝ → ℂ) =ᵐ[volume] (Ico l 0).indicator (u.val D : ℝ → ℂ) ∧
        ((p u).2.val D : ℝ → ℂ) =ᵐ[volume] (Ici 0).indicator (u.val D : ℝ → ℂ) := by
  intro J l W H R P
  have hIJ : I ⊆ J := fun x hx ↦ ⟨x, hx, le_rfl⟩
  have hJconn : OrdConnected J := ⟨fun _ _ _ hy _ h ↦ by
    obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨b, hb, h.2.trans hyb⟩⟩
  have hJ : IsClosed J := by
    by_cases h : BddAbove I
    · have hsup : sSup I ∈ I := by
        have hs' := csSup_mem_closure hne h
        rwa [hI.closure_eq] at hs'
      rw [show J = Iic (sSup I) from Set.ext fun x ↦
        ⟨fun ⟨b, hb, hxb⟩ ↦ hxb.trans (le_csSup h hb), fun hx ↦ ⟨sSup I, hsup, hx⟩⟩]
      exact isClosed_Iic
    · rw [show J = univ from eq_univ_of_forall fun x ↦
        let ⟨b, hb, hxb⟩ := not_bddAbove_iff.mp h x
        ⟨b, hb, hxb.le⟩]
      exact isClosed_univ
  obtain ⟨L, hL⟩ := scalarIntervalSobolev_mellin_support I hI hconn hne s hs (Icc l 0) measurableSet_Icc
  obtain ⟨M, hM⟩ := scalarIntervalSobolev_mellin_support I hI hconn hne s hs (Ici l) measurableSet_Ici
  obtain ⟨U, hU⟩ := scalarIntervalSobolev_mellin_support J hJ hJconn (hne.mono hIJ) s hs (Ici 0) measurableSet_Ici
  obtain ⟨e, he⟩ := scalarIntervalSobolev_positive_support I J hconn hJconn hne hIJ (fun _ h ↦ h) s hs
  obtain ⟨p, hp⟩ := scalarIntervalSobolev_split_support I hconn hne s hs (l := l)
    (neg_lt_zero.mpr (Real.log_pos ha))
  let T := e.trans U
  have hT : IsSobolevFamilyMellin T := by
    intro u σ D
    obtain ⟨b,hb⟩ := hne
    let E : SobolevSubinterval J := ⟨b,b,le_rfl,fun x hx ↦
      (le_antisymm hx.2 hx.1 : x = b).symm ▸ hIJ hb⟩
    exact (hU (e u) σ E).trans ((he u D E).mono fun x hx ↦ congrArg ((Real.exp (σ * x) : ℂ) * ·) hx)
  let q := M.symm.trans (p.trans (L.prodCongr T))
  refine ⟨L, M, T, p, q, hL, hM, hT, fun u ↦ ⟨?_, hp u⟩⟩
  change (L (p (M.symm (M u))).1, T (p (M.symm (M u))).2) = _
  exact congrArg (fun w : W (Ici l) ↦ (L (p w).1, T (p w).2)) (M.symm_apply_apply u)

/-- Paper: Theorem 10.2.2.6(1), p. 568. For every containing open
interval the closure of its supported tests equals the range of the closed-half-line
indicator on the simultaneous completion. Taking J to be the whole line gives the entire core. -/
theorem scalarIntervalSobolev_cutoff_closure (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s)
    (J : Set ℝ) (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J) :
    let E := scalarIntervalSobolevFamily I s
    let μ := volume
    let U := Ici (-Real.log A)
    ∃ P : E →L[ℂ] E, P.comp P = P ∧ IsClosed (range P) ∧
      (∀ (u : E) K, ((P u).val K : ℝ → ℂ) =ᵐ[μ] U.indicator (u.val K : ℝ → ℂ)) ∧
      closure {u : E | ∃ f : PositiveRealExponentialDecay J, tsupport f.val ⊆ Ioi (-Real.log A) ∧
        ∀ K, (u.val K : ℝ → ℂ) =ᵐ[μ] f.val} = range P := by
  intro E μ U
  obtain ⟨P, hP⟩ := scalarIntervalSobolev_cutoff_operator I hconn hne s hs U measurableSet_Ici
  have hfix (u : E) : P u = u ↔ ∀ D, (u.val D : ℝ → ℂ) =ᵐ[volume] U.indicator (u.val D : ℝ → ℂ) := by
    refine ⟨fun h D ↦ by simpa only [h] using hP u D, fun h ↦ Subtype.ext (funext fun D ↦ Lp.ext ?_)⟩
    exact (withDensity_absolutelyContinuous _ _).ae_eq ((hP u D).trans (h D).symm)
  have hidem (u : E) : P (P u) = P u := by
    apply (hfix (P u)).mpr
    intro D
    filter_upwards [hP u D] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hx ⊢
      exact hx
  have hrange : range P = {u | P u = u} :=
    Set.ext fun u ↦ ⟨fun ⟨v,h⟩ ↦ h ▸ hidem v, fun h ↦ ⟨u,h⟩⟩
  have hclosed : IsClosed (range P) := hrange.symm ▸ isClosed_eq P.continuous continuous_id
  refine ⟨P, ContinuousLinearMap.ext hidem, hclosed, hP, ?_⟩
  let S := {u : E | ∃ f : PositiveRealExponentialDecay J, tsupport f.val ⊆ Ioi (-Real.log A) ∧
    ∀ D, (u.val D : ℝ → ℂ) =ᵐ[volume] f.val}
  change closure S = range P
  apply le_antisymm
  · apply closure_minimal _ hclosed
    rintro u ⟨f,hf,hu⟩
    refine ⟨u, (hfix u).mpr fun D ↦ ?_⟩
    filter_upwards [hu D] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx]
      exact image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hf ht)))
  · rintro u ⟨v,rfl⟩
    obtain ⟨b,hb⟩ := hne
    let D₀ : SobolevSubinterval I := ⟨b,b,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
    obtain ⟨j, -, -, hj⟩ := scalarIntervalSobolev_dense I J hI hconn ⟨b,hb⟩ s hs hJ hJconn hIJ
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change (P v).val ∈ closure (Subtype.val '' S)
    refine intervalSobolev_family_mem_closure volume id measurable_id hconn D₀ s _ _
      (intervalSobolev_family_ae_eq volume id measurable_id _ _ (P v)) ?_ ?_
    · rintro _ ⟨u, _, rfl⟩
      exact intervalSobolev_family_ae_eq volume id measurable_id _ _ u
    · intro D
      have ht := scalarDecay_cutoff_range J (-Real.log A) (intervalSobolevDensity D.left D.right s)
        (continuous_intervalSobolevDensity' D.left D.right s) (intervalSobolevDensity_pos D.left D.right s)
      dsimp only at ht
      have hp : (P v).val D ∈ range (hardySobolevCutoff
          (μ := intervalSobolevMeasure volume id D.left D.right s) (U := U) measurableSet_Ici) := by
        refine ⟨v.val D, Lp.ext ?_⟩
        exact (MemLp.coeFn_toLp _).trans
          ((withDensity_absolutelyContinuous _ _).ae_eq (hP v D)).symm
      refine closure_mono ?_ (ht.symm ▸ hp)
      rintro q ⟨f,hf,hq⟩
      refine ⟨(j f).val, ⟨j f, ⟨f,hf,hj f⟩, rfl⟩, ?_⟩
      exact Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hj f D).trans hq.symm))

/-- Paper: Corollary 10.2.2.8, p. 569. Every jet below the supremum and each
admitted jet at a finite supremum has a continuous moment functional on the supported
completion. Precomposition with the indicator gives the functional on the full space. -/
theorem scalarIntervalSobolev_cutoff_eval (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s)
    (z : ℂ) (k : ℕ) (hz : (∃ c ∈ I, z.re < c) ∨ IsGreatest I z.re ∧ 2 * (k : ℝ) + 1 < s) :
    let μ := volume
    let U := Ici (-Real.log A)
    let B := fun (x : ℝ) ↦ (x : ℂ)^k * Complex.exp (z * (x : ℂ))
    ∃ Λ : scalarIntervalSobolevFamily I s →L[ℂ] ℂ, ∀ u K,
      let f := U.indicator (u.val K : ℝ → ℂ)
      Integrable (fun x ↦ f x * B x) μ ∧ Λ u = ∫ x, f x * B x ∂μ := by
  intro μ U B
  have H : ∃ c ∈ I, ∃ L : CompactIntervalSobolev volume id c c s →L[ℂ] ℂ,
      ∀ f, Integrable (fun x ↦ f x * U.indicator B x) volume ∧
        L f = ∫ x, f x * U.indicator B x := by
    rcases hz with ⟨c, hc, hzc⟩ | ⟨hmax, hk⟩
    · obtain ⟨L,hL⟩ := intervalSobolev_cutoff_moment_functional c c s hs hA z hzc k
      exact ⟨c,hc,L,hL⟩
    · obtain ⟨L,hL⟩ := intervalSobolev_boundary_moment_functional z.re z.re s k z
        ⟨le_rfl,le_rfl⟩ hk measurableSet_Ici
      exact ⟨z.re,hmax.1,L,hL⟩
  obtain ⟨c,hc,L,hL⟩ := H
  let D : SobolevSubinterval I := ⟨c,c,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = c).symm ▸ hc⟩
  let W := scalarIntervalSobolevFamily I s
  refine ⟨L.comp ((ContinuousLinearMap.proj D).comp W.subtypeL), fun u K ↦ ?_⟩
  have he : (fun x ↦ u.val D x * U.indicator B x) =ᵐ[volume]
      fun x ↦ U.indicator (u.val K : ℝ → ℂ) x * B x := by
    filter_upwards [intervalSobolev_family_ae_eq volume id measurable_id _ _ u D K] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h, hx]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, zero_mul]
  exact ⟨(hL (u.val D)).1.congr he, (hL (u.val D)).2.trans (integral_congr_ae he)⟩

/-- Paper: Corollary 10.2.2.8(1), p. 569. On every abscissa below the supremum
the supported Mellin integral is holomorphic and differentiation inserts the log moment. -/
theorem scalarIntervalSobolev_cutoff_iteratedDeriv_mellin (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s)
    (z : ℂ) (hz : ∃ c ∈ I, z.re < c) (k : ℕ) (u : scalarIntervalSobolevFamily I s) (K : SobolevSubinterval I) :
    let μ := volume
    let f := (Ici (-Real.log A)).indicator (u.val K : ℝ → ℂ)
    let B := fun (w : ℂ) (x : ℝ) ↦ Complex.exp (w * (x : ℂ))
    let M := fun w : ℂ ↦ ∫ x, f x * B w x ∂μ
    AnalyticAt ℂ M z ∧ Integrable (fun x ↦ f x * (x : ℂ)^k * B z x) μ ∧
      iteratedDeriv k M z = ∫ x, f x * (x : ℂ)^k * B z x ∂μ := by
  intro μ f B M
  obtain ⟨c,hc,hzc⟩ := hz
  have hint : ∀ σ ∈ Ioo (z.re - 1) c, ∀ n : ℕ,
      Integrable (fun x : ℝ ↦ f x * (x : ℂ) ^ n * Complex.exp ((σ : ℂ) * (x : ℂ))) volume := by
    intro σ hσ n
    obtain ⟨_, hΛ⟩ := scalarIntervalSobolev_cutoff_eval I hI hconn hne A s hA hs (σ : ℂ) n
      (Or.inl ⟨c,hc,by simpa only [Complex.ofReal_re] using hσ.2⟩)
    simpa only [mul_assoc] using (hΛ u K).1
  exact iteratedDeriv_exp_moment hint k (show z.re ∈ Ioo (z.re - 1) c from ⟨by linarith,hzc⟩)

/-- Paper: Corollary 10.2.2.8(2), p. 569. At a finite supremum the supported
jet on the supported tests for each containing open interval extends continuously exactly
when the real degree exceeds twice its order plus one. -/
theorem scalarIntervalSobolev_cutoff_eval_boundary_iff (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s)
    (z : ℂ) (hz : IsGreatest I z.re) (k : ℕ)
    (J : Set ℝ) (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J) :
    let μ := volume
    let E := scalarIntervalSobolevFamily I s
    (∃ Λ : E →L[ℂ] ℂ, ∀ (f : PositiveRealExponentialDecay J) (u : E),
      tsupport f.val ⊆ Ioi (-Real.log A) →
      (∀ K, (u.val K : ℝ → ℂ) =ᵐ[μ] f.val) →
      Λ u = iteratedDeriv k (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f).val z) ↔
      2 * (k : ℝ) + 1 < s := by
  intro μ E
  let D₀ : SobolevSubinterval I := ⟨z.re,z.re,le_rfl,fun x hx ↦
    (le_antisymm hx.2 hx.1 : x = z.re).symm ▸ hz.1⟩
  have hder (f : PositiveRealExponentialDecay J) :
      iteratedDeriv k (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f).val z =
        iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z := by
    have hnear : ∀ᶠ w in 𝓝 z, w.re ∈ J :=
      (hJ.preimage Complex.continuous_re).mem_nhds (hIJ hz.1)
    have heq : (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f).val =ᶠ[𝓝 z]
        mellin (fun t ↦ f.val (Real.log t)) :=
      hnear.mono fun w hw ↦ positiveRealFourierMellin_apply J hJ hJconn (hne.mono hIJ) f w hw
    exact heq.iteratedDeriv_eq k
  constructor
  · rintro ⟨Λ, hΛ⟩
    obtain ⟨D, L, hD, hL⟩ := scalarIntervalSobolev_factor I hI hconn hne s hs D₀ Λ
    have hb : z.re = D.right :=
      le_antisymm (hD ⟨le_rfl,le_rfl⟩).2 (hz.2 (D.subset (right_mem_Icc.mpr D.ordered)))
    obtain ⟨j, -, -, hj⟩ := scalarIntervalSobolev_dense I univ hI hconn hne s hs
      isOpen_univ ordConnected_univ (subset_univ _)
    have hpos := integrableOn_sq_moment_kernel_of_eval D.left D.right s D.ordered hs k z
      isOpen_Ioi L (V := Ioi 1) fun f u hf hu ↦ by
        let g : PositiveRealExponentialDecay J := ⟨f.val, (Submodule.mem_iInf _).2 fun c ↦
          (Submodule.mem_iInf _).1 f.property ⟨c, mem_univ _⟩⟩
        have hu' : u = (j f).val D :=
          Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq (hu.trans (hj f D).symm))
        rw [hu', ← hL]
        exact (hΛ g (j f) (hf.trans (Ioi_subset_Ioi (by linarith [Real.log_pos hA]))) (hj f)).trans (hder g)
    exact lt_of_integrableOn_pow_mul_rpow_inv hs (hpos.congr_fun (fun x hx ↦
      sq_moment_kernel_div_density_eq D.ordered k z
        (Or.inl ⟨hb, by linarith [show (1 : ℝ) < x from hx]⟩)) measurableSet_Ioi)
  · intro hk
    obtain ⟨Λ,hΛ⟩ := scalarIntervalSobolev_cutoff_eval I hI hconn hne A s hA hs z k (Or.inr ⟨hz,hk⟩)
    refine ⟨Λ, fun f u hf hu ↦ ?_⟩
    rw [(hΛ u D₀).2, hder f, scalarDecay_mellin_deriv hJ f k (hIJ hz.1),
      mellin_logProfile (fun x : ℝ ↦ (x : ℂ)^k * f.val x)]
    apply integral_congr_ae
    filter_upwards [hu D₀] with x hx
    by_cases h : x ∈ Ici (-Real.log A)
    · rw [indicator_of_mem h, hx]
      ring
    · rw [indicator_of_notMem h,
        image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hf ht))), zero_mul, mul_zero, zero_mul]

/-- Paper: Corollary 10.2.2.8, p. 569. On a compact base every order extends at a
distinct lower endpoint. The supported upper endpoint admits exactly the orders with 2k+1<s. -/
theorem scalarIntervalSobolev_cutoff_eval_endpoints_iff (a b A s : ℝ)
    (_hab : a ≤ b) (_hA : 1 < A) (_hs : 0 ≤ s) (k : ℕ) (z : ℂ)
    (_hz : z.re ∈ ({a, b} : Set ℝ)) :
    let E := CompactIntervalSobolev volume id a b s
    (∃ Λ : E →L[ℂ] ℂ, ∀ (f : PositiveRealExponentialDecay univ) (u : E),
      tsupport f.val ⊆ Ioi (-Real.log A) → (u : ℝ → ℂ) =ᵐ[volume] f.val →
        Λ u = iteratedDeriv k (mellin (fun t ↦ f.val (Real.log t))) z) ↔
      z.re < b ∨ 2 * (k : ℝ) + 1 < s := by
  intro E
  exact intervalSobolev_cutoff_eval_endpoints_iff a b A s _hab _hA _hs k z _hz

end Interval

section ModulatedInterval

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)

local notation "K" => m.toMonoidHom.ker
attribute [local instance] instMeasurableSpaceDualKerSec2

/-- Paper: Definition 10.2.2.9, p. 570. The compact-base specialization uses the
weighted L² space for canonical Haar measure. -/
abbrev ModulatedIntervalSobolev (a b s : ℝ) :=
  CompactIntervalSobolev (canonicalModulatedHaar m hm) (logModule m) a b s

/-- Paper: Definition 10.2.2.9, p. 570. The group completion closes the test profiles in the
product of the compact-interval Hilbert spaces for canonical Haar measure. -/
def modulatedIntervalSobolevFamily (I : Set ℝ) (s : ℝ) :=
  intervalSobolevFamily (canonicalModulatedHaar m hm) (logModule m) I s
    (range fun f : ModulatedExponentialDecay m univ ↦ f.val)

instance instCompleteSpaceModulatedIntervalSobolevFamily (I : Set ℝ) (s : ℝ) :
    CompleteSpace (modulatedIntervalSobolevFamily m hm I s) := by
  unfold modulatedIntervalSobolevFamily
  infer_instance

/-- Paper: Definition 10.2.2.9, p. 570. For a surjective modulation the symmetric
band has exact canonical Haar mass 2 log λ, including the band at λ=1. -/
theorem modulatedIntervalSobolev_band_mass (hms : Surjective m) (t : ℝ) (ht : 1 ≤ t) :
    canonicalModulatedHaar m hm {g | t⁻¹ ≤ ((m g).val : ℝ) ∧ ((m g).val : ℝ) ≤ t} =
      ENNReal.ofReal (2 * Real.log t) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have htBand : {g | t⁻¹ ≤ ((m g).val : ℝ) ∧ ((m g).val : ℝ) ≤ t} =
      logModule m ⁻¹' Icc (-Real.log t) (Real.log t) := by
    ext g
    have hg : 0 < ((m g).val : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero (m g).ne_zero)
    change (t⁻¹ ≤ ((m g).val : ℝ) ∧ ((m g).val : ℝ) ≤ t) ↔
      -Real.log t ≤ Real.log ((m g).val : ℝ) ∧ Real.log ((m g).val : ℝ) ≤ Real.log t
    rw [← Real.log_inv]
    exact and_congr (Real.log_le_log_iff (inv_pos.mpr ht₀) hg).symm (Real.log_le_log_iff hg ht₀).symm
  rw [htBand, (sobolev_log_preserving m hm hms).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]
  congr 1
  ring

private theorem sobolev_interval_poly_bound (a b s : ℝ) :
    ∃ n : ℕ, ∀ x : ℝ, intervalSobolevDensity a b s x ≤ 1 * (1 + |x|) ^ n *
      max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s / 2)
  refine ⟨2 * n, fun x ↦ ?_⟩
  rw [one_mul, intervalSobolevDensity, mul_comm (max _ _)]
  apply mul_le_mul_of_nonneg_right _ ((Real.exp_pos _).le.trans (le_max_left _ _))
  calc
    (1 + x ^ 2) ^ (s / 2) ≤ (1 + x ^ 2) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) hn
    _ = (1 + x ^ 2) ^ n := Real.rpow_natCast _ _
    _ ≤ ((1 + |x|) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg x, sq_abs x]) n
    _ = _ := (pow_mul _ _ _).symm

/-- The compact weighted L² specialization supplies representatives for the proofs
in this file and in Ch11_TraceSpectral/Sec2. The general density theorem uses the whole
compact-subinterval family. -/
theorem modulatedIntervalSobolev_dense_prev
    (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s) (J : Set ℝ)
    (_hJ : IsOpen J) (_hInt : OrdConnected J) (_hsub : Icc a b ⊆ J) :
    ∃ j : ModulatedExponentialDecay m J →L[ℂ] ModulatedIntervalSobolev m hm a b s,
      Injective j ∧ DenseRange j ∧
      ∀ f, (j f : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] f.val := by
  let hpoly := sobolev_interval_poly_bound a b s
  let h := modulatedDecay_dense_of_weight m hm J _hJ a b _hab (_hsub (left_mem_Icc.mpr _hab))
    (_hsub (right_mem_Icc.mpr _hab)) (intervalSobolevDensity a b s) (continuous_intervalSobolevDensity' a b s)
    (intervalSobolevDensity_pos a b s) 1 zero_le_one hpoly.choose hpoly.choose_spec
  exact h

private theorem modulatedIntervalSobolev_mem_of_compatible (I : Set ℝ) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (v : ∀ D : SobolevSubinterval I, ModulatedIntervalSobolev m hm D.left D.right s)
    (hv : ∀ D L, (v D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] v L) :
    v ∈ modulatedIntervalSobolevFamily m hm I s := by
  let μ := canonicalModulatedHaar m hm
  have hr : Measurable (logModule m) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log
  obtain ⟨b, hb⟩ := hne
  let D₀ : SobolevSubinterval I := ⟨b,b,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
  choose j _ hd hj using (fun D : SobolevSubinterval I ↦ modulatedIntervalSobolev_dense_prev m hm
    D.left D.right s D.ordered hs univ isOpen_univ ordConnected_univ (subset_univ _))
  refine intervalSobolev_family_of_compatible μ (logModule m) hr hconn D₀ s _ ?_ ?_ v hv
  · intro D x
    exact closure_mono (by rintro _ ⟨f,rfl⟩; exact ⟨f.val,mem_range_self f,hj D f⟩) (hd D x)
  · rintro _ ⟨f,rfl⟩ D
    exact (Lp.memLp (j D f)).ae_eq ((withDensity_absolutelyContinuous _ _).ae_eq (hj D f))

/-- Paper: Definition 10.2.2.9, p. 570. For a compact base the projection from
the canonical group completion to its single defining Hilbert space is an isomorphism. -/
theorem modulatedIntervalSobolevFamily_compact (hms : Surjective m) (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    let D : SobolevSubinterval (Icc a b) := ⟨a, b, hab, Subset.rfl⟩
    ∃ T : modulatedIntervalSobolevFamily m hm (Icc a b) s ≃L[ℂ] ModulatedIntervalSobolev m hm a b s,
      ∀ u, T u = u.val D := by
  intro D
  let I := Icc a b
  let W := modulatedIntervalSobolevFamily m hm I s
  let μ := canonicalModulatedHaar m hm
  have hr : Measurable (logModule m) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log
  choose R hR using fun L : SobolevSubinterval I ↦ intervalSobolev_restrict_of_subset μ (logModule m) hr s
    (D := D) (L := L) L.subset
  let P : W →L[ℂ] ModulatedIntervalSobolev m hm a b s :=
    (ContinuousLinearMap.proj D).comp W.subtypeL
  let T := ContinuousLinearMap.pi R
  have hT (f : ModulatedIntervalSobolev m hm a b s) : T f ∈ W :=
    modulatedIntervalSobolev_mem_of_compatible m hm I ordConnected_Icc ⟨a,left_mem_Icc.mpr hab⟩ s hs
      (T f) (fun L F ↦ (hR L f).2.trans (hR F f).2.symm)
  let Q := T.codRestrict W hT
  have hQP : LeftInverse Q P := by
    intro u
    apply Subtype.ext
    funext L
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq _)
    exact (hR L (u.val D)).2.trans (intervalSobolev_family_ae_eq μ (logModule m) hr _ _ u D L)
  have hPQ : LeftInverse P Q := fun f ↦
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq (hR D f).2)
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hQP hPQ, fun _ ↦ rfl⟩

/-- Paper: Lemma 10.2.2.10(1), p. 570. Tests from a containing open interval
embed densely in the completion for all compact subintervals with their original Haar classes. -/
theorem modulatedIntervalSobolev_dense (hms : Surjective m) (I J : Set ℝ)
    (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J) :
    ∃ j : ModulatedExponentialDecay m J →L[ℂ] modulatedIntervalSobolevFamily m hm I s,
      Injective j ∧ DenseRange j ∧ ∀ f D, ((j f).val D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] f.val := by
  let μ := canonicalModulatedHaar m hm
  let W := modulatedIntervalSobolevFamily m hm I s
  have hr : Measurable (logModule m) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log
  obtain ⟨b,hb⟩ := hne
  let D₀ : SobolevSubinterval I := ⟨b,b,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
  choose j hinj hd hj using (fun D : SobolevSubinterval I ↦ modulatedIntervalSobolev_dense_prev m hm D.left D.right
    s D.ordered hs J hJ hJconn (D.subset.trans hIJ))
  let T := ContinuousLinearMap.pi j
  let L := T.codRestrict W (fun f ↦ modulatedIntervalSobolev_mem_of_compatible m hm I hconn ⟨b,hb⟩ s hs
    (T f) (fun D E ↦ (hj D f).trans (hj E f).symm))
  refine ⟨L, fun f g h ↦ hinj D₀ (congrArg (fun u : W ↦ u.val D₀) h), fun u ↦ ?_, fun f D ↦ hj D f⟩
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change u.val ∈ closure (Subtype.val '' range L)
  refine intervalSobolev_family_mem_closure μ (logModule m) hr hconn D₀ s _ u.val
    (intervalSobolev_family_ae_eq μ (logModule m) hr _ _ u) ?_ ?_
  · rintro _ ⟨v, _, rfl⟩
    exact intervalSobolev_family_ae_eq μ (logModule m) hr _ _ v
  · intro D
    apply closure_mono _ (hd D (u.val D))
    rintro _ ⟨f,rfl⟩
    exact ⟨(L f).val, ⟨L f, mem_range_self f, rfl⟩, rfl⟩

/-- Paper: Lemma 10.2.2.10(1), p. 570. Complete algebraic tensors for the family
of Hilbert tensor norms by closing the elementary tensors in the product of the
corresponding Hilbert completions. -/
def sobolevHilbertTensorFamily {ι : Type*} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (H : Submodule ℂ (∀ i, V i)) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Submodule ℂ (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E)) :=
  (Submodule.span ℂ {w | ∃ (v : H) (e : E), ∀ i, w i = ↑(v.val i ⊗ₜ[ℂ] e)}).topologicalClosure

instance instCompleteSpaceSobolevHilbertTensorFamily {ι : Type*} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (H : Submodule ℂ (∀ i, V i)) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    CompleteSpace (sobolevHilbertTensorFamily H E) := by
  unfold sobolevHilbertTensorFamily
  infer_instance

private theorem sobolevSplit_log_coordinates (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [mK : MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) :
    let μ := canonicalModulatedHaar m hm
    let η := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    let ν := μ.withDensity fun g ↦ ENNReal.ofReal (ρ (logModule m g))
    ∃ e : (K × ℝ) ≃ᵐ G,
      (∀ p, e p = (p.1 : G) * τ (sobolevLogEquiv p.2)) ∧
      (∀ p, logModule m (e p) = p.2) ∧
      MeasurePreserving e (μ₁.prod volume) μ ∧ MeasurePreserving e (μ₁.prod η) ν := by
  have hmK : mK = Subtype.instMeasurableSpace := by
    apply Eq.trans (BorelSpace.measurable_eq (α := K))
    let : MeasurableSpace K := Subtype.instMeasurableSpace
    exact (BorelSpace.measurable_eq (α := K)).symm
  subst mK
  intro μ η ν
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let d := (MeasurableEquiv.refl K).prodCongr sobolevLogEquiv.toMeasurableEquiv
  have hd : MeasurePreserving d (μ₁.prod volume) (μ₁.prod positiveRealHaar) :=
    (MeasurePreserving.id μ₁).prod sobolevLogEquiv_preserving
  let e₀ := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  have he₀ : MeasurePreserving e₀ (μ₁.prod positiveRealHaar) μ :=
    ⟨e₀.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁).symm⟩
  let e := d.trans e₀
  have he : MeasurePreserving e (μ₁.prod volume) μ := he₀.comp hd
  have hlog (p : K × ℝ) : logModule m (e p) = p.2 := by
    change Real.log ((m ((p.1 : G) * τ (sobolevLogEquiv p.2))).val : ℝ) = _
    rw [map_mul, show m (p.1 : G) = 1 from p.1.property, one_mul, hτ]
    exact sobolevLogEquiv_log _
  refine ⟨e, fun _ ↦ rfl, hlog, he, ⟨e.measurable, ?_⟩⟩
  ext S hS
  rw [Measure.map_apply e.measurable hS, show μ₁.prod η = _ from
    prod_withDensity_right (μ := μ₁) (ν := volume) hρ.measurable.ennreal_ofReal,
    withDensity_apply _ (e.measurable hS), withDensity_apply _ hS,
    ← he.setLIntegral_comp_preimage_emb e.measurableEmbedding _ S]
  simp only [hlog]

private theorem sobolevLogEquiv_symm_apply (t : ℝ≥0ˣ) :
    sobolevLogEquiv.symm t = Real.log (t.val : ℝ) := by
  obtain ⟨x, rfl⟩ := sobolevLogEquiv.surjective t
  rw [sobolevLogEquiv.symm_apply_apply, sobolevLogEquiv_log]

private theorem modulatedIntervalSobolev_elementary (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (a b s : ℝ) (f : CompactIntervalSobolev volume id a b s) (g : Lp ℂ 2 μ₁) :
    ∃ u : ModulatedIntervalSobolev m hm a b s,
      (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1 := by
  let μ := canonicalModulatedHaar m hm
  let ρ := intervalSobolevDensity a b s
  let η := intervalSobolevMeasure volume id a b s
  let ν := intervalSobolevMeasure μ (logModule m) a b s
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_intervalSobolevDensity' a b s)
  obtain ⟨e, hecomp, -, he, hw⟩ := sobolevSplit_log_coordinates m hm τ hτ μ₁ hμ₁ ρ
    (continuous_intervalSobolevDensity' a b s)
  obtain ⟨A,hA⟩ := exists_l2TensorProduct_isometry μ₁ η
  let q := A ↑(g ⊗ₜ[ℂ] f)
  let u : ModulatedIntervalSobolev m hm a b s := Lp.compMeasurePreserving e.symm (hw.symm e) q
  have hρ : Measurable ρ := (continuous_intervalSobolevDensity' a b s).measurable
  have habs : μ₁.prod volume ≪ μ₁.prod η := by
    rw [show μ₁.prod η = _ from prod_withDensity_right (μ := μ₁) (ν := volume) hρ.ennreal_ofReal]
    exact withDensity_absolutelyContinuous'
      ((hρ.comp measurable_snd).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun p ↦ (ENNReal.ofReal_pos.mpr (intervalSobolevDensity_pos a b s p.2)).ne')
  have hq : (fun p ↦ u (e p)) =ᵐ[μ₁.prod volume] fun p ↦ f p.2 * g p.1 := by
    filter_upwards [he.quasiMeasurePreserving.ae
      ((intervalSobolev_base_ac μ (logModule m) (sobolev_log_preserving m hm hτ.surjective).measurable a b s).ae_eq
        (Lp.coeFn_compMeasurePreserving q (hw.symm e))), habs.ae_eq (hA g f)]
      with p hp hq
    exact hp.trans ((congrArg q (e.symm_apply_apply p)).trans (hq.trans (mul_comm _ _)))
  let d := (MeasurableEquiv.refl K).prodCongr sobolevLogEquiv.toMeasurableEquiv
  have hd : MeasurePreserving d (μ₁.prod volume) (μ₁.prod positiveRealHaar) :=
    (MeasurePreserving.id μ₁).prod sobolevLogEquiv_preserving
  refine ⟨u, ((hd.symm d).quasiMeasurePreserving.ae hq).mono fun p hp ↦ ?_⟩
  change u (e (p.1,sobolevLogEquiv.symm p.2)) = f (sobolevLogEquiv.symm p.2) * g p.1 at hp
  rw [hecomp] at hp
  change u ((p.1 : G) * τ (sobolevLogEquiv (sobolevLogEquiv.symm p.2))) =
    f (sobolevLogEquiv.symm p.2) * g p.1 at hp
  rw [sobolevLogEquiv.apply_symm_apply, sobolevLogEquiv_symm_apply] at hp
  exact hp

/-- Probability Haar measure on a compact group corresponds to counting measure on its
countable dual. -/
private theorem sobolev_compact_plancherel_count {Q : Type*} [CommGroup Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Countable (PontryaginDual Q)] (μ : Measure Q) [μ.IsHaarMeasure]
    (hμ : μ univ = 1) :
    IsLCAPlancherelMeasure μ (@Measure.count (PontryaginDual Q) (borel _)) := by
  let : MeasurableSpace (PontryaginDual Q) := borel _
  let : BorelSpace (PontryaginDual Q) := ⟨rfl⟩
  let : IsProbabilityMeasure μ := ⟨hμ⟩
  obtain ⟨ν, hν, -⟩ := lcaPlancherelMeasure_existsUnique μ
  let : ν.IsHaarMeasure := hν.1
  have hFourier :
      lcaFourier μ (fun _ ↦ (1 : ℂ)) = ({1} : Set (PontryaginDual Q)).indicator (fun _ ↦ 1) := by
    ext χ
    by_cases hχ : χ = 1
    · subst χ
      simp [lcaFourier, PontryaginDual.one_apply, measureReal_def, hμ]
    · obtain ⟨a, ha⟩ : ∃ a : Q, χ a ≠ 1 := by
        by_contra! h
        exact hχ (PontryaginDual.ext (fun x ↦ (h x).trans (PontryaginDual.one_apply x).symm))
      let k : Q → ℂ := fun x ↦ star (χ x : ℂ)
      have htranslate : star (χ a : ℂ) * (∫ x, k x ∂μ) = ∫ x, k x ∂μ := by
        calc
          _ = ∫ x, star (χ a : ℂ) * k x ∂μ := (integral_const_mul _ _).symm
          _ = ∫ x, k (a * x) ∂μ := by
            simp only [k, map_mul, Circle.coe_mul, star_mul, mul_comm]
          _ = _ := integral_mul_left_eq_self k a
      have ha' : star (χ a : ℂ) ≠ 1 := by
        intro h
        apply ha
        apply Subtype.ext
        simpa using congrArg (star : ℂ → ℂ) h
      have hzero : (∫ x, k x ∂μ) = 0 :=
        (mul_eq_zero.mp (show (star (χ a : ℂ) - 1) * (∫ x, k x ∂μ) = 0 by
          rw [sub_mul, one_mul, htranslate, sub_self])).resolve_left (sub_ne_zero.mpr ha')
      simpa [lcaFourier, k, hχ] using hzero
  have hNorm := (hν.2.2 (fun _ ↦ (1 : ℂ)) (integrable_const _) (memLp_const _)).2
  rw [hFourier, eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet
    (by norm_num) (by simp), eLpNorm_const' _ (by norm_num) (by simp)] at hNorm
  have hr : 0 < (1 / (2 : ℝ≥0∞).toReal : ℝ) := by norm_num
  have hνone : ν {1} = 1 := by
    apply (ENNReal.strictMono_rpow_of_pos hr).injective
    simpa [hμ] using hNorm
  have hcount : ν = Measure.count := by
    apply Measure.ext_of_singleton
    intro χ
    rw [Measure.count_singleton, ← hνone, ← measure_preimage_mul ν χ {χ}]
    congr 1
    ext ψ
    simp
  exact hcount ▸ hν

include hm in
private theorem sobolev_compact_positive_fourier [MeasurableSpace K] [BorelSpace K]
    (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1) :
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))
    ∃ Q : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E, ∀ g ω, Q g ω = lcaFourier μ₁ g ω⁻¹ := by
  intro E
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle := inferInstanceAs
    (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual K) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle).secondCountableTopology
  let : Countable (PontryaginDual K) := countable_of_Lindelof_of_discrete
  let : BorelSpace (PontryaginDual K) := ⟨rfl⟩
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  let ν : Measure (PontryaginDual K) := Measure.count
  have hν : IsLCAPlancherelMeasure μ₁ ν := sobolev_compact_plancherel_count μ₁ hμ₁
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  obtain ⟨U,hU,-⟩ := lcaFourier_unitary μ₁ ν hν
  let invL : E →ₗᵢ[ℂ] E := Lp.compMeasurePreservingₗᵢ ℂ Inv.inv (Measure.measurePreserving_inv ν)
  have hinv (w : E) : invL (invL w) = w := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ w) = w
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [inv_comp_inv] using Lp.compMeasurePreserving_id_apply w
  let V := LinearIsometryEquiv.ofSurjective invL fun w ↦ ⟨invL w, hinv w⟩
  refine ⟨U.trans V, fun g ↦ Measure.ae_count_iff.mp ?_⟩
  have hg := (Lp.memLp g).integrable (by norm_num)
  have hUg : (U g : PontryaginDual K → ℂ) =ᵐ[ν] lcaFourier μ₁ g := by
    simpa only [Lp.toLp_coeFn] using hU (g : K → ℂ) hg (Lp.memLp g)
  exact (Lp.coeFn_compMeasurePreserving (U g) (Measure.measurePreserving_inv ν)).trans
    ((Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae hUg)

private theorem scalarIntervalSobolev_coord_dense (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) (D : SobolevSubinterval I) :
    DenseRange (fun u : scalarIntervalSobolevFamily I s ↦ u.val D) := by
  obtain ⟨j, -, -, hj⟩ := scalarIntervalSobolev_dense I univ hI hconn hne s hs
    isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨q, -, hq, hqrep⟩ := scalarIntervalSobolev_dense_prev D.left D.right s D.ordered hs
    univ isOpen_univ ordConnected_univ (subset_univ _)
  intro f
  refine closure_mono ?_ (hq f)
  rintro _ ⟨g,rfl⟩
  exact ⟨j g,Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hj g D).trans (hqrep g).symm))⟩

private theorem inverse_tensor_span_coord_dense {ι : Type*} {X Y : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
    (V : Submodule ℂ (∀ i, Y i)) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : ∀ i, X i ≃ₗᵢ[ℂ] UniformSpace.Completion (Y i ⊗[ℂ] E))
    (hV : ∀ i, DenseRange (fun v : V ↦ v.val i)) :
    let T := ContinuousLinearEquiv.piCongrRight fun i ↦ (P i).toContinuousLinearEquiv
    let A := {w : ∀ i, UniformSpace.Completion (Y i ⊗[ℂ] E) |
      ∃ (v : V) (g : E), ∀ i, w i = ↑(v.val i ⊗ₜ[ℂ] g)}
    let S := Submodule.span ℂ (T.symm '' A)
    ∀ i, Dense ((fun w : (∀ j, X j) ↦ w i) '' (S : Set (∀ j, X j))) := by
  intro T A S D x
  let Z := UniformSpace.Completion (Y D ⊗[ℂ] E)
  let C := (S.map (LinearMap.proj D)).topologicalClosure
  change x ∈ C
  let Q := C.comap ((P D).symm.toContinuousLinearEquiv.toLinearEquiv.toLinearMap)
  have hQc : IsClosed (Q : Set Z) :=
    (Submodule.isClosed_topologicalClosure _).preimage (P D).symm.continuous
  have hprod (f : Y D) (g : E) : (↑(f ⊗ₜ[ℂ] g) : Z) ∈ Q := by
    refine (hV D).induction_on f (hQc.preimage ?_) fun v ↦ ?_
    · have hmul : Continuous (fun f : Y D ↦ f ⊗ₜ[ℂ] g) := by fun_prop
      have hcoe : Continuous ((↑) : Y D ⊗[ℂ] E → Z) :=
        UniformSpace.Completion.continuous_coe (Y D ⊗[ℂ] E)
      have hcomp := hcoe.comp hmul
      exact hcomp
    · let w (i : ι) : UniformSpace.Completion (Y i ⊗[ℂ] E) := ↑(v.val i ⊗ₜ[ℂ] g)
      apply (S.map (LinearMap.proj D)).le_topologicalClosure
      exact ⟨T.symm w, Submodule.subset_span ⟨w, ⟨v, g, fun _ ↦ rfl⟩, rfl⟩, rfl⟩
  have ht (v : Y D ⊗[ℂ] E) : (↑v : Z) ∈ Q := by
    induction v using TensorProduct.inductionOn with
    | tmul f g => exact hprod f g
    | add v w hv hw => simpa only [UniformSpace.Completion.coe_add] using Q.add_mem hv hw
  have h : P D x ∈ Q :=
    UniformSpace.Completion.denseRange_coe.induction_on (P D x) hQc ht
  change (P D).symm (P D x) ∈ C at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

private theorem continuousLinearEquiv_of_submodule_image {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (T : X ≃L[ℂ] Y) (P : Submodule ℂ X) (Q : Submodule ℂ Y)
    (h : P.map T.toLinearEquiv.toLinearMap = Q) :
    ∃ C : P ≃L[ℂ] Q, ∀ u, (C u).val = T u.val := by
  let e := T.toLinearEquiv.ofSubmodules P Q h
  let C : P ≃L[ℂ] Q :=
    { toLinearEquiv := e
      continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk
        (fun u ↦ (e u).property)
      continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun v ↦ (e.symm v).property) }
  exact ⟨C, fun _ ↦ rfl⟩

private theorem intervalSobolev_family_closure_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → ℝ) (hr : Measurable r) {I : Set ℝ} (hconn : OrdConnected I)
    (D₀ : SobolevSubinterval I) (s : ℝ) (tests : Set (X → ℂ))
    (S : Submodule ℂ (∀ D : SobolevSubinterval I, CompactIntervalSobolev μ r D.left D.right s))
    (hS : S ≤ intervalSobolevFamily μ r I s tests)
    (hDense : ∀ D : SobolevSubinterval I, Dense
      ((fun (u : ∀ F : SobolevSubinterval I, CompactIntervalSobolev μ r F.left F.right s) ↦ u D) '' (S : Set _))) :
    S.topologicalClosure = intervalSobolevFamily μ r I s tests := by
  apply le_antisymm (Submodule.topologicalClosure_minimal S hS (Submodule.isClosed_topologicalClosure _))
  intro w hw
  exact intervalSobolev_family_mem_closure μ r hr hconn D₀ s (S : Set _) w
    (intervalSobolev_family_ae_eq μ r hr s tests ⟨w,hw⟩)
    (fun y hy ↦ intervalSobolev_family_ae_eq μ r hr s tests ⟨y,hS hy⟩)
    (fun D ↦ hDense D (w D))

private theorem modulatedIntervalSobolev_mem_of_tensor_rep (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (u : ∀ D : SobolevSubinterval I, ModulatedIntervalSobolev m hm D.left D.right s)
    (v : scalarIntervalSobolevFamily I s) (g : Lp ℂ 2 μ₁)
    (hu : ∀ D, (fun p : K × ℝ≥0ˣ ↦ u D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
      fun p ↦ v.val D (Real.log (p.2.val : ℝ)) * g p.1) :
    u ∈ modulatedIntervalSobolevFamily m hm I s := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  obtain ⟨e, hecomp, -, he, -⟩ := sobolevSplit_log_coordinates m hm τ hτ μ₁ hμ₁
    (fun _ ↦ 1) continuous_const
  let δ := (MeasurableEquiv.refl K).prodCongr sobolevLogEquiv.toMeasurableEquiv
  have hδ : MeasurePreserving δ (μ₁.prod volume) (μ₁.prod positiveRealHaar) :=
    (MeasurePreserving.id μ₁).prod sobolevLogEquiv_preserving
  have hReal (D : SobolevSubinterval I) :
      (fun p : K × ℝ ↦ u D (e p)) =ᵐ[μ₁.prod volume] fun p ↦ v.val D p.2 * g p.1 := by
    filter_upwards [hδ.quasiMeasurePreserving.ae (hu D)] with p hp
    change u D ((p.1 : G) * τ (sobolevLogEquiv p.2)) =
      v.val D (Real.log ((sobolevLogEquiv p.2).val : ℝ)) * g p.1 at hp
    rwa [sobolevLogEquiv_log, ← hecomp] at hp
  apply modulatedIntervalSobolev_mem_of_compatible m hm I hconn hne s hs
  intro D F
  have hDF := (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := volume)).ae
    (intervalSobolev_family_ae_eq volume id measurable_id _ _ v D F)
  have hprod : (fun p : K × ℝ ↦ v.val D p.2 * g p.1) =ᵐ[μ₁.prod volume]
      fun p ↦ v.val F p.2 * g p.1 :=
    hDF.mono fun p hp ↦ congrArg (· * g p.1) hp
  have hRep := (hReal D).trans (hprod.trans (hReal F).symm)
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hRep] with q hq
  change u D (e (e.symm q)) = u F (e (e.symm q)) at hq
  rwa [e.apply_symm_apply] at hq

private theorem modulatedIntervalSobolev_tensor_coordinate (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K)
    [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1) (a b s : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E) :
    let X := ModulatedIntervalSobolev m hm a b s
    let Y := CompactIntervalSobolev volume id a b s
    ∃ P : X ≃ₗᵢ[ℂ] UniformSpace.Completion (Y ⊗[ℂ] E),
      ∀ (f : Y) (g : Lp ℂ 2 μ₁) (u : X),
        (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          (fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) → P u = ↑(f ⊗ₜ[ℂ] U g) := by
  intro X Y
  obtain ⟨Q,hQ⟩ := sobolevSplit_tensor m hm τ hτ μ₁ hμ₁
    (intervalSobolevDensity a b s) (continuous_intervalSobolevDensity' a b s)
  obtain ⟨F,hF⟩ := exists_completion_isometry (U.lTensor Y)
  refine ⟨Q.trans F, fun f g u hu ↦ ?_⟩
  change F (Q u) = _
  rw [hQ f g u hu, hF]
  rfl

private theorem modulatedIntervalSobolev_tensor_of_unitary (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E) :
    let W := modulatedIntervalSobolevFamily m hm I s
    let V := scalarIntervalSobolevFamily I s
    ∃ P : W ≃L[ℂ] sobolevHilbertTensorFamily V E,
      ∀ (u : W) (v : V) (g : Lp ℂ 2 μ₁),
        (∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          fun p ↦ v.val D (Real.log (p.2.val : ℝ)) * g p.1) →
        ∀ D, (P u).val D = ↑(v.val D ⊗ₜ[ℂ] U g) := by
  intro W V
  classical
  let μ := canonicalModulatedHaar m hm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let X (D : SobolevSubinterval I) := ModulatedIntervalSobolev m hm D.left D.right s
  let Y (D : SobolevSubinterval I) := CompactIntervalSobolev volume id D.left D.right s
  let Z (D : SobolevSubinterval I) := UniformSpace.Completion (Y D ⊗[ℂ] E)
  choose P hP using fun D : SobolevSubinterval I ↦
    modulatedIntervalSobolev_tensor_coordinate m hm τ hτ μ₁ hμ₁ D.left D.right s E U
  let T : (∀ D, X D) ≃L[ℂ] (∀ D, Z D) :=
    ContinuousLinearEquiv.piCongrRight fun D ↦ (P D).toContinuousLinearEquiv
  let A := {w : ∀ D, Z D | ∃ (v : V) (g : E), ∀ D, w D = ↑(v.val D ⊗ₜ[ℂ] g)}
  let S := Submodule.span ℂ (T.symm '' A)
  let H := sobolevHilbertTensorFamily V E
  have hr := (sobolev_log_preserving m hm hτ.surjective).measurable
  have hS : S ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, ⟨v,g,hw⟩,rfl⟩
    let g₀ := U.symm g
    apply modulatedIntervalSobolev_mem_of_tensor_rep m hm τ hτ μ₁ hμ₁ I hconn hne s hs _ v g₀
    intro D
    obtain ⟨u,hu⟩ := modulatedIntervalSobolev_elementary m hm τ hτ μ₁ hμ₁ D.left D.right s (v.val D) g₀
    have h := hP D (v.val D) g₀ u hu
    rw [U.apply_symm_apply, ← hw D] at h
    have hu' : u = (P D).symm (w D) := by rw [← h, LinearIsometryEquiv.symm_apply_apply]
    change (fun p : K × ℝ≥0ˣ ↦ (P D).symm (w D) ((p.1 : G) * τ p.2)) =ᵐ[_] _
    simpa only [← hu'] using hu
  have hlocal := inverse_tensor_span_coord_dense V E P
    (scalarIntervalSobolev_coord_dense I hI hconn hne s hs)
  have hWS : S.topologicalClosure = W := by
    obtain ⟨b,hb⟩ := hne
    let D₀ : SobolevSubinterval I := ⟨b,b,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
    exact intervalSobolev_family_closure_eq μ (logModule m) hr hconn D₀ s _ S hS hlocal
  have hmapS : S.map T.toLinearEquiv.toLinearMap = Submodule.span ℂ A := by
    rw [Submodule.map_span, Set.image_image]
    simp
  have hmap : W.map T.toLinearEquiv.toLinearMap = H := by
    change _ = (Submodule.span ℂ A).topologicalClosure
    rw [← hmapS, ← hWS]
    apply SetLike.coe_injective
    exact T.image_closure (S : Set _)
  let hC := continuousLinearEquiv_of_submodule_image T W H hmap
  refine ⟨hC.choose, fun u v g hu D ↦ ?_⟩
  rw [hC.choose_spec u]
  exact hP D (v.val D) g (u.val D) (hu D)

/-- Paper: Lemma 10.2.2.10(1), p. 570. For every closed base and real nonnegative
degree the split group transform is the compact-family tensor isomorphism with
positive-character Fourier coefficients for Haar probability. -/
theorem modulatedIntervalSobolev_tensor (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) :
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))
    let W := modulatedIntervalSobolevFamily m hm I s
    let V := scalarIntervalSobolevFamily I s
    ∃ P : W ≃L[ℂ] sobolevHilbertTensorFamily V E,
      ∀ (u : W) (v : V) (g : Lp ℂ 2 μ₁),
        (∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          fun p ↦ v.val D (Real.log (p.2.val : ℝ)) * g p.1) →
        ∃ w : E, (∀ ω, w ω = lcaFourier μ₁ g ω⁻¹) ∧
          ∀ D, (P u).val D = ↑(v.val D ⊗ₜ[ℂ] w) := by
  intro E W V
  let hU := sobolev_compact_positive_fourier m hm μ₁ hμ₁
  let U : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E := hU.choose
  let hP := modulatedIntervalSobolev_tensor_of_unitary m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs E U
  exact ⟨hP.choose, fun u v g hu ↦ ⟨U g, hU.choose_spec g, hP.choose_spec u v g hu⟩⟩

/-- The split phase is continuous because the projection onto the compact kernel is continuous. -/
private theorem continuous_sobolevSplitPhase (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    (ω : PontryaginDual K) : Continuous (sobolevSplitPhase m τ hτ ω) := by
  let p (g : G) : K := ⟨g / τ (m g), by
    change m (g / τ (m g)) = 1
    rw [map_div, show m (τ (m g)) = m g from hτ (m g), div_self']⟩
  have hp : Continuous p := (continuous_id.div' (τ.continuous.comp m.continuous)).subtype_mk _
  exact continuous_subtype_val.comp (ω.continuous.comp hp)

/-- Integrating out a probability factor contracts the quadratic norm. -/
private theorem sobolev_probability_fibre {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν] {f : X × Y → ℂ}
    (hf : MemLp f 2 (μ.prod ν)) :
    (∀ᵐ y ∂ν, Integrable (fun x ↦ f (x,y)) μ) ∧
      ∃ h : MemLp (fun y ↦ ∫ x, f (x,y) ∂μ) 2 ν,
        ‖h.toLp _‖ ^ 2 ≤ ∫ p, ‖f p‖ ^ 2 ∂μ.prod ν := by
  have hi := hf.norm.integrable_sq
  have hfibre : ∀ᵐ y ∂ν, MemLp (fun x ↦ f (x,y)) 2 μ := by
    filter_upwards [hi.prod_left_ae, hf.aestronglyMeasurable.prodMk_right] with y hy hy'
    exact (memLp_two_iff_integrable_sq_norm hy').mpr hy
  have hmeas : AEStronglyMeasurable (fun y ↦ ∫ x, f (x,y) ∂μ) ν :=
    hf.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hbound : ∀ᵐ y ∂ν, ‖∫ x, f (x,y) ∂μ‖ ^ 2 ≤ ∫ x, ‖f (x,y)‖ ^ 2 ∂μ := by
    filter_upwards [hfibre] with y hy
    have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun x ↦ ‖f (x,y)‖)
      (g := fun _ ↦ (1 : ℝ)) Real.HolderConjugate.two_two (by simpa using hy.norm) (memLp_const _)
    have hle : ‖∫ x, f (x,y) ∂μ‖ ≤ Real.sqrt (∫ x, ‖f (x,y)‖ ^ 2 ∂μ) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa [Real.sqrt_eq_rpow] using hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsq : Integrable (fun y ↦ ‖∫ x, f (x,y) ∂μ‖ ^ 2) ν :=
    hi.integral_prod_right.mono' (hmeas.norm.pow 2)
      (hbound.mono fun _ h ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h)
  let h := (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq
  refine ⟨hfibre.mono fun _ hy ↦ hy.integrable (by norm_num), h, ?_⟩
  rw [← L2.integral_sq_norm (𝕜 := ℂ), integral_prod_symm _ hi]
  refine integral_mono_ae ((Lp.memLp (h.toLp _)).norm.integrable_sq) hi.integral_prod_right ?_
  filter_upwards [h.coeFn_toLp, hbound] with y hy hy'
  exact congrArg (fun v : ℂ ↦ ‖v‖ ^ 2) hy |>.le.trans hy'

private theorem modulatedIntervalSobolev_extract (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual K) (a b s : ℝ) :
    ∃ P : ModulatedIntervalSobolev m hm a b s →L[ℂ] CompactIntervalSobolev volume id a b s,
      ∀ u, ‖P u‖ ≤ ‖u‖ ∧ (P u : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ ∫ h : K, ((ω h : Circle) : ℂ) * u ((h : G) * τ (sobolevLogEquiv x)) ∂μ₁ := by
  let μ := canonicalModulatedHaar m hm
  let η := intervalSobolevMeasure volume id a b s
  let ν := intervalSobolevMeasure μ (logModule m) a b s
  let E := Lp ℂ 2 ν
  let V := Lp ℂ 2 η
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  let : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_intervalSobolevDensity' a b s)
  obtain ⟨e,hecomp,-,he,hw⟩ := sobolevSplit_log_coordinates m hm τ hτ μ₁ hμ₁
    (intervalSobolevDensity a b s) (continuous_intervalSobolevDensity' a b s)
  let F (u : E) (p : K × ℝ) := (ω p.1 : ℂ) * u (e p)
  have hm' (u : E) : MemLp (fun p ↦ u (e p)) 2 (μ₁.prod η) :=
    (Lp.memLp u).comp_measurePreserving hw
  have hF (u : E) : MemLp (F u) 2 (μ₁.prod η) := by
    refine (hm' u).of_le
      (((continuous_subtype_val.comp ω.continuous).comp continuous_fst).aestronglyMeasurable.mul
        (hm' u).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    simp only [F, norm_mul, Circle.norm_coe, one_mul, le_refl]
  let H (u : E) (x : ℝ) := ∫ h, F u (h,x) ∂μ₁
  have hdiv (u : E) := sobolev_probability_fibre μ₁ η (hF u)
  have hmem (u : E) : MemLp (H u) 2 η := (hdiv u).2.choose
  have hnorm (u : E) : ‖(hmem u).toLp (H u)‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine (hdiv u).2.choose_spec.trans_eq ?_
    simp only [F, norm_mul, Circle.norm_coe, one_mul, ← (L2.integral_sq_norm (𝕜 := ℂ) u)]
    exact hw.integral_comp' (fun g ↦ ‖u g‖ ^ 2)
  have hslice {p : G → Prop} (hp : ∀ᵐ g ∂ν, p g) : ∀ᵐ x ∂η, ∀ᵐ h ∂μ₁, p (e (h,x)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hw.quasiMeasurePreserving.ae hp))
  let L : E →ₗ[ℂ] V :=
    { toFun := fun u ↦ (hmem u).toLp (H u)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(hmem (u+v)).coeFn_toLp, (hmem u).coeFn_toLp, (hmem v).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          hslice (Lp.coeFn_add u v), (hdiv u).1, (hdiv v).1] with x h₁ h₂ h₃ h₄ h₅ hi hj
        rw [h₁,h₄,Pi.add_apply,h₂,h₃]
        change (∫ h, F (u+v) (h,x) ∂μ₁) = _
        rw [← integral_add hi hj]
        exact integral_congr_ae (h₅.mono fun h hh ↦ by
          change (ω h : ℂ) * (u + v) (e (h,x)) =
            (ω h : ℂ) * u (e (h,x)) + (ω h : ℂ) * v (e (h,x))
          rw [hh, Pi.add_apply, mul_add])
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(hmem (c•u)).coeFn_toLp, (hmem u).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _), hslice (Lp.coeFn_smul c u)] with x h₁ h₂ h₃ h₄
        change ((hmem (c•u)).toLp _) x = (c • (hmem u).toLp _) x
        rw [h₁,h₃,Pi.smul_apply,h₂]
        change (∫ h, F (c•u) (h,x) ∂μ₁) = c * ∫ h, F u (h,x) ∂μ₁
        rw [← integral_const_mul]
        exact integral_congr_ae (h₄.mono fun h hh ↦ by
          change (ω h : ℂ) * (c • u) (e (h,x)) = c * ((ω h : ℂ) * u (e (h,x)))
          rw [hh,Pi.smul_apply,smul_eq_mul,mul_left_comm]) }
  let P := L.mkContinuous 1 fun u ↦ by
    change ‖(hmem u).toLp (H u)‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact hnorm u
  refine ⟨P, fun u ↦ ⟨hnorm u, ?_⟩⟩
  apply ((intervalSobolev_base_ac volume id measurable_id a b s).ae_eq (hmem u).coeFn_toLp).trans
  exact ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun h ↦ by simp only [F,hecomp])

/-- Paper: Lemma 10.2.2.10(1), p. 570. For every closed base, extraction of one
character coefficient contracts each compact Hilbert norm. Its right inverse puts
the scalar class in that isotype by multiplication by the inverse character. -/
theorem modulatedIntervalSobolev_tensor_isotype (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (ω : PontryaginDual K) (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) :
    let W := modulatedIntervalSobolevFamily m hm I s
    let V := scalarIntervalSobolevFamily I s
    ∃ (P : W →L[ℂ] V) (j : V →L[ℂ] W), LeftInverse P j ∧
      (∀ u D, ‖(P u).val D‖ ≤ ‖u.val D‖ ∧
        (fun t : ℝ≥0ˣ ↦ (P u).val D (Real.log (t.val : ℝ))) =ᵐ[positiveRealHaar]
          fun t ↦ ∫ h : K, ((ω h : Circle) : ℂ) * u.val D ((h : G) * τ t) ∂μ₁) ∧
      ∀ v D, ((j v).val D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm]
        fun g ↦ sobolevSplitPhase m τ hτ ω⁻¹ g * v.val D (logModule m g) := by
  intro W V
  let μ := canonicalModulatedHaar m hm
  let r := logModule m
  let φ := sobolevSplitPhase m τ hτ ω⁻¹
  have hφ : Continuous φ := continuous_sobolevSplitPhase m τ hτ ω⁻¹
  have hφ₁ (g : G) : ‖φ g‖ = 1 := Circle.norm_coe _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have hr := sobolev_log_preserving m hm hτ.surjective
  choose P hP using fun D : SobolevSubinterval I ↦
    modulatedIntervalSobolev_extract m hm τ hτ μ₁ hμ₁ ω D.left D.right s
  choose Q hQ using fun D : SobolevSubinterval I ↦
    sobolev_character_pull m hm hτ.surjective
      (intervalSobolevDensity D.left D.right s) (continuous_intervalSobolevDensity' D.left D.right s)
      (intervalSobolevDensity_pos D.left D.right s) φ hφ hφ₁
  obtain ⟨e,hecomp,hlog,he,-⟩ := sobolevSplit_log_coordinates m hm τ hτ μ₁ hμ₁
    (fun _ ↦ 1) continuous_const
  have hslice {p : G → Prop} (hp : ∀ᵐ g ∂μ, p g) :
      ∀ᵐ x ∂volume, ∀ᵐ h : K ∂μ₁, p ((h : G) * τ (sobolevLogEquiv x)) := by
    have ht : ∀ᵐ x ∂volume, ∀ᵐ h : K ∂μ₁, p (e (h,x)) :=
      Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (he.quasiMeasurePreserving.ae hp))
    simpa only [Function.comp_def, hecomp] using ht
  let TP := ContinuousLinearMap.pi fun D ↦ (P D).comp ((ContinuousLinearMap.proj D).comp W.subtypeL)
  let TQ := ContinuousLinearMap.pi fun D ↦ (Q D).comp ((ContinuousLinearMap.proj D).comp V.subtypeL)
  have hTP (u : W) : TP u ∈ V := by
    apply scalarIntervalSobolev_mem_of_compatible I hconn hne s hs
    intro D E
    have heq := hslice (intervalSobolev_family_ae_eq μ r hr.measurable _ _ u D E)
    filter_upwards [(hP D (u.val D)).2, (hP E (u.val E)).2, heq] with x hD hE hx
    change P D (u.val D) x = P E (u.val E) x
    rw [hD,hE]
    exact integral_congr_ae (hx.mono fun h hh ↦ congrArg ((ω h : ℂ) * ·) hh)
  have hTQ (v : V) : TQ v ∈ W := by
    apply modulatedIntervalSobolev_mem_of_compatible m hm I hconn hne s hs
    intro D E
    have heq := hr.quasiMeasurePreserving.ae (intervalSobolev_family_ae_eq volume id measurable_id _ _ v D E)
    filter_upwards [hQ D (v.val D), hQ E (v.val E), heq] with g hD hE hg
    exact hD.trans ((congrArg (φ g * ·) hg).trans hE.symm)
  let A := TP.codRestrict V hTP
  let B := TQ.codRestrict W hTQ
  refine ⟨A,B,?_,fun u D ↦ ⟨(hP D (u.val D)).1,?_⟩,fun v D ↦ hQ D (v.val D)⟩
  · intro v
    apply Subtype.ext
    funext D
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
    have hv := hslice (hQ D (v.val D))
    filter_upwards [(hP D (Q D (v.val D))).2, hv] with x hx hq
    change P D (Q D (v.val D)) x = v.val D x
    rw [hx, ← show (∫ _ : K, v.val D x ∂μ₁) = v.val D x by
      simp only [integral_const, measureReal_def,hμ₁,ENNReal.toReal_one,one_smul]]
    apply integral_congr_ae (hq.mono fun h hh ↦ ?_)
    rw [hh]
    change (ω h : ℂ) * (sobolevSplitPhase m τ hτ ω⁻¹ ((h : G) * τ (sobolevLogEquiv x)) *
      v.val D (logModule m ((h : G) * τ (sobolevLogEquiv x)))) = _
    rw [sobolevSplitPhase_apply, ← hecomp (h,x), hlog, ← mul_assoc]
    have h : (ω h : ℂ) * (ω⁻¹ h : ℂ) = 1 := by
      exact congrArg (fun y : Circle ↦ (y : ℂ)) (mul_inv_cancel (ω h))
    rw [h,one_mul]
  · filter_upwards [sobolevLog_ae (hP D (u.val D)).2] with t ht
    change P D (u.val D) (Real.log (t.val : ℝ)) = _
    rw [ht, ← sobolevLogEquiv_symm_apply t, sobolevLogEquiv.apply_symm_apply]

private theorem sobolevHilbertTensorFamily_transport {ι κ : Type*} {V : ι → Type*} {H : κ → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (A : Submodule ℂ (∀ i, V i)) (B : Submodule ℂ (∀ i, H i))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : A ≃L[ℂ] B)
    (P : (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E)) →L[ℂ] (∀ i, UniformSpace.Completion (H i ⊗[ℂ] E)))
    (Q : (∀ i, UniformSpace.Completion (H i ⊗[ℂ] E)) →L[ℂ] (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E)))
    (hP : ∀ (u : A) (w : E), P (fun i ↦ ↑(u.val i ⊗ₜ[ℂ] w)) = fun i ↦ ↑((M u).val i ⊗ₜ[ℂ] w))
    (hQ : ∀ (v : B) (w : E), Q (fun i ↦ ↑(v.val i ⊗ₜ[ℂ] w)) = fun i ↦ ↑((M.symm v).val i ⊗ₜ[ℂ] w)) :
    ∃ S : sobolevHilbertTensorFamily A E ≃L[ℂ] sobolevHilbertTensorFamily B E,
      ∀ (v : A) (w : E) u, (∀ i, u.val i = ↑(v.val i ⊗ₜ[ℂ] w)) →
        ∀ i, (S u).val i = ↑((M v).val i ⊗ₜ[ℂ] w) := by
  let X := sobolevHilbertTensorFamily A E
  let Y := sobolevHilbertTensorFamily B E
  have hPX : X ≤ Y.comap P.toLinearMap := by
    unfold X sobolevHilbertTensorFamily
    refine Submodule.topologicalClosure_minimal _ ?_ ((Submodule.isClosed_topologicalClosure _).preimage P.continuous)
    apply Submodule.span_le.mpr
    rintro x ⟨u,w,hx⟩
    change P x ∈ Y
    rw [show x = (fun i ↦ ↑(u.val i ⊗ₜ[ℂ] w)) from funext hx, hP]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨M u,w,fun _ ↦ rfl⟩)
  have hQY : Y ≤ X.comap Q.toLinearMap := by
    unfold Y sobolevHilbertTensorFamily
    refine Submodule.topologicalClosure_minimal _ ?_ ((Submodule.isClosed_topologicalClosure _).preimage Q.continuous)
    apply Submodule.span_le.mpr
    rintro y ⟨v,w,hy⟩
    change Q y ∈ X
    rw [show y = (fun i ↦ ↑(v.val i ⊗ₜ[ℂ] w)) from funext hy, hQ]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨M.symm v,w,fun _ ↦ rfl⟩)
  let P' := (P.comp X.subtypeL).codRestrict Y fun u ↦ hPX u.property
  let Q' := (Q.comp Y.subtypeL).codRestrict X fun v ↦ hQY v.property
  have hQP : X ≤ (Q.comp P - ContinuousLinearMap.id ℂ _).ker := by
    unfold X sobolevHilbertTensorFamily
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    apply Submodule.span_le.mpr
    rintro x ⟨u,w,hx⟩
    change Q (P x) - x = 0
    rw [show x = (fun i ↦ ↑(u.val i ⊗ₜ[ℂ] w)) from funext hx, hP, hQ, M.symm_apply_apply, sub_self]
  have hPQ : Y ≤ (P.comp Q - ContinuousLinearMap.id ℂ _).ker := by
    unfold Y sobolevHilbertTensorFamily
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    apply Submodule.span_le.mpr
    rintro y ⟨v,w,hy⟩
    change P (Q y) - y = 0
    rw [show y = (fun i ↦ ↑(v.val i ⊗ₜ[ℂ] w)) from funext hy, hQ, hP, M.apply_symm_apply, sub_self]
  let S := ContinuousLinearEquiv.equivOfInverse P' Q'
    (fun u ↦ Subtype.ext (sub_eq_zero.mp (hQP u.property)))
    (fun v ↦ Subtype.ext (sub_eq_zero.mp (hPQ v.property)))
  refine ⟨S, fun v w u hu i ↦ ?_⟩
  change P u.val i = _
  exact congrFun ((congrArg P (funext hu)).trans (hP v w)) i

private theorem intervalSobolev_detwist_half (a b s d : ℝ) (U : Set ℝ) (hU : MeasurableSet U)
    (hmax : ∀ x ∈ U, max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) = Real.exp (2 * d * x)) :
    ∃ L : CompactIntervalSobolev volume id 0 0 s →L[ℂ] CompactIntervalSobolev volume id a b s,
      ∀ f, (L f : ℝ → ℂ) =ᵐ[volume] U.indicator (fun x ↦ (Real.exp (-(d*x)) : ℂ) * f x) := by
  let w := U.indicator (fun x : ℝ ↦ (Real.exp (-(d*x)) : ℂ))
  have hw : Measurable w := (by fun_prop : Measurable (fun x : ℝ ↦ (Real.exp (-(d*x)) : ℂ))).indicator hU
  obtain ⟨L,hL⟩ := weightedL2_multiply volume (continuous_intervalSobolevDensity' 0 0 s).measurable
    (continuous_intervalSobolevDensity' a b s).measurable (intervalSobolevDensity_pos 0 0 s)
    (intervalSobolevDensity_pos a b s) w hw (fun x ↦ by
      by_cases hx : x ∈ U
      · simp only [w, indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
          intervalSobolevDensity, hmax x hx, mul_zero, zero_mul, Real.exp_zero, max_self, one_mul, Nat.cast_ofNat]
        rw [← mul_assoc, ← Real.exp_add, show 2 * -(d*x) + 2*d*x = 0 by ring, Real.exp_zero, one_mul]
      · simp only [w,indicator_of_notMem hx,norm_zero,zero_pow two_ne_zero,zero_mul]
        exact (intervalSobolevDensity_pos _ _ _ _).le)
  refine ⟨L, fun f ↦ (hL f).2.mono fun x hx ↦ ?_⟩
  change L f x = f x * U.indicator (fun t : ℝ ↦ (Real.exp (-(d * t)) : ℂ)) x at hx
  by_cases h : x ∈ U
  · rw [indicator_of_mem h] at hx ⊢
    exact hx.trans (mul_comm _ _)
  · rw [indicator_of_notMem h, mul_zero] at hx
    rwa [indicator_of_notMem h]

private theorem intervalSobolev_detwist_endpoints (a b s : ℝ) (hab : a ≤ b) :
    let Y := CompactIntervalSobolev volume id a b s
    let Z := CompactIntervalSobolev volume id 0 0 s
    ∃ (L : Z →L[ℂ] Y) (R : Z →L[ℂ] Y), ∀ (f : Y) (v w : Z),
      (v : ℝ → ℂ) =ᵐ[volume] (fun x ↦ (Real.exp (a * x) : ℂ) * f x) →
      (w : ℝ → ℂ) =ᵐ[volume] (fun x ↦ (Real.exp (b * x) : ℂ) * f x) →
      L v + R w = f := by
  intro Y Z
  obtain ⟨L,hL⟩ := intervalSobolev_detwist_half a b s a (Iio 0) measurableSet_Iio
    (fun x hx ↦ max_eq_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) (le_of_lt hx))))
  obtain ⟨R,hR⟩ := intervalSobolev_detwist_half a b s b (Ici 0) measurableSet_Ici
    (fun x hx ↦ max_eq_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)))
  refine ⟨L,R,fun f v w hv hw ↦ Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)⟩
  filter_upwards [hL v, hR w, hv, hw,
    (intervalSobolev_base_ac volume id measurable_id a b s).ae_eq (Lp.coeFn_add (L v) (R w))]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.add_apply,h₁,h₂]
  by_cases hx : x < 0
  · rw [indicator_of_mem (show x ∈ Iio 0 from hx), indicator_of_notMem (show x ∉ Ici 0 from hx.not_ge),
      add_zero,h₃,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  · rw [indicator_of_notMem (show x ∉ Iio 0 from hx), indicator_of_mem (show x ∈ Ici 0 from le_of_not_gt hx),
      zero_add,h₄,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

section

/-- The line twists extend to completed tensors. -/
private theorem intervalSobolev_mellin_tensor_forward_on {I : Set ℝ} (s : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : Submodule ℂ (∀ D : SobolevSubinterval I, CompactIntervalSobolev volume id D.left D.right s))
    (H : Submodule ℂ (I → CompactIntervalSobolev volume id 0 0 s))
    (M : V ≃L[ℂ] H)
    (hM : ∀ u (σ : I) (D : SobolevSubinterval I),
      ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x) :
    let Y (D : SobolevSubinterval I) := CompactIntervalSobolev volume id D.left D.right s
    let Z := CompactIntervalSobolev volume id 0 0 s
    ∃ A : (∀ D, UniformSpace.Completion (Y D ⊗[ℂ] E)) →L[ℂ] (I → UniformSpace.Completion (Z ⊗[ℂ] E)),
      ∀ (v : V) (w : E), A (fun D ↦ ↑(v.val D ⊗ₜ[ℂ] w)) =
        fun σ ↦ ↑((M v).val σ ⊗ₜ[ℂ] w) := by
  intro Y Z
  let Dσ (σ : I) : SobolevSubinterval I :=
    ⟨σ,σ,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = σ.val).symm ▸ σ.property⟩
  choose P hP using fun σ : I ↦ intervalSobolev_line_twist σ σ s σ ⟨le_rfl,le_rfl⟩
  let A : (∀ D, UniformSpace.Completion (Y D ⊗[ℂ] E)) →L[ℂ]
      (I → UniformSpace.Completion (Z ⊗[ℂ] E)) :=
    ContinuousLinearMap.pi fun σ ↦ ((P σ).rTensor E).completion.comp (ContinuousLinearMap.proj (Dσ σ))
  refine ⟨A,fun v w ↦ ?_⟩
  funext σ
  have he : P σ (v.val (Dσ σ)) = (M v).val σ :=
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hP σ _).trans (hM v σ (Dσ σ)).symm))
  change ((P σ).rTensor E).completion ↑(v.val (Dσ σ) ⊗ₜ[ℂ] w) = _
  rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.rTensor_tmul, he]

end

private theorem intervalSobolev_mellin_tensor_forward {I : Set ℝ} (s : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : scalarIntervalSobolevFamily I s ≃L[ℂ] hardySobolevIntervalTraces I s)
    (hM : ∀ u (σ : I) (D : SobolevSubinterval I),
      ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x) :
    let Y (D : SobolevSubinterval I) := CompactIntervalSobolev volume id D.left D.right s
    let Z := CompactIntervalSobolev volume id 0 0 s
    ∃ A : (∀ D, UniformSpace.Completion (Y D ⊗[ℂ] E)) →L[ℂ] (I → UniformSpace.Completion (Z ⊗[ℂ] E)),
      ∀ (v : scalarIntervalSobolevFamily I s) (w : E), A (fun D ↦ ↑(v.val D ⊗ₜ[ℂ] w)) =
        fun σ ↦ ↑((M v).val σ ⊗ₜ[ℂ] w) :=
  intervalSobolev_mellin_tensor_forward_on s E (scalarIntervalSobolevFamily I s) (hardySobolevIntervalTraces I s) M hM

section

/-- The endpoint untwists extend to completed tensors. -/
private theorem intervalSobolev_mellin_tensor_backward_on {I : Set ℝ} (s : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : Submodule ℂ (∀ D : SobolevSubinterval I, CompactIntervalSobolev volume id D.left D.right s))
    (H : Submodule ℂ (I → CompactIntervalSobolev volume id 0 0 s))
    (M : V ≃L[ℂ] H)
    (hM : ∀ u (σ : I) (D : SobolevSubinterval I),
      ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x) :
    let Y (D : SobolevSubinterval I) := CompactIntervalSobolev volume id D.left D.right s
    let Z := CompactIntervalSobolev volume id 0 0 s
    ∃ B : (I → UniformSpace.Completion (Z ⊗[ℂ] E)) →L[ℂ] (∀ D, UniformSpace.Completion (Y D ⊗[ℂ] E)),
      ∀ (u : H) (w : E),
        B (fun σ ↦ ↑(u.val σ ⊗ₜ[ℂ] w)) = fun D ↦ ↑((M.symm u).val D ⊗ₜ[ℂ] w) := by
  intro Y Z
  let a (D : SobolevSubinterval I) : I := ⟨D.left,D.subset (left_mem_Icc.mpr D.ordered)⟩
  let b (D : SobolevSubinterval I) : I := ⟨D.right,D.subset (right_mem_Icc.mpr D.ordered)⟩
  choose L R h using fun D : SobolevSubinterval I ↦
    intervalSobolev_detwist_endpoints D.left D.right s D.ordered
  let B : (I → UniformSpace.Completion (Z ⊗[ℂ] E)) →L[ℂ]
      (∀ D, UniformSpace.Completion (Y D ⊗[ℂ] E)) :=
    ContinuousLinearMap.pi fun D ↦ ((L D).rTensor E).completion.comp (ContinuousLinearMap.proj (a D)) +
      ((R D).rTensor E).completion.comp (ContinuousLinearMap.proj (b D))
  refine ⟨B,fun u w ↦ ?_⟩
  funext D
  let v := M.symm u
  have htwist (σ : I) : (u.val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * v.val D x := by
    simpa only [v,M.apply_symm_apply] using hM v σ D
  have he := h D (v.val D) (u.val (a D)) (u.val (b D)) (htwist (a D)) (htwist (b D))
  change ((L D).rTensor E).completion ↑(u.val (a D) ⊗ₜ[ℂ] w) +
    ((R D).rTensor E).completion ↑(u.val (b D) ⊗ₜ[ℂ] w) = _
  rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
    ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.rTensor_tmul, ← UniformSpace.Completion.coe_add,
    ← TensorProduct.add_tmul, he]

end

private theorem intervalSobolev_mellin_tensor_backward {I : Set ℝ} (s : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : scalarIntervalSobolevFamily I s ≃L[ℂ] hardySobolevIntervalTraces I s)
    (hM : ∀ u (σ : I) (D : SobolevSubinterval I),
      ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x) :
    let Y (D : SobolevSubinterval I) := CompactIntervalSobolev volume id D.left D.right s
    let Z := CompactIntervalSobolev volume id 0 0 s
    ∃ B : (I → UniformSpace.Completion (Z ⊗[ℂ] E)) →L[ℂ] (∀ D, UniformSpace.Completion (Y D ⊗[ℂ] E)),
      ∀ (u : hardySobolevIntervalTraces I s) (w : E),
        B (fun σ ↦ ↑(u.val σ ⊗ₜ[ℂ] w)) = fun D ↦ ↑((M.symm u).val D ⊗ₜ[ℂ] w) :=
  intervalSobolev_mellin_tensor_backward_on s E (scalarIntervalSobolevFamily I s) (hardySobolevIntervalTraces I s) M hM

private theorem intervalSobolev_mellin_tensor (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    let V := scalarIntervalSobolevFamily I s
    let H := hardySobolevIntervalTraces I s
    ∃ (M : V ≃L[ℂ] H) (T : sobolevHilbertTensorFamily V E ≃L[ℂ] sobolevHilbertTensorFamily H E),
      (∀ u (σ : I) (D : SobolevSubinterval I),
        ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x) ∧
      ∀ v (w : E) u, (∀ D, u.val D = ↑(v.val D ⊗ₜ[ℂ] w)) →
        ∀ σ, (T u).val σ = ↑((M v).val σ ⊗ₜ[ℂ] w) := by
  intro V H
  let D := scalarIntervalSobolev_mellin_twist I hI hconn hne s hs
  let M := D.choose
  have hM := D.choose_spec
  let A := intervalSobolev_mellin_tensor_forward s E M hM
  let B := intervalSobolev_mellin_tensor_backward s E M hM
  let T := sobolevHilbertTensorFamily_transport V H E M A.choose B.choose A.choose_spec B.choose_spec
  exact ⟨M, T.choose, hM, T.choose_spec⟩

private theorem scalarIntervalSobolev_mellin_test_trace (I J : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J)
    (M : scalarIntervalSobolevFamily I s ≃L[ℂ] hardySobolevIntervalTraces I s)
    (hM : ∀ u (σ : I) (D : SobolevSubinterval I),
      ((M u).val σ : ℝ → ℂ) =ᵐ[volume] fun x ↦ (Real.exp (σ * x) : ℂ) * u.val D x)
    (f : PositiveRealExponentialDecay J) (u : scalarIntervalSobolevFamily I s)
    (hu : ∀ D, (u.val D : ℝ → ℂ) =ᵐ[volume] f.val) (σ : I) :
    ((M u).val σ : ℝ → ℂ) =ᵐ[volume]
      hardySobolevInverseTrace ⟨σ.val, hIJ σ.property⟩
        (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f) := by
  let D : SobolevSubinterval I := ⟨σ, σ, le_rfl, fun x hx ↦
    (le_antisymm hx.2 hx.1 : x = σ.val).symm ▸ σ.property⟩
  obtain ⟨L, hL⟩ := scalarIntervalSobolev_mellin_endpoints I J hI hconn hne s hs hJ hJconn hIJ
  have hrep := (hM u σ D).trans ((hu D).mono fun x hx ↦ congrArg ((Real.exp (σ * x) : ℂ) * ·) hx)
  exact hrep.trans ((hL f u hu σ).2.symm.trans (hL f u hu σ).1)

private theorem modulatedIntervalSobolev_mellin_of_unitary (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E) :
    let W := modulatedIntervalSobolevFamily m hm I s
    let H := hardySobolevIntervalTraces I s
    ∃ M : W ≃L[ℂ] sobolevHilbertTensorFamily H E,
      ∀ (J : Set ℝ) (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J)
        (u : W) (f : PositiveRealExponentialDecay J) (g : Lp ℂ 2 μ₁),
        (∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          fun p ↦ f.val (Real.log (p.2.val : ℝ)) * g p.1) →
        ∃ v : H, (∀ σ : I, (v.val σ : ℝ → ℂ) =ᵐ[volume]
          hardySobolevInverseTrace ⟨σ.val, hIJ σ.property⟩
            (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f)) ∧
          ∀ σ, (M u).val σ = ↑(v.val σ ⊗ₜ[ℂ] U g) := by
  intro W H
  let V := scalarIntervalSobolevFamily I s
  let hGroup := modulatedIntervalSobolev_tensor_of_unitary m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs E U
  let P := hGroup.choose
  have hP := hGroup.choose_spec
  let hScalar := intervalSobolev_mellin_tensor I hI hconn hne s hs E
  let S := hScalar.choose
  let T := hScalar.choose_spec.choose
  have hS := hScalar.choose_spec.choose_spec.1
  have hT := hScalar.choose_spec.choose_spec.2
  refine ⟨P.trans T, fun J hJ hJconn hIJ u f g hu ↦ ?_⟩
  obtain ⟨j,-,-,hj⟩ := scalarIntervalSobolev_dense I J hI hconn hne s hs hJ hJconn hIJ
  have hu' (D : SobolevSubinterval I) :
      (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        fun p ↦ (j f).val D (Real.log (p.2.val : ℝ)) * g p.1 :=
    (hu D).trans <|
      ((Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae (sobolevLog_ae (hj f D))).mono
        (fun p hp ↦ congrArg (· * g p.1) hp.symm)
  exact ⟨S (j f), scalarIntervalSobolev_mellin_test_trace I J hI hconn hne s hs hJ hJconn hIJ S hS f (j f) (hj f),
    hT (j f) (U g) (P u) (hP u (j f) g hu')⟩

/-- Paper: Lemma 10.2.2.10(1), p. 570. In every real order the Mellin extension
takes elementary tests from every containing open interval to their inverse traces
tensored with the positive-character coefficients, as in Theorem 10.2.2.13(2). -/
theorem modulatedIntervalSobolev_mellin_endpoints (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) :
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))
    let W := modulatedIntervalSobolevFamily m hm I s
    let H := hardySobolevIntervalTraces I s
    ∃ M : W ≃L[ℂ] sobolevHilbertTensorFamily H E,
      ∀ (J : Set ℝ) (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J)
        (u : W) (f : PositiveRealExponentialDecay J) (g : Lp ℂ 2 μ₁),
        (∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          fun p ↦ f.val (Real.log (p.2.val : ℝ)) * g p.1) →
        ∃ (v : H) (w : E), (∀ σ : I, (v.val σ : ℝ → ℂ) =ᵐ[volume]
          hardySobolevInverseTrace ⟨σ.val, hIJ σ.property⟩
            (positiveRealFourierMellin J hJ hJconn (hne.mono hIJ) f)) ∧
          (∀ ω, w ω = lcaFourier μ₁ g ω⁻¹) ∧ ∀ σ, (M u).val σ = ↑(v.val σ ⊗ₜ[ℂ] w) := by
  intro E W H
  let hU := sobolev_compact_positive_fourier m hm μ₁ hμ₁
  let U : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E := hU.choose
  let hM := modulatedIntervalSobolev_mellin_of_unitary m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs E U
  refine ⟨hM.choose, fun J hJ hJconn hIJ u f g hu ↦ ?_⟩
  let h := hM.choose_spec J hJ hJconn hIJ u f g hu
  exact ⟨h.choose, U g, h.choose_spec.1, hU.choose_spec g, h.choose_spec.2⟩

/-- The ordinary compact Fourier transform after pullback, before inversion of the
character in Lemma 10.2.2.10. -/
private theorem modulatedIntervalSobolev_tensor_fourier (τ : ℝ≥0ˣ →ₜ* G) (_hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (_hμ₁ : μ₁ univ = 1)
    (ν₁ : Measure (PontryaginDual K)) (hν₁ : IsLCAPlancherelMeasure μ₁ ν₁)
    (a b : ℝ) (hab : a ≤ b) (s : ℝ) (hs : 0 ≤ s) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
    let U := Classical.choose (lcaFourier_unitary μ₁ ν₁ hν₁).exists
    let E := ModulatedIntervalSobolev m hm a b s
    let E₀ := CompactIntervalSobolev volume id a b s
    ∃ P : E ≃ₗᵢ[ℂ] UniformSpace.Completion (E₀ ⊗[ℂ] Lp ℂ 2 ν₁),
      ∀ (f : E₀) (g : Lp ℂ 2 μ₁) (u : E),
        (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          (fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) →
        P u = ↑(f ⊗ₜ[ℂ] U g) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  intro U E E₀
  obtain ⟨P, hP⟩ := sobolevSplit_tensor m hm τ _hτ μ₁ _hμ₁ _
    (continuous_intervalSobolevDensity' a b s)
  obtain ⟨Q, hQ⟩ := exists_completion_isometry (U.lTensor E₀)
  refine ⟨P.trans Q, fun f g u h ↦ ?_⟩
  change Q (P u) = _
  rw [hP f g u h, hQ]
  rfl

/-- Paper: Lemma 10.2.2.10(1), p. 570. The compact-base tensor isometry uses the
Fourier transform at the inverse character. -/
theorem modulatedIntervalSobolev_tensor_compact (τ : ℝ≥0ˣ →ₜ* G) (_hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (_hμ₁ : μ₁ univ = 1)
    (ν₁ : Measure (PontryaginDual K)) (hν₁ : IsLCAPlancherelMeasure μ₁ ν₁)
    (a b : ℝ) (hab : a ≤ b) (s : ℝ) (hs : 0 ≤ s) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
    letI : BorelSpace (PontryaginDual K) := ⟨rfl⟩
    letI : ν₁.IsHaarMeasure := hν₁.1
    letI : ν₁.Regular := hν₁.2.1
    let U := Classical.choose (lcaFourier_unitary μ₁ ν₁ hν₁).exists
    let invert := Lp.compMeasurePreserving (E := ℂ) (p := 2) Inv.inv
      (Measure.measurePreserving_inv ν₁)
    let E := ModulatedIntervalSobolev m hm a b s
    let E₀ := CompactIntervalSobolev volume id a b s
    ∃ P : E ≃ₗᵢ[ℂ] UniformSpace.Completion (E₀ ⊗[ℂ] Lp ℂ 2 ν₁),
      ∀ (f : E₀) (g : Lp ℂ 2 μ₁) (u : E),
        (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          (fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) →
        P u = ↑(f ⊗ₜ[ℂ] invert (U g)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace (PontryaginDual K) := ⟨rfl⟩
  let : ν₁.IsHaarMeasure := hν₁.1
  let : ν₁.Regular := hν₁.2.1
  intro U invert E E₀
  obtain ⟨P, hP⟩ := modulatedIntervalSobolev_tensor_fourier m hm τ _hτ μ₁ _hμ₁ ν₁ hν₁ a b hab s hs
  let invL : Lp ℂ 2 ν₁ →ₗᵢ[ℂ] Lp ℂ 2 ν₁ :=
    Lp.compMeasurePreservingₗᵢ ℂ Inv.inv (Measure.measurePreserving_inv ν₁)
  have hinv (w : Lp ℂ 2 ν₁) : invL (invL w) = w := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ w) = w
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [inv_comp_inv] using Lp.compMeasurePreserving_id_apply w
  let V := LinearIsometryEquiv.ofSurjective invL fun w ↦ ⟨invL w, hinv w⟩
  obtain ⟨Q, hQ⟩ := exists_completion_isometry (V.lTensor E₀)
  refine ⟨P.trans Q, fun f g u h ↦ ?_⟩
  change Q (P u) = _
  rw [hP f g u h, hQ]
  rfl

open UniformSpace in
private theorem exists_completion_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) :
    ∃ P : Completion E ≃L[ℂ] Completion F, ∀ x : E, P ↑x = ↑(e x) := by
  let i : E →ₗ[ℂ] Completion E := Completion.toComplL.toLinearMap
  let j : F →ₗ[ℂ] Completion F := Completion.toComplL.toLinearMap
  have h₁ (x : E) : ‖j (e x)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖i x‖ := by
    change ‖(↑(e x) : Completion F)‖ ≤ _ * ‖(↑x : Completion E)‖
    rw [Completion.norm_coe, Completion.norm_coe]
    exact e.toContinuousLinearMap.le_opNorm x
  have h₂ (x : F) : ‖i (e.symm x)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖j x‖ := by
    change ‖(↑(e.symm x) : Completion E)‖ ≤ _ * ‖(↑x : Completion F)‖
    rw [Completion.norm_coe, Completion.norm_coe]
    exact e.symm.toContinuousLinearMap.le_opNorm x
  exact ⟨e.toLinearEquiv.extend i j Completion.denseRange_coe ⟨_, h₁⟩ Completion.denseRange_coe ⟨_, h₂⟩,
    e.toLinearEquiv.extend_eq i j Completion.denseRange_coe ⟨_, h₁⟩ Completion.denseRange_coe ⟨_, h₂⟩⟩

/-- Paper: Lemma 10.2.2.10(1), p. 570. For compact bases and even degrees,
the scalar Mellin transform on split elementary tensors acts by vertical derivative
traces and the Fourier transform acts on the kernel factor.
Deviation: Use the two endpoint traces of Lemma 10.2.2.2(2) and the Hilbert norm
which sums their squared norms. The compact Fourier transform follows the positive
character convention of (10.2.1.25), so the character in `lcaFourier` is inverted. -/
theorem modulatedIntervalSobolev_mellin_compact_derivatives (τ : ℝ≥0ˣ →ₜ* G) (_hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (_hμ₁ : μ₁ univ = 1)
    (ν₁ : Measure (PontryaginDual K)) (_hν₁ : IsLCAPlancherelMeasure μ₁ ν₁)
    (a b : ℝ) (_hab : a ≤ b) (N : ℕ) :
    let E := ModulatedIntervalSobolev m hm a b (2 * (N : ℝ))
    let σ : Bool → ℝ := fun i ↦ if i then b else a
    let H := hardySobolevTraceClosure σ N volume
    ∃ M : E ≃L[ℂ] UniformSpace.Completion (H ⊗[ℂ] Lp ℂ 2 ν₁),
      ∀ (f : PositiveRealExponentialDecay univ) (g : Lp ℂ 2 μ₁) (u : E),
        Integrable (g : K → ℂ) μ₁ →
        (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          (fun p ↦ f.val (Real.log (p.2.val : ℝ)) * g p.1) →
        ∃ (v : H) (w : Lp ℂ 2 ν₁),
          (∀ i (k : Fin (N + 1)), (v.val i k : ℝ → ℂ) =ᵐ[volume]
            fun y ↦ (Real.sqrt (N.choose k) : ℂ) * iteratedDeriv (k : ℕ) (mellin (fun t ↦ f.val (Real.log t)))
              (verticalPoint (σ i) y)) ∧
          (w : PontryaginDual K → ℂ) =ᵐ[ν₁] (fun χ ↦ lcaFourier μ₁ g χ⁻¹) ∧
          M u = ↑(v ⊗ₜ[ℂ] w) := by
  intro E σ H
  let : InnerProductSpace ℂ H := Submodule.innerProductSpace H
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : BorelSpace (PontryaginDual K) := ⟨rfl⟩
  let : ν₁.IsHaarMeasure := _hν₁.1
  let : ν₁.Regular := _hν₁.2.1
  let U := Classical.choose (lcaFourier_unitary μ₁ ν₁ _hν₁).exists
  let invert := Lp.compMeasurePreserving (E := ℂ) (p := 2) Inv.inv (Measure.measurePreserving_inv ν₁)
  have hPex := modulatedIntervalSobolev_tensor_compact m hm τ _hτ μ₁ _hμ₁ ν₁ _hν₁ a b _hab (2 * (N : ℝ)) (by positivity)
  let P := hPex.choose
  have hP := hPex.choose_spec
  have hSex := scalarIntervalSobolev_mellin_compact_derivatives a b _hab N univ isOpen_univ ordConnected_univ (subset_univ _)
  let S := hSex.choose
  have hS := hSex.choose_spec
  have hjex := scalarIntervalSobolev_dense_prev a b (2 * (N : ℝ)) _hab (by positivity)
    univ isOpen_univ ordConnected_univ (subset_univ _)
  let j := hjex.choose
  have hj := hjex.choose_spec.2.2
  have hQex := exists_completion_equiv (TensorProduct.congrL S (ContinuousLinearEquiv.refl ℂ (Lp ℂ 2 ν₁)))
  let Q := hQex.choose
  have hQ := hQex.choose_spec
  refine ⟨P.toContinuousLinearEquiv.trans Q, fun f g u hg hu ↦
    ⟨S (j f), invert (U g), hS f (j f) (hj f), ?_, ?_⟩⟩
  · have hUg : (U g : PontryaginDual K → ℂ) =ᵐ[ν₁] lcaFourier μ₁ g := by
      simpa only [Lp.toLp_coeFn] using
        (Classical.choose_spec (lcaFourier_unitary μ₁ ν₁ _hν₁).exists) g hg (Lp.memLp g)
    exact (Lp.coeFn_compMeasurePreserving (U g) (Measure.measurePreserving_inv ν₁)).trans
      ((Measure.measurePreserving_inv ν₁).quasiMeasurePreserving.ae hUg)
  · change Q (P u) = _
    refine (congrArg Q (hP (j f) g u ?_)).trans (hQ _)
    filter_upwards [hu, (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae
          (sobolevLog_ae (hj f))] with p hp hf
    change (j f) (Real.log (p.2.val : ℝ)) = f.val _ at hf
    simpa only [hf] using hp

/-- Paper: Lemma 10.2.2.10(2), p. 570. For a compact base the norm of a completed
element is the square root of the integral with the maximum endpoint weight.
Deviation: The formula holds for the L² representative in the completed space. -/
theorem modulatedIntervalSobolev_norm (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s)
    (f : ModulatedIntervalSobolev m hm a b s) :
    let μ := canonicalModulatedHaar m hm
    let integrand := fun g ↦ ‖f g‖ ^ 2 * intervalSobolevDensity a b s (logModule m g)
    Integrable integrand μ ∧ ‖f‖ = Real.sqrt (∫ g, integrand g ∂μ) ∧
      intervalSobolevENorm μ (logModule m) (Icc a b) s (⇑f) = ENNReal.ofReal ‖f‖ := by
  intro μ integrand
  have hDpos : ∀ x : ℝ, 0 < intervalSobolevDensity a b s x := fun x ↦
    mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  -- Shrinking the endpoints inside `[a, b]` only lowers the density.
  have hmono : ∀ a' ∈ Icc a b, ∀ b' ∈ Icc a b, ∀ x : ℝ,
      intervalSobolevDensity a' b' s x ≤ intervalSobolevDensity a b s x := by
    intro a' ha' b' hb' x
    have key : ∀ c ∈ Icc a b,
        Real.exp (2 * c * x) ≤ max (Real.exp (2 * a * x)) (Real.exp (2 * b * x)) := by
      intro c hc
      rcases le_total 0 x with hx | hx
      · exact le_max_of_le_right (Real.exp_le_exp.2 (by nlinarith [hc.2]))
      · exact le_max_of_le_left (Real.exp_le_exp.2 (by nlinarith [hc.1]))
    exact mul_le_mul_of_nonneg_right (max_le (key a' ha') (key b' hb')) (by positivity)
  have hcont : Continuous fun g : G ↦ ((m g).val : ℝ) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)
  have hDmeas : Measurable fun g : G ↦ intervalSobolevDensity a b s (logModule m g) := by
    have hlog : Measurable (logModule m) := Real.measurable_log.comp hcont.measurable
    unfold intervalSobolevDensity
    fun_prop
  have hρ : AEMeasurable (fun g ↦ (intervalSobolevDensity a b s (logModule m g)).toNNReal) μ :=
    hDmeas.real_toNNReal.aemeasurable
  have hf2 : Integrable (fun g ↦ ‖f g‖ ^ 2)
      (μ.withDensity fun g ↦
        ((intervalSobolevDensity a b s (logModule m g)).toNNReal : ℝ≥0∞)) := by
    have h := (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  have hsmul : ∀ g, (intervalSobolevDensity a b s (logModule m g)).toNNReal • ‖f g‖ ^ 2 =
      integrand g := fun g ↦ by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hDpos _).le, mul_comm]
  have hint : ∫ g, integrand g ∂μ = ∫ g, ‖f g‖ ^ 2
      ∂μ.withDensity fun g ↦
        ((intervalSobolevDensity a b s (logModule m g)).toNNReal : ℝ≥0∞) := by
    rw [integral_withDensity_eq_integral_smul₀ hρ]
    exact integral_congr_ae (Eventually.of_forall fun g ↦ (hsmul g).symm)
  refine ⟨?_, ?_, ?_⟩
  · exact ((integrable_withDensity_iff_integrable_smul₀ hρ).1 hf2).congr
      (Eventually.of_forall hsmul)
  · rw [hint, Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero
      ENNReal.ofNat_ne_top (Lp.memLp f), ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rfl
  · have hE : intervalSobolevENorm μ (logModule m) (Icc a b) s (⇑f) =
        eLpNorm f 2 (μ.withDensity fun g ↦
          ENNReal.ofReal (intervalSobolevDensity a b s (logModule m g))) := by
      unfold intervalSobolevENorm
      refine le_antisymm (iSup₂_le fun a' b' ↦ eLpNorm_mono_measure _ (withDensity_mono
        (Eventually.of_forall fun g ↦ ENNReal.ofReal_le_ofReal (hmono _ a'.2 _ b'.2 _)))) ?_
      exact le_iSup₂_of_le (⟨a, left_mem_Icc.2 _hab⟩ : Icc a b) ⟨b, right_mem_Icc.2 _hab⟩ le_rfl
    rw [hE, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
    rfl

/-- Paper: Lemma 10.2.2.10(3), p. 570. On this half-line the intervals with
moving endpoint a+n generate the group Sobolev topology. -/
theorem modulatedIntervalSobolev_enorm_Ici (a s : ℝ) (hs : 0 ≤ s) :
    let K' : ℕ → SobolevSubinterval (Ici a) := fun n ↦
      ⟨a, a + n, by simp, fun _ hx ↦ hx.1⟩
    Topology.IsInducing (fun u : modulatedIntervalSobolevFamily m hm (Ici a) s ↦ fun n ↦ u.val (K' n)) := by
  intro K'
  apply intervalSobolevFamily_cofinal (canonicalModulatedHaar m hm) (logModule m)
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log)
    (Ici a) s _ K'
  intro L
  obtain ⟨n, hn⟩ := exists_nat_ge (L.right - a)
  exact ⟨n, L.subset (left_mem_Icc.mpr L.ordered), by
    change L.right ≤ a + ↑n
    linarith⟩

/-- Paper: Lemma 10.2.2.10(3), p. 570. On this half-line the intervals with
moving endpoint b−n generate the group Sobolev topology. -/
theorem modulatedIntervalSobolev_enorm_Iic (b s : ℝ) (hs : 0 ≤ s) :
    let K' : ℕ → SobolevSubinterval (Iic b) := fun n ↦
      ⟨b - n, b, by simp, fun _ hx ↦ hx.2⟩
    Topology.IsInducing (fun u : modulatedIntervalSobolevFamily m hm (Iic b) s ↦ fun n ↦ u.val (K' n)) := by
  intro K'
  apply intervalSobolevFamily_cofinal (canonicalModulatedHaar m hm) (logModule m)
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log)
    (Iic b) s _ K'
  intro L
  obtain ⟨n, hn⟩ := exists_nat_ge (b - L.left)
  exact ⟨n, by change b - ↑n ≤ L.left; linarith, L.subset (right_mem_Icc.mpr L.ordered)⟩


/-- Paper: Proposition 10.2.2.11, p. 571. The weighted space pairs with the
reciprocal-density space via the unweighted integral and represents its strong dual. -/
theorem modulatedIntervalSobolev_dual (_hm : IsModulation m)
    (μ : Measure G) [μ.IsHaarMeasure] (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s) :
    ∃! T : StrongDual ℂ (CompactIntervalSobolev μ (logModule m) a b s) ≃ₗᵢ[ℂ]
        CompactIntervalSobolev μ (logModule m) a b s true,
      ∀ Λ f, Integrable (fun g ↦ f g * T Λ g) μ ∧
        Λ f = ∫ g, f g * T Λ g ∂μ := by
  have hlog : Measurable (fun g ↦ Real.log ((m g).val : ℝ)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable.log
  have hρ := (continuous_intervalSobolevDensity' a b s).measurable.comp hlog
  exact weightedL2_dual μ hρ hρ.inv (fun g ↦ intervalSobolevDensity_pos a b s _)
    (fun g ↦ inv_pos.mpr (intervalSobolevDensity_pos a b s _))
    (fun g ↦ mul_inv_cancel₀ (intervalSobolevDensity_pos a b s _).ne')

include hm in
/-- Paper: Proposition 10.2.2.11, p. 571. Reflected group tests are dense in the
reciprocal-weight space for the Haar measure used in the dual pairing. -/
theorem modulatedIntervalSobolev_dual_dense (hms : Surjective m) (μ : Measure G)
    [μ.IsHaarMeasure] (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) (J : Set ℝ)
    (hJ : IsOpen J) (hconn : OrdConnected J) (hIJ : Icc a b ⊆ J) :
    ∃ j : ModulatedExponentialDecay m ((fun x : ℝ ↦ -x) ⁻¹' J) →L[ℂ]
        CompactIntervalSobolev μ (logModule m) a b s true,
      Injective j ∧ DenseRange j ∧ ∀ f, (j f : G → ℂ) =ᵐ[μ] f.val := by
  let μ₀ := canonicalModulatedHaar m hm
  let : μ₀.IsHaarMeasure := (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  let c := Measure.haarScalarFactor μ μ₀
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀
  have hμ : μ = c • μ₀ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  let ρ (x : ℝ) := (c : ℝ) * (intervalSobolevDensity a b s x)⁻¹
  have hρ : Continuous ρ := continuous_const.mul
    ((continuous_intervalSobolevDensity' a b s).inv₀ fun x ↦ (intervalSobolevDensity_pos a b s x).ne')
  have hρp (x : ℝ) : 0 < ρ x :=
    mul_pos (NNReal.coe_pos.mpr hc) (inv_pos.mpr (intervalSobolevDensity_pos a b s x))
  have hρle (x : ℝ) : ρ x ≤ (c : ℝ) * (1 + |x|) ^ (0 : ℕ) *
        max (Real.exp (2 * (-b) * x)) (Real.exp (2 * (-a) * x)) := by
    rw [pow_zero, mul_one]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg c)
    have hb : Real.exp (2 * b * x) ≤ intervalSobolevDensity a b s x := by
      unfold intervalSobolevDensity
      exact (le_max_right _ _).trans (le_mul_of_one_le_right
        ((Real.exp_pos _).le.trans (le_max_left _ _))
        (Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)))
    calc
      _ ≤ (Real.exp (2 * b * x))⁻¹ := inv_anti₀ (Real.exp_pos _) hb
      _ = Real.exp (2 * (-b) * x) := by rw [← Real.exp_neg]; congr 1; ring
      _ ≤ _ := le_max_left _ _
  let J' := (fun x : ℝ ↦ -x) ⁻¹' J
  have ha : -b ∈ J' := by simpa [J'] using hIJ (right_mem_Icc.mpr hab)
  have hb : -a ∈ J' := by simpa [J'] using hIJ (left_mem_Icc.mpr hab)
  obtain ⟨j,hj₁,hj₂,hj₃⟩ := modulatedDecay_dense_of_weight m hm J' (hJ.preimage continuous_neg)
    (-b) (-a) (neg_le_neg hab) ha hb ρ hρ hρp (c : ℝ)
    (NNReal.coe_nonneg c) 0 hρle
  have hν : intervalSobolevMeasure μ (logModule m) a b s true =
      μ₀.withDensity (fun g ↦ ENNReal.ofReal (ρ (logModule m g))) := by
    let w (g : G) := ENNReal.ofReal (intervalSobolevDensity a b s (logModule m g))⁻¹
    change μ.withDensity w = _
    rw [hμ, show c • μ₀ = ((c : ℝ≥0∞) • μ₀) from rfl, withDensity_smul_measure,
      ← withDensity_smul' (μ := μ₀) (c : ℝ≥0∞) w ENNReal.coe_ne_top]
    congr 1
    funext g
    change (c : ℝ≥0∞) * ENNReal.ofReal (intervalSobolevDensity a b s (logModule m g))⁻¹ =
      ENNReal.ofReal ((c : ℝ) * (intervalSobolevDensity a b s (logModule m g))⁻¹)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
  change ∃ j : ModulatedExponentialDecay m J' →L[ℂ] Lp ℂ 2 (intervalSobolevMeasure μ (logModule m) a b s true),
    Injective j ∧ DenseRange j ∧ ∀ f, (j f : G → ℂ) =ᵐ[μ] f.val
  rw [hν]
  have hac : μ ≪ μ₀ := by
    rw [hμ]
    exact Measure.absolutelyContinuous_of_le_smul (c := (c : ℝ≥0∞)) le_rfl
  exact ⟨j,hj₁,hj₂,fun f ↦ hac.ae_eq (hj₃ f)⟩

/-- For a nonnegative degree, the compact-interval density dominates the exponential of its
upper endpoint. -/
private theorem exp_le_intervalSobolevDensity (a b s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
    Real.exp (2 * b * x) ≤ intervalSobolevDensity a b s x := by
  have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ (s / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)
  unfold intervalSobolevDensity
  exact (le_max_right _ _).trans
    (le_mul_of_one_le_right (le_max_of_le_left (Real.exp_pos _).le) h1)

/-- In logarithmic coordinates the split phase has norm one, so the scalar moment estimates
give a continuous pairing on the singleton group coordinate. -/
private theorem modulatedIntervalSobolev_cutoff_moment (A s c : ℝ) (hA : 1 < A) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) (ω : PontryaginDual K)
    (z : ℂ) (k : ℕ) (hz : z.re < c ∨ z.re = c ∧ 2 * (k : ℝ) + 1 < s) :
    let μ := canonicalModulatedHaar m hm
    let U := logModule m ⁻¹' Ici (-Real.log A)
    let B := fun g : G ↦ (logModule m g : ℂ)^k * Complex.exp (z * (logModule m g : ℂ)) *
      sobolevSplitPhase m τ hτ ω g
    ∃ L : ModulatedIntervalSobolev m hm c c s →L[ℂ] ℂ, ∀ f,
      Integrable (fun g ↦ f g * U.indicator B g) μ ∧ L f = ∫ g, f g * U.indicator B g ∂μ := by
  intro μ U B
  let r := logModule m
  let ρ := intervalSobolevDensity c c s
  let V := Ici (-Real.log A)
  let b (x : ℝ) := (x : ℂ)^k * Complex.exp (z * (x : ℂ))
  have hphase : Continuous (sobolevSplitPhase m τ hτ ω) :=
    continuous_sobolevSplitPhase m τ hτ ω
  have hnorm (g : G) : ‖sobolevSplitPhase m τ hτ ω g‖ = 1 := Circle.norm_coe _
  have hpres := sobolev_log_preserving m hm hτ.surjective
  have hr : Measurable r := hpres.measurable
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hB : Measurable B := (hb.comp hr).mul hphase.measurable
  have hρ : Measurable ρ := (continuous_intervalSobolevDensity' c c s).measurable
  have hρp : ∀ x, 0 < ρ x := intervalSobolevDensity_pos c c s
  have hU : MeasurableSet U := hr measurableSet_Ici
  have hintegrable : Integrable (fun x ↦ ‖V.indicator b x‖^2 * (ρ x)⁻¹) volume := by
    rcases hz with hz | ⟨hz, hk⟩
    · let δ := c - z.re
      have hδ : 0 < δ := sub_pos.mpr hz
      let C := ((2 * k).factorial : ℝ) / δ ^ (2 * k) * Real.exp (2 * δ * Real.log A)
      have hi : Integrable (V.indicator (fun x : ℝ ↦ C * Real.exp (-δ * x))) volume := by
        apply (integrable_indicator_iff measurableSet_Ici).mpr
        exact (Iff.mpr (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness))
          (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) (-Real.log A))).const_mul C
      refine hi.mono' ((hb.indicator measurableSet_Ici).norm.pow_const 2 |>.mul hρ.inv).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      change ‖‖V.indicator b x‖ ^ 2 * (ρ x)⁻¹‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ‖V.indicator b x‖) (inv_nonneg.2 (hρp x).le))]
      by_cases hx : x ∈ V
      · simp only [indicator_of_mem hx]
        have hnormb : ‖b x‖ = |x| ^ k * Real.exp (z.re * x) := by
          dsimp [b]
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          simp
        rw [hnormb, neg_mul]
        exact sq_moment_div_le hz (Real.log_pos hA).le k hx (exp_le_intervalSobolevDensity c c s hs x)
      · simp only [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul, le_refl]
    · refine (integrable_pow_mul_rpow_inv hk).mono'
        (((hb.indicator measurableSet_Ici).norm.pow_const 2).mul hρ.inv).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      change ‖‖V.indicator b x‖ ^ 2 * (ρ x)⁻¹‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ‖V.indicator b x‖) (inv_nonneg.2 (hρp x).le))]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (norm_indicator_le_norm_self _ _) 2) (inv_nonneg.2 (hρp x).le)).trans
        (sq_moment_kernel_div_density_le k z (show z.re ∈ Icc c c by rw [hz]; exact ⟨le_rfl,le_rfl⟩) x)
  have hi := hpres.integrable_comp_of_integrable hintegrable
  refine weightedL2_pairing μ (hρ.comp hr) (fun g ↦ hρp (r g)) (hB.indicator hU).aestronglyMeasurable
    (hi.congr (ae_of_all _ fun g ↦ ?_))
  change ‖V.indicator b (r g)‖^2 * (ρ (r g))⁻¹ = ‖U.indicator B g‖^2 * (ρ (r g))⁻¹
  by_cases hg : g ∈ U
  · have hg' : r g ∈ V := hg
    rw [indicator_of_mem hg', indicator_of_mem hg]
    change ‖b (r g)‖^2 * (ρ (r g))⁻¹ =
      ‖b (r g) * sobolevSplitPhase m τ hτ ω g‖^2 * (ρ (r g))⁻¹
    rw [norm_mul (b (r g)) (sobolevSplitPhase m τ hτ ω g), hnorm g, mul_one]
  · have hg' : r g ∉ V := hg
    rw [indicator_of_notMem hg', indicator_of_notMem hg]

/-- Paper: Corollary 10.2.2.12, p. 572. Every jet below the supremum and each
admitted jet at a finite supremum has a continuous moment functional on the supported
completion. Precomposition with the indicator gives the functional on the full space. -/
theorem modulatedIntervalSobolev_cutoff_eval (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) (ω : PontryaginDual m.toMonoidHom.ker)
    (z : ℂ) (k : ℕ) (hz : (∃ c ∈ I, z.re < c) ∨ IsGreatest I z.re ∧ 2 * (k : ℝ) + 1 < s) :
    let μ := canonicalModulatedHaar m hm
    let U := (logModule m) ⁻¹' Ici (-Real.log A)
    let B := fun (g : G) ↦ (logModule m g : ℂ)^k * Complex.exp (z * (logModule m g : ℂ)) * sobolevSplitPhase m τ hτ ω g
    ∃ Λ : modulatedIntervalSobolevFamily m hm I s →L[ℂ] ℂ, ∀ u D,
      let f := U.indicator (u.val D : G → ℂ)
      Integrable (fun g ↦ f g * B g) μ ∧ Λ u = ∫ g, f g * B g ∂μ := by
  intro μ U B
  have hchoice : ∃ c ∈ I, z.re < c ∨ z.re = c ∧ 2 * (k : ℝ) + 1 < s := by
    rcases hz with ⟨c,hc,hzc⟩ | ⟨hz,hk⟩
    · exact ⟨c,hc,Or.inl hzc⟩
    · exact ⟨z.re,hz.1,Or.inr ⟨rfl,hk⟩⟩
  obtain ⟨c,hc,hzc⟩ := hchoice
  obtain ⟨L,hL⟩ := modulatedIntervalSobolev_cutoff_moment m hm A s c hA hs τ hτ ω z k hzc
  let D : SobolevSubinterval I := ⟨c,c,le_rfl,fun x hx ↦ (le_antisymm hx.2 hx.1 : x = c).symm ▸ hc⟩
  let W := modulatedIntervalSobolevFamily m hm I s
  refine ⟨L.comp ((ContinuousLinearMap.proj D).comp W.subtypeL), fun u F ↦ ?_⟩
  have hr := (sobolev_log_preserving m hm hτ.surjective).measurable
  have he : (fun g ↦ u.val D g * U.indicator B g) =ᵐ[μ]
      fun g ↦ U.indicator (u.val F : G → ℂ) g * B g := by
    filter_upwards [intervalSobolev_family_ae_eq μ (logModule m) hr _ _ u D F] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h, hx]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, zero_mul]
  exact ⟨(hL (u.val D)).1.congr he, (hL (u.val D)).2.trans (integral_congr_ae he)⟩

/-- The compact-base moment identity in an arbitrary unitary chart is used in this
file to identify the extension on compact-base tests in that chart. -/
private theorem modulatedIntervalSobolev_cutoff_iteratedDeriv_mellin_prev (a b A s : ℝ)
    (_hab : a ≤ b) (_hA : 1 < A) (_hs : 0 ≤ s) (k : ℕ)
    (f : ModulatedIntervalSobolev m hm a b s) (z : ℂ) (_hz : z.re < b)
    (χ : QuasiCharacter G) (_hχ : ∀ g, ‖χ g‖ = 1) :
    let μ := canonicalModulatedHaar m hm
    let u := ((logModule m) ⁻¹' Ici (-Real.log A)).indicator (f : G → ℂ)
    let c := quasiCharacterNormTwist m.toMonoidHom m.continuous χ
    AnalyticAt ℂ (fun w : ℂ ↦ ∫ g, u g * c w g ∂μ) z ∧
      Integrable (fun g ↦ u g * (logModule m g : ℂ) ^ k * c z g) μ ∧
      iteratedDeriv k (fun w : ℂ ↦ ∫ g, u g * c w g ∂μ) z =
        ∫ g, u g * (logModule m g : ℂ) ^ k * c z g ∂μ := by
  intro μ u c
  have hμ : μ.IsHaarMeasure :=
    (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
  have hint : ∀ σ ∈ Ioo (z.re - 1) b, ∀ n : ℕ,
      Integrable (fun g ↦ u g * (logModule m g : ℂ) ^ n *
        quasiCharacterNormTwist m.toMonoidHom m.continuous χ (σ : ℂ) g) μ := fun σ hσ n ↦ by
    obtain ⟨_, hΛ⟩ := modulated_cutoff_moment_functional m hm μ
      (continuous_intervalSobolevDensity' a b s).measurable
      (exp_le_intervalSobolevDensity a b s _hs) _hA (σ : ℂ)
      (by rw [Complex.ofReal_re]; exact hσ.2) n χ _hχ
    exact (hΛ f).1
  exact iteratedDeriv_normTwist_moment m μ χ hint k
    (show z.re ∈ Ioo (z.re - 1) b from ⟨by linarith, _hz⟩)

/-- Paper: Corollary 10.2.2.12(1), p. 572. On every abscissa below the supremum
the supported Mellin integral is holomorphic and differentiation inserts the log moment. -/
theorem modulatedIntervalSobolev_cutoff_iteratedDeriv_mellin (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) (ω : PontryaginDual m.toMonoidHom.ker)
    (z : ℂ) (hz : ∃ c ∈ I, z.re < c) (k : ℕ) (u : modulatedIntervalSobolevFamily m hm I s) (D : SobolevSubinterval I) :
    let μ := canonicalModulatedHaar m hm
    let f := ((logModule m) ⁻¹' Ici (-Real.log A)).indicator (u.val D : G → ℂ)
    let B := fun (w : ℂ) (g : G) ↦ Complex.exp (w * (logModule m g : ℂ)) * sobolevSplitPhase m τ hτ ω g
    let M := fun w : ℂ ↦ ∫ g, f g * B w g ∂μ
    AnalyticAt ℂ M z ∧ Integrable (fun g ↦ f g * (logModule m g : ℂ)^k * B z g) μ ∧
      iteratedDeriv k M z = ∫ g, f g * (logModule m g : ℂ)^k * B z g ∂μ := by
  intro μ f B M
  obtain ⟨c,hc,hzc⟩ := hz
  let p := sobolevSplitPhase m τ hτ ω
  let r := logModule m
  have hr : Measurable r := (sobolev_log_preserving m hm hτ.surjective).measurable
  have hint : ∀ σ ∈ Ioo (z.re - 1) c, ∀ n : ℕ,
      Integrable (fun g ↦ (f g * p g) * (r g : ℂ)^n * Complex.exp ((σ : ℂ) * (r g : ℂ))) μ := by
    intro σ hσ n
    obtain ⟨_, hΛ⟩ := modulatedIntervalSobolev_cutoff_eval m hm I hI hconn hne A s hA hs τ hτ ω
      (σ : ℂ) n (Or.inl ⟨c,hc,by simpa only [Complex.ofReal_re] using hσ.2⟩)
    exact (hΛ u D).1.congr (ae_of_all _ fun g ↦ by
      change f g * ((r g : ℂ)^n * Complex.exp ((σ : ℂ) * (r g : ℂ)) * p g) =
        (f g * p g) * (r g : ℂ)^n * Complex.exp ((σ : ℂ) * (r g : ℂ))
      ring)
  have h := iteratedDeriv_exp_moment_of_measurable hr hint k
    (show z.re ∈ Ioo (z.re - 1) c from ⟨by linarith, hzc⟩)
  have hM : (fun w : ℂ ↦ ∫ g, (f g * p g) * Complex.exp (w * (r g : ℂ)) ∂μ) = M := by
    funext w
    apply integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    change f g * p g * Complex.exp (w * (r g : ℂ)) = f g * (Complex.exp (w * (r g : ℂ)) * p g)
    ring
  have hIntegrand : (fun g ↦ (f g * p g) * (r g : ℂ)^k * Complex.exp (z * (r g : ℂ))) =
      fun g ↦ f g * (r g : ℂ)^k * B z g := by
    funext g
    change (f g * p g) * (r g : ℂ)^k * Complex.exp (z * (r g : ℂ)) =
      f g * (r g : ℂ)^k * (Complex.exp (z * (r g : ℂ)) * p g)
    ring
  simpa only [hM, hIntegrand] using h

section

/-- Pullback along the logarithmic modulation with a unitary character sends scalar
interval Sobolev vectors continuously to the canonical group interval space. On
exponential-decay tests the pullback has an ordinary Schwartz–Bruhat representative. -/
theorem exists_modulatedIntervalSobolev_characterLogPullback (hm : IsModulation m) (hms : Surjective m)
    (χ : PontryaginDual G) (a b s : ℝ) :
    ∃ L : CompactIntervalSobolev volume id a b s →L[ℂ] ModulatedIntervalSobolev m hm a b s,
      (∀ u, (L u : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] (fun g ↦ (χ g : ℂ) * u (logModule m g))) ∧
      ∀ f : PositiveRealExponentialDecay univ, ∃ v : SchwartzBruhat G,
        ∀ g, v g = (χ g : ℂ) * f.val (logModule m g) := by
  obtain ⟨L,hL⟩ := sobolev_character_pull m hm hms _ (continuous_intervalSobolevDensity' a b s)
    (intervalSobolevDensity_pos a b s) (fun g ↦ (χ g : ℂ))
    (continuous_subtype_val.comp χ.continuous) (fun _ ↦ Circle.norm_coe _)
  refine ⟨L,hL,fun f ↦ ?_⟩
  obtain ⟨τ,hτ⟩ := exists_section_of_surjective hm.1 hms
  let u : ModulatedExponentialDecay m univ := ⟨f.val ∘ logModule m, sobolev_radial_decay m hm τ hτ f⟩
  have hu : u.val ∈ schwartzBruhatSubmodule G := by
    simpa only [modulationWeight_zero] using modulationWeight_mem_schwartzBruhat m univ ⟨0,mem_univ _⟩ u
  obtain ⟨M,hM⟩ := schwartzBruhat_mul_unitaryCharacter χ
  exact ⟨M ⟨u.val,hu⟩,hM _⟩

/-- On the upper tail the reciprocal weight supplies either exponential decay or an
integrable power. At the critical power the latter argument requires a strict inequality. -/
private theorem sobolev_endpoint_kernel (a b c s : ℝ) (hs : 0 ≤ s) (z : ℂ)
    (hz : z.re ≤ b) (k : ℕ) (hcrit : z.re < b ∨ 2 * (k : ℝ) + 1 < s) :
    IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 *
      (intervalSobolevDensity a b s x)⁻¹) (Ici c) := by
  let w (x : ℝ) := ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 * (intervalSobolevDensity a b s x)⁻¹
  have hc : Continuous w := ((Complex.continuous_ofReal.pow k).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2 |>.mul
      ((continuous_intervalSobolevDensity' a b s).inv₀ fun x ↦ (intervalSobolevDensity_pos _ _ _ _).ne')
  let R := max c 1
  rw [← Icc_union_Ioi_eq_Ici (le_max_left c 1)]
  apply (hc.continuousOn.integrableOn_compact isCompact_Icc).union
  have hr : 0 < R := zero_lt_one.trans_le (le_max_right c 1)
  have hbound (x : ℝ) (hx : x ∈ Ioi R) :
      ‖w x‖ ≤ (x ^ (2 * k) * Real.exp (2 * (z.re - b) * x)) / (1 + x ^ 2) ^ (s / 2) := by
    have hx' := hr.trans hx
    have hP : 0 < (1 + x ^ 2) ^ (s / 2) := by positivity
    have hn : 0 ≤ w x := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (intervalSobolevDensity_pos _ _ _ _).le)
    rw [Real.norm_of_nonneg hn]
    dsimp only [w]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx', Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_pow,
      ← pow_mul, Nat.mul_comm k 2, ← Real.exp_nat_mul, ← div_eq_mul_inv,
      div_le_div_iff₀ (intervalSobolevDensity_pos _ _ _ _) hP]
    push_cast
    have hW := mul_le_mul_of_nonneg_right (le_max_right (Real.exp (2 * a * x)) (Real.exp (2 * b * x))) hP.le
    change _ ≤ _ * intervalSobolevDensity a b s x
    apply le_trans _ (mul_le_mul_of_nonneg_left hW (by positivity))
    rw [show (2 : ℝ) * (z.re * x) = 2 * (z.re - b) * x + 2 * b * x by ring, Real.exp_add]
    exact le_of_eq (by ring)
  rcases hcrit with hz' | hk
  · have he := (integrable_abs_pow_mul_exp_neg (2 * k) (show 0 < 2 * (b - z.re) by linarith)).integrableOn (s := Ioi R)
    apply he.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' := hr.trans hx
    apply (hbound x hx).trans
    rw [abs_of_pos hx', show -(2 * (b - z.re) * x) = 2 * (z.re - b) * x by ring]
    exact div_le_self (by positivity) (Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith))
  · apply (integrableOn_Ioi_rpow_of_lt (a := 2 * (k : ℝ) - s) (by linarith) hr).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' := hr.trans hx
    apply (hbound x hx).trans
    have hpow : x ^ s ≤ (1 + x ^ 2) ^ (s / 2) := calc
      x ^ s = (x ^ (2 : ℝ)) ^ (s / 2) := by rw [← Real.rpow_mul hx'.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_two]; linarith) (by linarith)
    rw [Real.rpow_sub hx', show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    apply div_le_div₀ (by positivity) _ (by positivity) hpow
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hx'.le]))

private theorem sobolev_twist_apply (χ : QuasiCharacter G) (z : ℂ) (g : G) :
    quasiCharacterNormTwist m.toMonoidHom m.continuous χ z g =
      χ g * Complex.exp (z * (logModule m g : ℂ)) := by
  have hpos := NNReal.coe_pos.mpr (Units.zero_lt (m g))
  change χ g * (((((m g).val : ℝ) : ℂ)) ^ z) = _
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le, mul_comm _ z]

private theorem modulatedDecay_endpoint_necessary (hm : IsModulation m) (hsurj : Surjective m)
    (a b A s : ℝ) (hab : a ≤ b) (hA : 1 < A) (hs : 0 ≤ s) (k : ℕ)
    (z : ℂ) (hz : z.re ∈ ({a,b} : Set ℝ)) (χ : QuasiCharacter G) (hχ : ∀ g, ‖χ g‖ = 1)
    (Λ : ModulatedIntervalSobolev m hm a b s →L[ℂ] ℂ)
    (hΛ : ∀ (f : ModulatedExponentialDecay m univ) (u : ModulatedIntervalSobolev m hm a b s),
      tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log A) →
      (u : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] f.val →
      Λ u = iteratedDeriv k (fun w ↦ modulatedFourierMellin m univ hm (canonicalModulatedHaar m hm)
        f ⟨quasiCharacterNormTwist m.toMonoidHom m.continuous χ w, mem_univ _⟩) z) :
    z.re < b ∨ 2 * (k : ℝ) + 1 < s := by
  let μ := canonicalModulatedHaar m hm
  let l := logModule m
  let η : PontryaginDual G :=
    { toFun := fun g ↦ ⟨χ g, mem_sphere_zero_iff_norm.mpr (hχ g)⟩
      map_one' := Circle.ext (map_one χ)
      map_mul' := fun g h ↦ Circle.ext (map_mul χ _ _)
      continuous_toFun := χ.continuous.subtype_mk _ }
  let v (g : G) : ℂ := (η⁻¹ g : Circle)
  have hv : Continuous v := continuous_subtype_val.comp η⁻¹.continuous
  have hvχ (g : G) : v g * χ g = 1 := by
    change (((η g)⁻¹ : Circle) : ℂ) * (η g : ℂ) = 1
    exact congrArg (fun t : Circle ↦ (t : ℂ)) (inv_mul_cancel (η g))
  have hv1 (g : G) : ‖v g‖ = 1 := Circle.norm_coe _
  obtain ⟨L, hL⟩ := sobolev_character_pull m hm hsurj _ (continuous_intervalSobolevDensity' a b s)
    (intervalSobolevDensity_pos a b s) v hv hv1
  obtain ⟨τ, hτ⟩ := exists_section_of_surjective hm.1 hsurj
  obtain ⟨T, hT⟩ := schwartzBruhat_mul_unitaryCharacter (η⁻¹)
  let M := modulatedExponentialDecayUnitaryMultiplication univ m (η⁻¹) T hT
  have hp := sobolev_log_preserving m hm hsurj
  apply (scalarIntervalSobolev_cutoff_eval_endpoints_iff a b A s hab hA hs k z hz).mp
  refine ⟨Λ.comp L, fun f u hf hu ↦ ?_⟩
  let g := M ⟨f.val ∘ l, sobolev_radial_decay m hm τ hτ f⟩
  have hsup : tsupport g.val ⊆ l ⁻¹' Ioi (-Real.log A) :=
    tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage f.val (sobolev_log_proper m hm).continuous).trans (preimage_mono hf))
  have hrep : (L u : G → ℂ) =ᵐ[μ] g.val := by
    filter_upwards [hL u, hp.quasiMeasurePreserving.ae hu] with x hx hy
    exact hx.trans (congrArg (fun w ↦ v x * w) hy)
  have hEq (w : ℂ) : modulatedFourierMellin m univ hm μ g
      ⟨quasiCharacterNormTwist m.toMonoidHom m.continuous χ w, mem_univ _⟩ = mellin (fun t ↦ f.val (Real.log t)) w := by
    rw [mellin_logProfile]
    unfold modulatedFourierMellin
    have h : ∀ x, g.val x * quasiCharacterNormTwist m.toMonoidHom m.continuous χ w x =
        f.val (l x) * Complex.exp (w * (l x : ℂ)) := by
      intro x
      rw [sobolev_twist_apply]
      change v x * f.val (l x) * (χ x * _) = _
      rw [mul_mul_mul_comm, hvχ, one_mul]
    simp_rw [h]
    have hc : Continuous f.val := by
      let F := logExponentialDecayTwist univ ⟨0, trivial⟩ f
      apply F.continuous.congr
      intro x
      simpa only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
        logExponentialDecayTwist_apply univ ⟨0, trivial⟩ f x
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f.val t * Complex.exp (w * (t : ℂ))) volume :=
      (hc.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hmeas)).symm.trans
      (congrArg (fun ν : Measure ℝ ↦ ∫ t, f.val t * Complex.exp (w * (t : ℂ)) ∂ν) hp.map_eq)
  exact (hΛ g (L u) hsup hrep).trans (congrArg (fun φ : ℂ → ℂ ↦ iteratedDeriv k φ z) (funext hEq))

private theorem sobolev_indicator_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : Set X) (f u v p q : X → ℂ) (hu : u =ᵐ[μ] f) (hv : U.indicator v =ᵐ[μ] f) :
    (∫ x, u x * U.indicator (fun t ↦ p t * q t) x ∂μ) =
      ∫ x, U.indicator v x * p x * q x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  by_cases h : x ∈ U
  · rw [indicator_of_mem h, hx, hy, mul_assoc]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, zero_mul, zero_mul]

private theorem modulatedDecay_endpoint_sufficient (hm : IsModulation m) (hsurj : Surjective m)
    (a b A s : ℝ) (hs : 0 ≤ s) (hA : 1 < A) (k : ℕ) (z : ℂ) (hz : z.re ≤ b)
    (χ : QuasiCharacter G) (hχ : ∀ x, ‖χ x‖ = 1) (ht : z.re < b ∨ 2 * (k : ℝ) + 1 < s) :
    let μ := canonicalModulatedHaar m hm
    let E := ModulatedIntervalSobolev m hm a b s
    let c := quasiCharacterNormTwist m.toMonoidHom m.continuous χ
    ∃ Λ : E →L[ℂ] ℂ, ∀ (f : ModulatedExponentialDecay m univ) (u : E),
      tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log A) → (u : G → ℂ) =ᵐ[μ] f.val →
        Λ u = iteratedDeriv k (fun w ↦ modulatedFourierMellin m univ hm μ f ⟨c w, mem_univ _⟩) z := by
  intro μ E c
  let l := logModule m
  let d := -Real.log A
  let U := l ⁻¹' Ici d
  let ρ := intervalSobolevDensity a b s
  let w (g : G) := U.indicator (fun x ↦ (l x : ℂ) ^ k * c z x) g
  have hl := (sobolev_log_proper m hm).continuous
  have hp := sobolev_log_preserving m hm hsurj
  have hU : MeasurableSet U := hl.measurable measurableSet_Ici
  have hw : Measurable w :=
    (((Complex.continuous_ofReal.comp hl).pow k).mul (c z).continuous).measurable.indicator hU
  have hρ := (continuous_intervalSobolevDensity' a b s).comp hl
  have hpos (g : G) : 0 < ρ (l g) := intervalSobolevDensity_pos _ _ _ _
  let F (x : ℝ) := ‖(x : ℂ) ^ k * Complex.exp (z * (x : ℂ))‖ ^ 2 * (ρ x)⁻¹
  have hI : Integrable ((Ici d).indicator F) volume :=
    (sobolev_endpoint_kernel a b d s hs z hz k ht).integrable_indicator measurableSet_Ici
  obtain ⟨Λ, hΛ⟩ := weightedL2_pairing μ (ρ := fun g ↦ ρ (l g)) hρ.measurable hpos
    (w := w) hw.aestronglyMeasurable (show Integrable (fun g ↦ ‖w g‖ ^ 2 * (ρ (l g))⁻¹) μ by
      apply (hp.integrable_comp_of_integrable hI).congr
      filter_upwards with g
      by_cases hx : g ∈ U
      · change (Ici d).indicator F (l g) = ‖U.indicator _ g‖ ^ 2 * _
        rw [indicator_of_mem (show l g ∈ Ici d from hx), indicator_of_mem hx]
        dsimp only [F]
        rw [show c z g = _ from sobolev_twist_apply m χ z g, norm_mul, norm_mul, norm_mul, hχ, one_mul]
      · change (Ici d).indicator F (l g) = ‖U.indicator _ g‖ ^ 2 * _
        rw [indicator_of_notMem (show l g ∉ Ici d from hx), indicator_of_notMem hx, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul])
  refine ⟨Λ, fun f u hf hu ↦ ?_⟩
  let B := z.re + 1
  obtain ⟨j, _, _, hj⟩ := modulatedIntervalSobolev_dense_prev m hm B B 0 le_rfl le_rfl univ
    isOpen_univ ordConnected_univ (subset_univ _)
  have hcut : U.indicator (j f : G → ℂ) =ᵐ[μ] f.val := by
    filter_upwards [hj f] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, hx]
    · rw [indicator_of_notMem h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hf ht)))).symm
  have hder := (modulatedIntervalSobolev_cutoff_iteratedDeriv_mellin_prev m hm B B A 0 le_rfl hA le_rfl k
    (j f) z (by dsimp [B]; linarith) χ hχ).2.2
  have hEq (v : ℂ) : (∫ x, U.indicator (j f : G → ℂ) x * c v x ∂μ) =
      modulatedFourierMellin m univ hm μ f ⟨c v, mem_univ _⟩ := by
    unfold modulatedFourierMellin
    exact integral_congr_ae (hcut.mul EventuallyEq.rfl)
  change iteratedDeriv k (fun v ↦ ∫ x, U.indicator (j f : G → ℂ) x * c v x ∂μ) z = _ at hder
  have hd := congrArg (fun φ : ℂ → ℂ ↦ iteratedDeriv k φ z) (funext hEq)
  have hpair := sobolev_indicator_integral μ U f.val u (j f) (fun x ↦ (l x : ℂ) ^ k) (c z) hu hcut
  exact ((hΛ u).2.trans hpair).trans (hder.symm.trans hd)

end

/-- Paper: Corollary 10.2.2.12(2), p. 572. At a finite supremum the supported
test jet extends continuously exactly when the real degree exceeds twice its order plus one. -/
theorem modulatedIntervalSobolev_cutoff_eval_boundary_iff (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : RightInverse τ m) (ω : PontryaginDual m.toMonoidHom.ker)
    (z : ℂ) (hz : IsGreatest I z.re) (k : ℕ) :
    let μ := canonicalModulatedHaar m hm
    let E := modulatedIntervalSobolevFamily m hm I s
    (∃ Λ : E →L[ℂ] ℂ, ∀ (f : ModulatedExponentialDecay m univ) (u : E),
      tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log A) →
      (∀ D, (u.val D : G → ℂ) =ᵐ[μ] f.val) →
      Λ u = iteratedDeriv k (fun w : ℂ ↦ ∫ g, f.val g * Complex.exp (w * (logModule m g : ℂ)) * sobolevSplitPhase m τ hτ ω g ∂μ) z) ↔
      2 * (k : ℝ) + 1 < s := by
  intro μ E
  let r := logModule m
  let v := sobolevSplitPhase m τ hτ ω
  let U := r ⁻¹' Ici (-Real.log A)
  have hp := sobolev_log_preserving m hm hτ.surjective
  have hr := (sobolev_log_proper m hm).continuous
  constructor
  · rintro ⟨Λ, hΛ⟩
    let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
    let μ₁ : Measure K := Measure.haarMeasure ⊤
    obtain ⟨_, j, _, _, hj⟩ :=
      modulatedIntervalSobolev_tensor_isotype m hm τ hτ μ₁ Measure.haarMeasure_self
        ω I hI hconn hne s hs
    obtain ⟨η, hη⟩ := exists_sobolevSplitCharacter m τ hτ ω
    let v' (g : G) : ℂ := (η⁻¹ g : Circle)
    have hvv (g : G) : v' g * v g = 1 := by
      rw [show v g = (η g : ℂ) from (hη g).symm]
      exact congrArg (fun t : Circle ↦ (t : ℂ)) (inv_mul_cancel (η g))
    have hv' (g : G) : sobolevSplitPhase m τ hτ ω⁻¹ g = v' g := by
      change (sobolevSplitPhase m τ hτ ω g)⁻¹ = ((η g : Circle) : ℂ)⁻¹
      rw [hη]
    obtain ⟨T, hT⟩ := schwartzBruhat_mul_unitaryCharacter η⁻¹
    let M := modulatedExponentialDecayUnitaryMultiplication univ m η⁻¹ T hT
    apply (scalarIntervalSobolev_cutoff_eval_boundary_iff I hI hconn hne A s hA hs z hz k
      univ isOpen_univ ordConnected_univ (subset_univ _)).mp
    refine ⟨Λ.comp j, fun f u hf hu ↦ ?_⟩
    let g := M ⟨f.val ∘ r, sobolev_radial_decay m hm τ hτ f⟩
    have hsup : tsupport g.val ⊆ r ⁻¹' Ioi (-Real.log A) :=
      tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage f.val hr).trans (preimage_mono hf))
    have hrep (D : SobolevSubinterval I) : ((j u).val D : G → ℂ) =ᵐ[μ] g.val := by
      filter_upwards [hj u D, hp.quasiMeasurePreserving.ae (hu D)] with x hx hy
      change (j u).val D x = sobolevSplitPhase m τ hτ ω⁻¹ x * u.val D (r x) at hx
      change (j u).val D x = v' x * f.val (r x)
      rw [hx, hv', hy]
    have heq (w : ℂ) : (∫ x, g.val x * Complex.exp (w * (r x : ℂ)) * v x ∂μ) =
        (positiveRealFourierMellin univ isOpen_univ ordConnected_univ
          (hne.mono (subset_univ _)) f).val w := by
      rw [positiveRealFourierMellin_apply _ _ _ _ _ _ (mem_univ _), mellin_logProfile]
      have he (x : G) : g.val x * Complex.exp (w * (r x : ℂ)) * v x =
          f.val (r x) * Complex.exp (w * (r x : ℂ)) := by
        change v' x * f.val (r x) * Complex.exp (w * (r x : ℂ)) * v x = _
        calc
          _ = (v' x * v x) * (f.val (r x) * Complex.exp (w * (r x : ℂ))) := by ring
          _ = _ := by rw [hvv, one_mul]
      rw [integral_congr_ae (ae_of_all _ he)]
      have hc : Continuous f.val := by
        apply (logExponentialDecayTwist univ ⟨0, mem_univ _⟩ f).continuous.congr
        intro x
        simpa only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
          logExponentialDecayTwist_apply univ ⟨0, mem_univ _⟩ f x
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f.val x * Complex.exp (w * (x : ℂ))) volume :=
        (hc.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hmeas)).symm.trans
        (congrArg (fun ν : Measure ℝ ↦ ∫ x, f.val x * Complex.exp (w * (x : ℂ)) ∂ν) hp.map_eq)
    exact (hΛ g (j u) hsup hrep).trans
      (congrArg (fun ψ : ℂ → ℂ ↦ iteratedDeriv k ψ z) (funext heq))
  · intro hk
    obtain ⟨Λ, hΛ⟩ := modulatedIntervalSobolev_cutoff_eval m hm I hI hconn hne A s hA hs τ hτ ω
      z k (Or.inr ⟨hz, hk⟩)
    refine ⟨Λ, fun f u hf hu ↦ ?_⟩
    let B := z.re + 1
    let S := Icc B B
    have hBS : B ∈ S := ⟨le_rfl, le_rfl⟩
    let D₁ : SobolevSubinterval S := ⟨B, B, le_rfl, Subset.rfl⟩
    let D₀ : SobolevSubinterval I := ⟨z.re, z.re, le_rfl, fun x hx ↦
      (le_antisymm hx.2 hx.1 : x = z.re).symm ▸ hz.1⟩
    obtain ⟨j, _, _, hj⟩ := modulatedIntervalSobolev_dense m hm hτ.surjective S univ
      isClosed_Icc ordConnected_Icc ⟨B, hBS⟩ s hs isOpen_univ ordConnected_univ (subset_univ _)
    have hcut {p : G → ℂ} (he : p =ᵐ[μ] f.val) :
        U.indicator p =ᵐ[μ] f.val := by
      filter_upwards [he] with g hg
      by_cases h : g ∈ U
      · rw [indicator_of_mem h, hg]
      · rw [indicator_of_notMem h]
        exact (image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hf ht)))).symm
    have hder := (modulatedIntervalSobolev_cutoff_iteratedDeriv_mellin m hm S isClosed_Icc
      ordConnected_Icc ⟨B, hBS⟩ A s hA hs τ hτ ω z ⟨B, hBS, lt_add_one _⟩ k (j f) D₁).2.2
    have heq : (fun w : ℂ ↦ ∫ g, U.indicator ((j f).val D₁ : G → ℂ) g *
        (Complex.exp (w * (r g : ℂ)) * v g) ∂μ) =
        fun w : ℂ ↦ ∫ g, f.val g * Complex.exp (w * (r g : ℂ)) * v g ∂μ := by
      funext w
      apply integral_congr_ae
      filter_upwards [hcut (hj f D₁)] with g hg
      rw [hg, mul_assoc]
    rw [heq] at hder
    rw [(hΛ u D₀).2, hder]
    apply integral_congr_ae
    filter_upwards [hcut (hu D₀), hcut (hj f D₁)] with g hg hg'
    change U.indicator (u.val D₀ : G → ℂ) g *
        ((r g : ℂ) ^ k * Complex.exp (z * (r g : ℂ)) * v g) =
      U.indicator ((j f).val D₁ : G → ℂ) g *
        (r g : ℂ) ^ k * (Complex.exp (z * (r g : ℂ)) * v g)
    rw [hg, hg']
    ring

/-- Paper: Corollary 10.2.2.12(2), p. 572. On a compact base every order extends
at a distinct lower endpoint and precisely the orders 2k+1<s extend at the upper endpoint. -/
theorem modulatedIntervalSobolev_cutoff_eval_endpoints_iff (_hms : Surjective m)
    (a b A s : ℝ) (_hab : a ≤ b) (_hA : 1 < A) (_hs : 0 ≤ s) (k : ℕ)
    (z : ℂ) (_hz : z.re ∈ ({a, b} : Set ℝ))
    (χ : QuasiCharacter G) (_hχ : ∀ g, ‖χ g‖ = 1) :
    let μ := canonicalModulatedHaar m hm
    let E := ModulatedIntervalSobolev m hm a b s
    let c := quasiCharacterNormTwist m.toMonoidHom m.continuous χ
    (∃ Λ : E →L[ℂ] ℂ, ∀ (f : ModulatedExponentialDecay m univ) (u : E),
      tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log A) → (u : G → ℂ) =ᵐ[μ] f.val →
        Λ u = iteratedDeriv k (fun w ↦ modulatedFourierMellin m univ hm μ f ⟨c w, mem_univ _⟩) z) ↔
      z.re < b ∨ 2 * (k : ℝ) + 1 < s := by
  intro μ E c
  constructor
  · rintro ⟨Λ, hΛ⟩
    exact modulatedDecay_endpoint_necessary m hm _hms a b A s _hab _hA _hs k z _hz χ _hχ Λ hΛ
  · intro h
    have hz : z.re ≤ b := by
      rcases (show z.re = a ∨ z.re = b by simpa only [mem_insert_iff, mem_singleton_iff] using _hz) with ha | hb
      · exact ha ▸ _hab
      · exact hb.le
    exact modulatedDecay_endpoint_sufficient m hm _hms a b A s _hs _hA k z hz χ _hχ h

/-- Applying a measurable cutoff in each coordinate preserves compatibility. -/
private theorem modulatedIntervalSobolev_cutoff_operator (I : Set ℝ) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) (U : Set G) (hU : MeasurableSet U) :
    let W := modulatedIntervalSobolevFamily m hm I s
    ∃ P : W →L[ℂ] W, ∀ u D,
      ((P u).val D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] U.indicator (u.val D : G → ℂ) := by
  intro W
  let μ := canonicalModulatedHaar m hm
  let r := logModule m
  have hr := (sobolev_log_proper m hm).continuous.measurable
  choose P _ hP using (fun D : SobolevSubinterval I ↦ hardySobolevCutoff_spec
    (μ := intervalSobolevMeasure μ r D.left D.right s) hU)
  let T := ContinuousLinearMap.pi fun D ↦ (P D).comp ((ContinuousLinearMap.proj D).comp W.subtypeL)
  have hT (u : W) (D : SobolevSubinterval I) :
      (T u D : G → ℂ) =ᵐ[μ] U.indicator (u.val D : G → ℂ) :=
    (intervalSobolev_base_ac μ r hr D.left D.right s).ae_eq (hP D (u.val D)).2.2
  have hin (u : W) : T u ∈ W := by
    apply modulatedIntervalSobolev_mem_of_compatible m hm I hconn hne s hs
    intro D F
    refine (hT u D).trans ?_ |>.trans (hT u F).symm
    filter_upwards [intervalSobolev_family_ae_eq μ r hr _ _ u D F] with g hg
    by_cases h : g ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h, hg]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  exact ⟨T.codRestrict W hin, hT⟩

/-- Paper: Theorem 10.2.2.13(1), p. 572. For every containing open
interval the closure of its supported tests equals the range of the closed-half-line
indicator on the simultaneous completion. Taking J to be the whole line gives the entire core. -/
theorem modulatedIntervalSobolev_cutoff_closure (hms : Surjective m) (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (A s : ℝ) (hA : 1 < A) (hs : 0 ≤ s)
    (J : Set ℝ) (hJ : IsOpen J) (hJconn : OrdConnected J) (hIJ : I ⊆ J) :
    let E := modulatedIntervalSobolevFamily m hm I s
    let μ := canonicalModulatedHaar m hm
    let U := (logModule m) ⁻¹' Ici (-Real.log A)
    ∃ P : E →L[ℂ] E, P.comp P = P ∧ IsClosed (range P) ∧
      (∀ (u : E) D, ((P u).val D : G → ℂ) =ᵐ[μ] U.indicator (u.val D : G → ℂ)) ∧
      closure {u : E | ∃ f : ModulatedExponentialDecay m J, tsupport f.val ⊆ (logModule m) ⁻¹' Ioi (-Real.log A) ∧
        ∀ D, (u.val D : G → ℂ) =ᵐ[μ] f.val} = range P := by
  intro E μ U
  let r := logModule m
  let c := -Real.log A
  have hlog := (sobolev_log_proper m hm).continuous
  have hr : Measurable r := hlog.measurable
  have hU : MeasurableSet U := hr measurableSet_Ici
  obtain ⟨P, hP⟩ := modulatedIntervalSobolev_cutoff_operator m hm I hconn hne s hs U hU
  have hfix (u : E) : P u = u ↔ ∀ D, (u.val D : G → ℂ) =ᵐ[μ] U.indicator (u.val D : G → ℂ) := by
    refine ⟨fun h D ↦ by simpa only [h] using hP u D, fun h ↦ Subtype.ext (funext fun D ↦ Lp.ext ?_)⟩
    exact (withDensity_absolutelyContinuous _ _).ae_eq ((hP u D).trans (h D).symm)
  have hidem (u : E) : P (P u) = P u := by
    apply (hfix (P u)).mpr
    intro D
    filter_upwards [hP u D] with g hg
    by_cases h : g ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hg ⊢
      exact hg
  have hrange : range P = {u | P u = u} :=
    Set.ext fun u ↦ ⟨fun ⟨v,h⟩ ↦ h ▸ hidem v, fun h ↦ ⟨u,h⟩⟩
  have hclosed : IsClosed (range P) := hrange.symm ▸ isClosed_eq P.continuous continuous_id
  refine ⟨P, ContinuousLinearMap.ext hidem, hclosed, hP, ?_⟩
  let S := {u : E | ∃ f : ModulatedExponentialDecay m J, tsupport f.val ⊆ r ⁻¹' Ioi c ∧
    ∀ D, (u.val D : G → ℂ) =ᵐ[μ] f.val}
  change closure S = range P
  apply le_antisymm
  · apply closure_minimal _ hclosed
    rintro u ⟨f, hf, hu⟩
    refine ⟨u, (hfix u).mpr fun D ↦ ?_⟩
    filter_upwards [hu D] with g hg
    by_cases h : g ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hg]
      exact image_eq_zero_of_notMem_tsupport (fun ht ↦ h (Ioi_subset_Ici_self (hf ht)))
  · rintro u ⟨v, rfl⟩
    obtain ⟨b, hb⟩ := hne
    let D₀ : SobolevSubinterval I := ⟨b, b, le_rfl, fun x hx ↦
      (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
    obtain ⟨j, _, _, hj⟩ := modulatedIntervalSobolev_dense m hm hms I J hI hconn ⟨b,hb⟩ s hs hJ hJconn hIJ
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change (P v).val ∈ closure (Subtype.val '' S)
    refine intervalSobolev_family_mem_closure μ r hr hconn D₀ s _ _
      (intervalSobolev_family_ae_eq μ r hr _ _ (P v)) ?_ ?_
    · rintro _ ⟨w, _, rfl⟩
      exact intervalSobolev_family_ae_eq μ r hr _ _ w
    · intro D
      let ν := intervalSobolevMeasure μ r D.left D.right s
      let : μ.IsHaarMeasure := (Classical.choose_spec (existsUnique_canonicalModulatedHaar m hm).exists).1
      let : IsLocallyFiniteMeasure ν :=
        IsLocallyFiniteMeasure.withDensity_ofReal ((continuous_intervalSobolevDensity' D.left D.right s).comp hlog)
      have hw : ν ≪ μ := withDensity_absolutelyContinuous _ _
      have he : ∀ᵐ g ∂ν, g ∈ U → g ∈ r ⁻¹' Ioi c := by
        filter_upwards [hw.ae_le ((sobolev_log_preserving m hm hms).quasiMeasurePreserving.ae
          (volume.ae_ne c))] with g hg
        exact fun h ↦ (mem_Ici.mp h).lt_of_ne hg.symm
      have hlocal (g : G) (hg : g ∈ r ⁻¹' Ioi c) :
          ∃ f : ModulatedExponentialDecay m J, Continuous f.val ∧ MemLp f.val 2 ν ∧
            tsupport f.val ⊆ r ⁻¹' Ioi c ∧ f.val g ≠ 0 := by
        obtain ⟨f, hf, hc, hsup, hn⟩ := modulatedDecay_local m hm J _ isOpen_Ioi g hg
        exact ⟨f, hf, hf.memLp_of_hasCompactSupport hc, hsup, hn⟩
      have hp : (P v).val D ∈ {w : Lp ℂ 2 ν | (w : G → ℂ) =ᵐ[μ] U.indicator (w : G → ℂ)} :=
        (hfix (P v)).mp (hidem v) D
      have ht := modulatedDecay_supported_closure m J (intervalSobolev_base_ac μ r hr D.left D.right s)
        hw _ _ (preimage_mono Ioi_subset_Ici_self) hU he hlocal
      refine closure_mono ?_ (ht.symm ▸ hp)
      rintro q ⟨f, hf, hq⟩
      refine ⟨(j f).val, ⟨j f, ⟨f, hf, hj f⟩, rfl⟩, ?_⟩
      exact Lp.ext (hw.ae_eq ((hj f D).trans hq.symm))

/-- Paper: Theorem 10.2.2.13(2), p. 572. On a split elementary input each line
of a supported Mellin tensor has its twisted radial profile and its positive compact
Fourier coefficient. -/
def IsSplitSobolevFamilyMellin (τ : ℝ≥0ˣ →ₜ* G)
    [MeasurableSpace K] (μ₁ : Measure K) {I J : Set ℝ} {s : ℝ}
    {W : Submodule ℂ (∀ D : SobolevSubinterval I,
      CompactIntervalSobolev (canonicalModulatedHaar m hm) (logModule m) D.left D.right s)}
    {H : Submodule ℂ (J → CompactIntervalSobolev volume id 0 0 s)}
    (M : W ≃L[ℂ] sobolevHilbertTensorFamily H (Lp ℂ 2 (Measure.count : Measure (PontryaginDual K)))) : Prop :=
  ∀ (u : W) (f : ℝ → ℂ) (g : Lp ℂ 2 μ₁), g ≠ 0 → Measurable f →
    (∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
      fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) →
    ∀ σ : J, ∃ (v : CompactIntervalSobolev volume id 0 0 s)
      (w : Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))),
      (v : ℝ → ℂ) =ᵐ[volume] (fun x ↦ (Real.exp (σ * x) : ℂ) * f x) ∧
      (∀ ω, w ω = lcaFourier μ₁ g ω⁻¹) ∧ (M u).val σ = ↑(v ⊗ₜ[ℂ] w)

section

/-- The supported completion consists of families fixed by the radial indicator. -/
private theorem modulatedIntervalSobolev_support_iff (I : Set ℝ) (s : ℝ)
    {U : Set ℝ} (hU : MeasurableSet U)
    (u : ∀ D : SobolevSubinterval I, ModulatedIntervalSobolev m hm D.left D.right s) :
    u ∈ sobolevFamilySupport (canonicalModulatedHaar m hm) (modulatedIntervalSobolevFamily m hm I s)
        (logModule m ⁻¹' U) ↔
      u ∈ modulatedIntervalSobolevFamily m hm I s ∧ ∀ D,
        (u D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] (logModule m ⁻¹' U).indicator (u D : G → ℂ) := by
  let μ := canonicalModulatedHaar m hm
  let W := modulatedIntervalSobolevFamily m hm I s
  have hr := (sobolev_log_proper m hm).continuous.measurable
  exact mem_sobolevFamilySupport_iff μ (fun D : SobolevSubinterval I ↦
    intervalSobolev_base_ac μ (logModule m) hr D.left D.right s) W
    (Submodule.isClosed_topologicalClosure _) _ (hr hU) u

/-- The only shared endpoint of the two radial support regions is Haar null. -/
private theorem modulatedIntervalSobolev_split_support (hms : Surjective m) (I : Set ℝ)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) {l : ℝ} (hl : l < 0) :
    let μ := canonicalModulatedHaar m hm
    let r := logModule m
    let W := fun U : Set ℝ ↦ sobolevFamilySupport μ (modulatedIntervalSobolevFamily m hm I s) (r ⁻¹' U)
    ∃ p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0), ∀ u D,
      ((p u).1.val D : G → ℂ) =ᵐ[μ] (r ⁻¹' Ico l 0).indicator (u.val D : G → ℂ) ∧
      ((p u).2.val D : G → ℂ) =ᵐ[μ] (r ⁻¹' Ici 0).indicator (u.val D : G → ℂ) := by
  intro μ r W
  let E := modulatedIntervalSobolevFamily m hm I s
  have hp := sobolev_log_preserving m hm hms
  have hr : Measurable r := hp.measurable
  have hzero : ∀ᵐ x ∂μ, r x ≠ 0 := hp.quasiMeasurePreserving.ae (volume.ae_ne 0)
  let i : W (Ici l) →L[ℂ] E := (W (Ici l)).subtypeL.codRestrict E
    (fun u ↦ ((modulatedIntervalSobolev_support_iff m hm I s measurableSet_Ici _).mp u.property).1)
  have restrict {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
      ∃ P : W (Ici l) →L[ℂ] W B, ∀ u D,
        ((P u).val D : G → ℂ) =ᵐ[μ] (r ⁻¹' A).indicator (u.val D : G → ℂ) := by
    obtain ⟨P, hP⟩ := modulatedIntervalSobolev_cutoff_operator m hm I hconn hne s hs (r ⁻¹' A) (hr hA)
    have hin (u : W (Ici l)) : (P (i u)).val ∈ W B := by
      apply (modulatedIntervalSobolev_support_iff m hm I s hB _).mpr
      refine ⟨(P (i u)).property, fun D ↦ ?_⟩
      filter_upwards [hP (i u) D] with x hx
      by_cases h : x ∈ r ⁻¹' B
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hx, indicator_of_notMem (fun h' : x ∈ r ⁻¹' A ↦ h (hAB h'))]
    exact ⟨(E.subtypeL.comp (P.comp i)).codRestrict (W B) hin, fun u D ↦ hP (i u) D⟩
  obtain ⟨A, hA⟩ := restrict (A := Ico l 0) (B := Icc l 0)
    measurableSet_Ico measurableSet_Icc Ico_subset_Icc_self
  obtain ⟨B, hB⟩ := restrict (measurableSet_Ici (a := 0)) measurableSet_Ici Subset.rfl
  let P := A.prod B
  have hinc {U : Set ℝ} (hU : MeasurableSet U) (hUl : U ⊆ Ici l) :
      W U ≤ W (Ici l) := by
    intro u hu
    obtain ⟨huE, hsupp⟩ := (modulatedIntervalSobolev_support_iff m hm I s hU u).mp hu
    refine (modulatedIntervalSobolev_support_iff m hm I s measurableSet_Ici u).mpr ⟨huE, fun D ↦ ?_⟩
    filter_upwards [hsupp D] with x hx
    by_cases h : x ∈ r ⁻¹' Ici l
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx, indicator_of_notMem (fun h' : x ∈ r ⁻¹' U ↦ h (hUl h'))]
  let j : W (Icc l 0) →L[ℂ] W (Ici l) :=
    (W (Icc l 0)).subtypeL.codRestrict _ (fun u ↦ hinc measurableSet_Icc Icc_subset_Ici_self u.property)
  let k : W (Ici 0) →L[ℂ] W (Ici l) :=
    (W (Ici 0)).subtypeL.codRestrict _ (fun u ↦ hinc measurableSet_Ici (Ici_subset_Ici.mpr hl.le) u.property)
  let Q := j.coprod k
  have hQP : LeftInverse Q P := by
    intro u
    apply Subtype.ext
    funext D
    have hu := ((modulatedIntervalSobolev_support_iff m hm I s measurableSet_Ici _).mp u.property).2 D
    apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
    change ((A u).val D + (B u).val D : ModulatedIntervalSobolev m hm D.left D.right s) =ᵐ[μ] _
    filter_upwards [hA u D, hB u D, hu,
      (intervalSobolev_base_ac μ r hr D.left D.right s).ae_eq
        (Lp.coeFn_add ((A u).val D) ((B u).val D))] with x hAx hBx hux hx
    rw [hx, Pi.add_apply, hAx, hBx]
    by_cases h : 0 ≤ r x
    · rw [indicator_of_notMem (fun h' : x ∈ r ⁻¹' Ico l 0 ↦ h'.2.not_ge h),
        indicator_of_mem (show x ∈ r ⁻¹' Ici 0 from h), zero_add]
    · rw [indicator_of_notMem (show x ∉ r ⁻¹' Ici 0 from h), add_zero]
      by_cases hlx : l ≤ r x
      · rw [indicator_of_mem (show x ∈ r ⁻¹' Ico l 0 from ⟨hlx, lt_of_not_ge h⟩)]
      · rw [indicator_of_notMem (fun hx' : x ∈ r ⁻¹' Ico l 0 ↦ hlx hx'.1),
          ← indicator_of_notMem (show x ∉ r ⁻¹' Ici l from hlx), ← hux]
  have hPQ : LeftInverse P Q := by
    rintro ⟨u, v⟩
    have hu := ((modulatedIntervalSobolev_support_iff m hm I s measurableSet_Icc _).mp u.property).2
    have hv := ((modulatedIntervalSobolev_support_iff m hm I s measurableSet_Ici _).mp v.property).2
    apply Prod.ext
    · apply Subtype.ext
      funext D
      apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
      change ((A (Q (u,v))).val D : G → ℂ) =ᵐ[μ] u.val D
      filter_upwards [hA (Q (u,v)) D, hu D, hv D, hzero,
        (intervalSobolev_base_ac μ r hr D.left D.right s).ae_eq
          (Lp.coeFn_add (u.val D) (v.val D))] with x hAx hux hvx hx₀ hx
      rw [hAx]
      by_cases h : x ∈ r ⁻¹' Ico l 0
      · have hno : x ∉ r ⁻¹' Ici (0 : ℝ) := h.2.not_ge
        rw [indicator_of_mem h]
        change (u.val D + v.val D) x = u.val D x
        rw [hx, Pi.add_apply, hvx, indicator_of_notMem hno, add_zero]
      · rw [indicator_of_notMem h, hux, indicator_of_notMem
          (fun hx' : x ∈ r ⁻¹' Icc l 0 ↦ h ⟨hx'.1, lt_of_le_of_ne hx'.2 hx₀⟩)]
    · apply Subtype.ext
      funext D
      apply Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ?_)
      change ((B (Q (u,v))).val D : G → ℂ) =ᵐ[μ] v.val D
      filter_upwards [hB (Q (u,v)) D, hu D, hv D, hzero,
        (intervalSobolev_base_ac μ r hr D.left D.right s).ae_eq
          (Lp.coeFn_add (u.val D) (v.val D))] with x hBx hux hvx hx₀ hx
      rw [hBx]
      by_cases h : x ∈ r ⁻¹' Ici (0 : ℝ)
      · have hno : x ∉ r ⁻¹' Icc l 0 := fun h' ↦ hx₀ (le_antisymm h'.2 h)
        rw [indicator_of_mem h]
        change (u.val D + v.val D) x = v.val D x
        rw [hx, Pi.add_apply, hux, indicator_of_notMem hno, zero_add]
      · rw [indicator_of_notMem h, hvx, indicator_of_notMem h]
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hQP hPQ, fun u D ↦ ⟨hA u D, hB u D⟩⟩

/-- On the positive half-line each enlarged base weight is bounded by a singleton weight
from the original base. Restriction and this extension preserve the same Haar class. -/
private theorem modulatedIntervalSobolev_positive_support (I J : Set ℝ) (hconnI : OrdConnected I)
    (hconnJ : OrdConnected J) (hne : I.Nonempty) (hIJ : I ⊆ J) (hJ : ∀ d ∈ J, ∃ c ∈ I, d ≤ c)
    (s : ℝ) (hs : 0 ≤ s) :
    let μ := canonicalModulatedHaar m hm
    let r := logModule m
    let W (S : Set ℝ) :=
      sobolevFamilySupport μ (modulatedIntervalSobolevFamily m hm S s) (r ⁻¹' Ici 0)
    ∃ e : W I ≃L[ℂ] W J, ∀ u D E,
      ((e u).val E : G → ℂ) =ᵐ[μ] u.val D := by
  intro μ r W
  let U := r ⁻¹' Ici (0 : ℝ)
  have hr : Measurable r := (sobolev_log_proper m hm).continuous.measurable
  let ν (S : Set ℝ) (D : SobolevSubinterval S) :=
    intervalSobolevMeasure μ r D.left D.right s
  have hW (S : Set ℝ) (u : W S) :=
    (modulatedIntervalSobolev_support_iff m hm S s (U := Ici 0) measurableSet_Ici _).mp u.property
  have hrep (S : Set ℝ) (u : W S) (D E : SobolevSubinterval S) :
      (u.val D : G → ℂ) =ᵐ[μ] u.val E :=
    intervalSobolev_family_ae_eq μ r hr _ _ ⟨u.val, (hW S u).1⟩ D E
  have hD (D : SobolevSubinterval J) : ∃ c ∈ I, D.right ≤ c :=
    hJ D.right (D.subset (right_mem_Icc.mpr D.ordered))
  choose c hc hcd using hD
  let S (D : SobolevSubinterval J) : SobolevSubinterval I :=
    ⟨c D, c D, le_rfl, fun x hx ↦ (le_antisymm hx.2 hx.1 : x = c D).symm ▸ hc D⟩
  have hR (D : SobolevSubinterval J) : ∃ R : Lp ℂ 2 (ν I (S D)) →L[ℂ] Lp ℂ 2 (ν J D),
      ∀ f, (R f : G → ℂ) =ᵐ[μ] U.indicator (f : G → ℂ) := by
    let χ := U.indicator (fun _ : G ↦ (1 : ℂ))
    obtain ⟨R, hR⟩ := weightedL2_multiply μ
      ((continuous_intervalSobolevDensity' (c D) (c D) s).measurable.comp hr)
      ((continuous_intervalSobolevDensity' D.left D.right s).measurable.comp hr)
      (fun x ↦ intervalSobolevDensity_pos _ _ _ (r x))
      (fun x ↦ intervalSobolevDensity_pos _ _ _ (r x)) χ
      (measurable_const.indicator (hr measurableSet_Ici)) (fun x ↦ by
        by_cases hx : x ∈ U
        · have hx' : 0 ≤ r x := hx
          simp only [χ, indicator_of_mem hx, norm_one, one_pow, one_mul]
          change intervalSobolevDensity D.left D.right s (r x) ≤ intervalSobolevDensity (c D) (c D) s (r x)
          rw [intervalSobolevDensity, intervalSobolevDensity, max_self]
          have hleft : 2 * D.left ≤ 2 * c D := by linarith [D.ordered, hcd D]
          have hright : 2 * D.right ≤ 2 * c D := by linarith [hcd D]
          exact mul_le_mul_of_nonneg_right (max_le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hleft hx'))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hright hx')))
            (Real.rpow_nonneg (by positivity) _)
        · simp only [χ, indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, zero_mul]
          exact (intervalSobolevDensity_pos _ _ _ (r x)).le)
    refine ⟨R, fun f ↦ (hR f).2.mono fun x hx ↦ ?_⟩
    change R f x = f x * U.indicator (fun _ ↦ (1 : ℂ)) x at hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, mul_one] at hx
      rw [indicator_of_mem h]
      exact hx
    · rw [indicator_of_notMem h, mul_zero] at hx
      rw [indicator_of_notMem h]
      exact hx
  choose R hR using hR
  let T := ContinuousLinearMap.pi fun D ↦ (R D).comp ((ContinuousLinearMap.proj (S D)).comp (W I).subtypeL)
  have hT (u : W I) (D : SobolevSubinterval J) (E : SobolevSubinterval I) :
      (T u D : G → ℂ) =ᵐ[μ] u.val E :=
    (hR D _).trans (((hW I u).2 (S D)).symm.trans (hrep I u (S D) E))
  have hTin (u : W I) : T u ∈ W J := by
    let D₀ := Classical.choice (show Nonempty (SobolevSubinterval I) from by
      obtain ⟨x,hx⟩ := hne
      exact ⟨⟨x,x,le_rfl,fun y hy ↦ (le_antisymm hy.2 hy.1 : y = x).symm ▸ hx⟩⟩)
    apply (modulatedIntervalSobolev_support_iff m hm J s measurableSet_Ici _).mpr
    refine ⟨modulatedIntervalSobolev_mem_of_compatible m hm J hconnJ (hne.mono hIJ) s hs _ (fun D E ↦
      (hT u D D₀).trans (hT u E D₀).symm), fun D ↦ ?_⟩
    filter_upwards [hT u D D₀, (hW I u).2 D₀] with x hx hux
    change T u D x = U.indicator (T u D : G → ℂ) x
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hux ⊢
      exact hx.trans hux
  let d (D : SobolevSubinterval I) : SobolevSubinterval J :=
    ⟨D.left,D.right,D.ordered,D.subset.trans hIJ⟩
  let V := ContinuousLinearMap.pi fun D ↦ (ContinuousLinearMap.proj (d D)).comp (W J).subtypeL
  have hVin (v : W J) : V v ∈ W I :=
    (modulatedIntervalSobolev_support_iff m hm I s measurableSet_Ici _).mpr
      ⟨modulatedIntervalSobolev_mem_of_compatible m hm I hconnI hne s hs _ (fun D E ↦ hrep J v (d D) (d E)),
        fun D ↦ (hW J v).2 (d D)⟩
  let P := T.codRestrict (W J) hTin
  let Q := V.codRestrict (W I) hVin
  have hQP : LeftInverse Q P := fun u ↦ Subtype.ext (funext fun D ↦
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq (hT u (d D) D)))
  have hPQ : LeftInverse P Q := fun v ↦ Subtype.ext (funext fun D ↦
    Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq
      ((hT (Q v) D (S D)).trans (hrep J v (d (S D)) D))))
  exact ⟨ContinuousLinearEquiv.equivOfInverse P Q hQP hPQ, fun u D E ↦ hT u E D⟩

/-- A nonzero kernel factor in a product representative forces the radial factor to
belong to the corresponding weighted L² space. -/
private theorem modulatedIntervalSobolev_radial_memLp (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (a b s : ℝ) (u : ModulatedIntervalSobolev m hm a b s)
    (f : ℝ → ℂ) (hf : Measurable f) (g : Lp ℂ 2 μ₁) (hg : g ≠ 0)
    (hu : (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
      fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) :
    MemLp f 2 (intervalSobolevMeasure volume id a b s) := by
  let ρ := intervalSobolevDensity a b s
  let η := intervalSobolevMeasure volume id a b s
  let hρ := continuous_intervalSobolevDensity' a b s
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  let : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  obtain ⟨e, hecomp, _, _, hw⟩ := sobolevSplit_log_coordinates m hm τ hτ μ₁ hμ₁ ρ hρ
  let δ := (MeasurableEquiv.refl K).prodCongr sobolevLogEquiv.toMeasurableEquiv
  have hδ : MeasurePreserving δ (μ₁.prod volume) (μ₁.prod positiveRealHaar) :=
    (MeasurePreserving.id μ₁).prod sobolevLogEquiv_preserving
  have hreal : (u : G → ℂ) ∘ e =ᵐ[μ₁.prod volume] fun p ↦ f p.2 * g p.1 := by
    filter_upwards [hδ.quasiMeasurePreserving.ae hu] with p hp
    change u ((p.1 : G) * τ (sobolevLogEquiv p.2)) =
      f (Real.log ((sobolevLogEquiv p.2).val : ℝ)) * g p.1 at hp
    rwa [sobolevLogEquiv_log, ← hecomp] at hp
  have habs : μ₁.prod η ≪ μ₁.prod volume := by
    rw [show μ₁.prod η = _ from prod_withDensity_right (μ := μ₁) (ν := volume) hρ.measurable.ennreal_ofReal]
    exact withDensity_absolutelyContinuous _ _
  have hprod : MemLp (fun p : K × ℝ ↦ f p.2 * g p.1) 2 (μ₁.prod η) :=
    ((Lp.memLp u).comp_measurePreserving hw).ae_eq (habs.ae_eq hreal)
  obtain ⟨y, hy, hy₀⟩ : ∃ y : K, Integrable (fun x ↦ ‖f x * g y‖ ^ 2) η ∧ g y ≠ 0 := by
    by_contra! h
    apply hg
    apply Lp.ext
    filter_upwards [hprod.norm.integrable_sq.prod_right_ae, Lp.coeFn_zero ℂ 2 μ₁] with y hy h0
    exact (h y hy).trans h0.symm
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  refine (hy.const_mul (‖g y‖ ^ 2)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  change (‖g y‖ ^ 2)⁻¹ * ‖f x * g y‖ ^ 2 = ‖f x‖ ^ 2
  rw [norm_mul, mul_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy₀)), mul_one]

/-- A continuous linear condition on a tensor family is determined by the elementary
tensors that generate the family. -/
private theorem sobolevHilbertTensorFamily_mem_of_tmul {ι : Type*} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (A : Submodule ℂ (∀ i, V i)) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (P : sobolevHilbertTensorFamily A E →L[ℂ] Y) (B : Submodule ℂ Y) (hB : IsClosed (B : Set Y))
    (hP : ∀ (v : A) (g : E) (u : sobolevHilbertTensorFamily A E), (∀ i, u.val i = ↑(v.val i ⊗ₜ[ℂ] g)) → P u ∈ B)
    (u : sobolevHilbertTensorFamily A E) : P u ∈ B := by
  let H := sobolevHilbertTensorFamily A E
  let C := B.comap P.toLinearMap
  let D := C.map H.subtype
  have hC : IsClosed (C : Set H) := hB.preimage P.continuous
  have hD : IsClosed (D : Set (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E))) := by
    change IsClosed (Subtype.val '' (C : Set H))
    have hH : IsClosed (H : Set (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E))) :=
      Submodule.isClosed_topologicalClosure _
    exact hH.isClosedEmbedding_subtypeVal.isClosedMap (C : Set H) hC
  have h : H ≤ D := by
    apply Submodule.topologicalClosure_minimal _ _ hD
    apply Submodule.span_le.mpr
    rintro w ⟨v, g, hw⟩
    let w' : H := ⟨w, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, g, hw⟩)⟩
    exact ⟨w', hP v g w' hw, rfl⟩
  obtain ⟨w, hw, he⟩ := h u.property
  exact (Subtype.ext he : w = u) ▸ hw

/-- Restrict a continuous equivalence between subspaces to two smaller subspaces
when its graph identifies them. -/
private theorem sobolev_restrict_equiv {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (A A₀ : Submodule ℂ X) (B B₀ : Submodule ℂ Y) (T : A ≃L[ℂ] B)
    (hA : A₀ ≤ A)
    (hfor : ∀ u : A, u.val ∈ A₀ → (T u).val ∈ B₀)
    (hback : ∀ v : B₀, ∃ u : A, u.val ∈ A₀ ∧ (T u).val = v.val) :
    ∃ R : A₀ ≃L[ℂ] B₀, ∀ u, (R u).val = (T ⟨u.val, hA u.property⟩).val := by
  let i := A₀.subtypeL.codRestrict A fun u ↦ hA u.property
  let j := B₀.subtypeL.codRestrict B fun v ↦ by
    obtain ⟨u, _, he⟩ := hback v
    change v.val ∈ B
    exact he ▸ (T u).property
  let F := (B.subtypeL.comp (T.toContinuousLinearMap.comp i)).codRestrict B₀ fun u ↦
    hfor (i u) u.property
  let G := (A.subtypeL.comp (T.symm.toContinuousLinearMap.comp j)).codRestrict A₀ fun v ↦ by
    obtain ⟨u, hu, he⟩ := hback v
    have h : T u = j v := Subtype.ext he
    change (T.symm (j v)).val ∈ A₀
    rwa [← h, T.symm_apply_apply]
  have hGF : LeftInverse G F := by
    intro u
    apply Subtype.ext
    have h : j (F u) = T (i u) := Subtype.ext rfl
    change (T.symm (j (F u))).val = u.val
    rw [h, T.symm_apply_apply]
    rfl
  have hFG : LeftInverse F G := by
    intro v
    apply Subtype.ext
    have h : i (G v) = T.symm (j v) := Subtype.ext rfl
    change (T (i (G v))).val = v.val
    rw [h, T.apply_symm_apply]
    rfl
  exact ⟨ContinuousLinearEquiv.equivOfInverse F G hGF hFG, fun _ ↦ rfl⟩

/-- Intertwining the two cutoffs on elementary tensors identifies the closed
supported subspaces. -/
private theorem sobolevHilbertTensorFamily_restrict {ι : Type*} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A W : Submodule ℂ X) (B B₀ : Submodule ℂ (∀ i, V i))
    (P : A ≃L[ℂ] sobolevHilbertTensorFamily B E)
    (C : A →L[ℂ] A) (Cₛ : B → B₀) (hW : IsClosed (W : Set X)) (hWA : W ≤ A) (hB : B₀ ≤ B)
    (hC : ∀ u : A, (C u).val ∈ W) (hfix : ∀ u : A, u.val ∈ W → C u = u)
    (hCₛ : ∀ v : B₀, Cₛ ⟨v.val, hB v.property⟩ = v)
    (hprod : ∀ (v : B) (w : E) (u : A), (∀ i, (P u).val i = ↑(v.val i ⊗ₜ[ℂ] w)) →
      ∀ i, (P (C u)).val i = ↑((Cₛ v).val i ⊗ₜ[ℂ] w)) :
    ∃ R : W ≃L[ℂ] sobolevHilbertTensorFamily B₀ E, ∀ u,
      (R u).val = (P ⟨u.val, hWA u.property⟩).val := by
  let Y := sobolevHilbertTensorFamily B E
  let Y₀ := sobolevHilbertTensorFamily B₀ E
  let F := Y.subtypeL.comp P.toContinuousLinearMap
  have hFcut (u : A) : F (C u) ∈ Y₀ := by
    have hmem : F (C (P.symm (P u))) ∈ Y₀ := by
      refine sobolevHilbertTensorFamily_mem_of_tmul B E
        (F.comp (C.comp P.symm.toContinuousLinearMap)) Y₀ (Submodule.isClosed_topologicalClosure _) ?_ (P u)
      intro v w t ht
      apply Submodule.le_topologicalClosure _
      apply Submodule.subset_span
      refine ⟨Cₛ v, w, ?_⟩
      exact hprod v w (P.symm t) (fun i ↦ by rw [P.apply_symm_apply]; exact ht i)
    simpa only [P.symm_apply_apply] using hmem
  have hfor (u : A) (hu : u.val ∈ W) : (P u).val ∈ Y₀ := hfix u hu ▸ hFcut u
  let Z := (W.comap A.subtype).map F.toLinearMap
  have hZ : IsClosed (Z : Set (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E))) := by
    have hclosed : IsClosed ((W.comap A.subtype : Submodule ℂ A) : Set A) :=
      hW.preimage continuous_subtype_val
    change IsClosed ((fun x : A ↦ (P x).val) '' ((W.comap A.subtype : Submodule ℂ A) : Set A))
    rw [← Set.image_image Subtype.val (⇑P) ((W.comap A.subtype : Submodule ℂ A) : Set A)]
    have hY : IsClosed (Y : Set (∀ i, UniformSpace.Completion (V i ⊗[ℂ] E))) :=
      Submodule.isClosed_topologicalClosure _
    exact hY.isClosedEmbedding_subtypeVal.isClosedMap _ (P.toHomeomorph.isClosedMap _ hclosed)
  have honto : Y₀ ≤ Z := by
    apply Submodule.topologicalClosure_minimal _ _ hZ
    apply Submodule.span_le.mpr
    rintro t ⟨v, w, ht⟩
    let v' : B := ⟨v.val, hB v.property⟩
    let t' : Y := ⟨t, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v', w, ht⟩)⟩
    let u := P.symm t'
    have he (i : ι) : (P u).val i = ↑(v'.val i ⊗ₜ[ℂ] w) := by
      change (P (P.symm t')).val i = _
      rw [P.apply_symm_apply]
      exact ht i
    refine ⟨C u, hC u, funext fun i ↦ ?_⟩
    change (P (C u)).val i = t i
    rw [hprod v' w u he i, hCₛ v, ht]
  exact sobolev_restrict_equiv A W Y Y₀ P hWA hfor fun v ↦ honto v.property

/-- The split chart sends probability Haar times positive-real Haar to canonical Haar. -/
private theorem sobolevSplit_measurePreserving (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [mK : MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1) :
    MeasurePreserving (fun p : K × ℝ≥0ˣ ↦ (p.1 : G) * τ p.2)
      (μ₁.prod positiveRealHaar) (canonicalModulatedHaar m hm) := by
  have hmK : mK = Subtype.instMeasurableSpace := by
    apply Eq.trans (BorelSpace.measurable_eq (α := K))
    let : MeasurableSpace K := Subtype.instMeasurableSpace
    exact (BorelSpace.measurable_eq (α := K)).symm
  subst mK
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let e := (sobolevSplitEquiv m τ hτ).toMeasurableEquiv
  exact ⟨e.measurable, (canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ hμ₁).symm⟩

/-- Identify two physical representatives using their tensor coordinates, then
apply the formula for the cutoff to either representative. -/
private theorem sobolev_tensor_cutoff_intertwines {ι : Type*} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : Submodule ℂ (∀ i, V i)) (P : X ≃L[ℂ] sobolevHilbertTensorFamily B E)
    (C : X →L[ℂ] X) (u x : X) (v v' : B) (w : E)
    (hu : ∀ i, (P u).val i = ↑(v.val i ⊗ₜ[ℂ] w))
    (hx : ∀ i, (P x).val i = ↑(v.val i ⊗ₜ[ℂ] w))
    (hcx : ∀ i, (P (C x)).val i = ↑(v'.val i ⊗ₜ[ℂ] w)) :
    ∀ i, (P (C u)).val i = ↑(v'.val i ⊗ₜ[ℂ] w) := by
  have he : x = u := P.injective (Subtype.ext (funext fun i ↦ (hx i).trans (hu i).symm))
  simpa only [he] using hcx

/-- A radial indicator can be applied to either the product or its radial factor. -/
private theorem sobolev_cutoff_product_ae {F X T : Type*}
    [MeasurableSpace F] [MeasurableSpace X] [MeasurableSpace T]
    (μ : Measure X) (ν : Measure F) (η : Measure T) (c : F × T → X)
    (r : X → ℝ) (l : T → ℝ) (hp : MeasurePreserving c (ν.prod η) μ)
    (hlog : ∀ p, r (c p) = l p.2) (U : Set ℝ)
    (u u' : X → ℂ) (f f' : ℝ → ℂ) (g : F → ℂ)
    (hu : (fun p ↦ u (c p)) =ᵐ[ν.prod η] fun p ↦ f (l p.2) * g p.1)
    (hu' : u' =ᵐ[μ] (r ⁻¹' U).indicator u)
    (hf' : (fun p : F × T ↦ f' (l p.2)) =ᵐ[ν.prod η] fun p ↦ U.indicator f (l p.2)) :
    (fun p ↦ u' (c p)) =ᵐ[ν.prod η] fun p ↦ f' (l p.2) * g p.1 := by
  filter_upwards [hp.quasiMeasurePreserving.ae hu', hu, hf'] with p hp hq hf
  change u' (c p) = (r ⁻¹' U).indicator u (c p) at hp
  rw [hp, hf]
  by_cases h : l p.2 ∈ U
  · have hc : c p ∈ r ⁻¹' U := by
      change r (c p) ∈ U
      rwa [hlog]
    rw [indicator_of_mem hc, indicator_of_mem h]
    exact hq
  · have hc : c p ∉ r ⁻¹' U := by
      change r (c p) ∉ U
      rwa [hlog]
    rw [indicator_of_notMem hc, indicator_of_notMem h, zero_mul]

/-- The group cutoff acts on elementary tensors by applying the cutoff to their scalar
factor. This identifies the supported group space with the supported tensor family. -/
private theorem modulatedIntervalSobolev_tensor_support (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (U : Set ℝ) (hU : MeasurableSet U)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E) :
    let W := sobolevFamilySupport (canonicalModulatedHaar m hm) (modulatedIntervalSobolevFamily m hm I s)
      (logModule m ⁻¹' U)
    let V₀ := sobolevFamilySupport volume (scalarIntervalSobolevFamily I s) U
    ∃ P₀ : W ≃L[ℂ] sobolevHilbertTensorFamily V₀ E,
      ∀ (u : W) (v : V₀) (g : Lp ℂ 2 μ₁),
        (∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
          fun p ↦ v.val D (Real.log (p.2.val : ℝ)) * g p.1) →
        ∀ D, (P₀ u).val D = ↑(v.val D ⊗ₜ[ℂ] Q g) := by
  intro W V₀
  let μ := canonicalModulatedHaar m hm
  let r := logModule m
  let X := modulatedIntervalSobolevFamily m hm I s
  let V := scalarIntervalSobolevFamily I s
  let c (p : K × ℝ≥0ˣ) := (p.1 : G) * τ p.2
  let l (t : ℝ≥0ˣ) := Real.log (t.val : ℝ)
  have hpres : MeasurePreserving c (μ₁.prod positiveRealHaar) μ :=
    sobolevSplit_measurePreserving m hm τ hτ μ₁ hμ₁
  have hlog (p : K × ℝ≥0ˣ) : r (c p) = l p.2 := by
    change Real.log ((m ((p.1 : G) * τ p.2)).val : ℝ) = _
    rw [map_mul, show m (p.1 : G) = 1 from p.1.property, one_mul, hτ]
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  have hr : Measurable r := (sobolev_log_proper m hm).continuous.measurable
  let hTensor := modulatedIntervalSobolev_tensor_of_unitary m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs E Q
  let P := hTensor.choose
  let hP := hTensor.choose_spec
  let hCut := modulatedIntervalSobolev_cutoff_operator m hm I hconn hne s hs (r ⁻¹' U) (hr hU)
  let C : X →L[ℂ] X := hCut.choose
  let hC := hCut.choose_spec
  let hCutₛ := scalarIntervalSobolev_cutoff_operator I hconn hne s hs U hU
  let Cₛ : V →L[ℂ] V := hCutₛ.choose
  let hCₛ := hCutₛ.choose_spec
  have hW := modulatedIntervalSobolev_support_iff m hm I s hU
  have hV₀ := scalarIntervalSobolev_support_iff I s hU
  have hWX : W ≤ X := fun u hu ↦ ((hW u).mp hu).1
  let j : V₀ → V := fun v ↦ ⟨v.val, ((hV₀ v.val).mp v.property).1⟩
  let Rep (u : X) (v : V) (g : Lp ℂ 2 μ₁) :=
    ∀ D, (fun p : K × ℝ≥0ˣ ↦ u.val D (c p)) =ᵐ[μ₁.prod positiveRealHaar]
      fun p ↦ v.val D (l p.2) * g p.1
  have hexists (v : V) (g : Lp ℂ 2 μ₁) : ∃ u : X, Rep u v g := by
    choose u hu using fun D : SobolevSubinterval I ↦
      modulatedIntervalSobolev_elementary m hm τ hτ μ₁ hμ₁ D.left D.right s (v.val D) g
    exact ⟨⟨u, modulatedIntervalSobolev_mem_of_tensor_rep m hm τ hτ μ₁ hμ₁ I hconn hne s hs u v g hu⟩, hu⟩
  have hCW (u : X) : (C u).val ∈ W := by
    apply (hW _).mpr
    refine ⟨(C u).property, fun D ↦ ?_⟩
    filter_upwards [hC u D] with x hx
    by_cases h : x ∈ r ⁻¹' U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hx ⊢
      exact hx
  have hCV (v : V) : (Cₛ v).val ∈ V₀ := by
    apply (hV₀ _).mpr
    refine ⟨(Cₛ v).property, fun D ↦ ?_⟩
    filter_upwards [hCₛ v D] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hx ⊢
      exact hx
  have hcut (u : X) (v v' : V) (g : Lp ℂ 2 μ₁) (hu : Rep u v g)
      (hv : ∀ D, (v'.val D : ℝ → ℂ) =ᵐ[volume] U.indicator (v.val D : ℝ → ℂ)) :
      Rep (C u) v' g := fun D ↦
    sobolev_cutoff_product_ae μ μ₁ positiveRealHaar c r l hpres hlog U
      (u.val D) ((C u).val D) (v.val D) (v'.val D) g (hu D) (hC u D)
      ((Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae (sobolevLog_ae (hv D)))
  let C' (v : V) : V₀ := ⟨(Cₛ v).val, hCV v⟩
  have hfix (u : X) (hu : u.val ∈ W) : C u = u := by
    apply Subtype.ext
    funext D
    exact Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq ((hC u D).trans (((hW _).mp hu).2 D).symm))
  have hfix' (v : V₀) : C' (j v) = v := by
    apply Subtype.ext
    funext D
    exact Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq
      ((hCₛ (j v) D).trans (((hV₀ _).mp v.property).2 D).symm))
  have hprod (v : V) (w : E) (u : X) (hu : ∀ D, (P u).val D = ↑(v.val D ⊗ₜ[ℂ] w)) :
      ∀ D, (P (C u)).val D = ↑((C' v).val D ⊗ₜ[ℂ] w) := by
    let hx := hexists v (Q.symm w)
    let x : X := hx.choose
    have hxP := hP x v (Q.symm w) hx.choose_spec
    have hcxP := hP (C x) (j (C' v)) (Q.symm w) (hcut x v (j (C' v)) _ hx.choose_spec (hCₛ v))
    simp only [Q.apply_symm_apply] at hxP hcxP
    exact sobolev_tensor_cutoff_intertwines E V P C u x v (j (C' v)) w hu hxP hcxP
  have hWV : V₀ ≤ V := fun v hv ↦ ((hV₀ v).mp hv).1
  have hclosed : IsClosed (W : Set (∀ D : SobolevSubinterval I,
      ModulatedIntervalSobolev m hm D.left D.right s)) := Submodule.isClosed_topologicalClosure _
  let R := sobolevHilbertTensorFamily_restrict E X W V V₀ P C C' hclosed hWX hWV hCW hfix hfix' hprod
  let Q₀ : W ≃L[ℂ] sobolevHilbertTensorFamily V₀ E := R.choose
  refine ⟨Q₀, ?_⟩
  intro u v g hu D
  have hh := hP (⟨u.val, hWX u.property⟩ : X) (j v) g hu D
  exact (congrFun (R.choose_spec u) D).trans hh

/-- A product representative with nonzero kernel factor inherits radial support. -/
private theorem modulatedIntervalSobolev_radial_support (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (U : Set ℝ) (u : G → ℂ) (f : ℝ → ℂ) (g : Lp ℂ 2 μ₁) (hg : g ≠ 0)
    (hs : u =ᵐ[canonicalModulatedHaar m hm] (logModule m ⁻¹' U).indicator u)
    (hu : (fun p : K × ℝ≥0ˣ ↦ u ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
      fun p ↦ f (Real.log (p.2.val : ℝ)) * g p.1) :
    f =ᵐ[volume] U.indicator f := by
  let c (p : K × ℝ≥0ˣ) := (p.1 : G) * τ p.2
  let r := logModule m
  let l (t : ℝ≥0ˣ) := Real.log (t.val : ℝ)
  let : IsProbabilityMeasure μ₁ := ⟨hμ₁⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  have hp := sobolevSplit_measurePreserving m hm τ hτ μ₁ hμ₁
  have hlog (p : K × ℝ≥0ˣ) : r (c p) = l p.2 := by
    change Real.log ((m ((p.1 : G) * τ p.2)).val : ℝ) = _
    rw [map_mul, show m (p.1 : G) = 1 from p.1.property, one_mul, hτ]
  have h : ∀ᵐ p : K × ℝ≥0ˣ ∂μ₁.prod positiveRealHaar, f (l p.2) * g p.1 =
      U.indicator f (l p.2) * g p.1 := by
    filter_upwards [hp.quasiMeasurePreserving.ae hs, hu] with p hs' hu'
    change u (c p) = (r ⁻¹' U).indicator u (c p) at hs'
    change u (c p) = f (l p.2) * g p.1 at hu'
    by_cases h : l p.2 ∈ U
    · rw [indicator_of_mem h]
    · have hc : c p ∉ r ⁻¹' U := by
        change r (c p) ∉ U
        rwa [hlog]
      rw [indicator_of_notMem hc] at hs'
      rw [indicator_of_notMem h, zero_mul, ← hu', hs']
  obtain ⟨y, hy, hy₀⟩ : ∃ y : K,
      (∀ᵐ t ∂positiveRealHaar, f (l t) * g y = U.indicator f (l t) * g y) ∧ g y ≠ 0 := by
    by_contra! h'
    apply hg
    apply Lp.ext
    filter_upwards [Measure.ae_ae_of_ae_prod h, Lp.coeFn_zero ℂ 2 μ₁] with y hy h0
    exact (h' y hy).trans h0.symm
  filter_upwards [sobolevLogEquiv_preserving.quasiMeasurePreserving.ae hy] with x hx
  change f (Real.log ((sobolevLogEquiv x).val : ℝ)) * g y =
    U.indicator f (Real.log ((sobolevLogEquiv x).val : ℝ)) * g y at hx
  rw [sobolevLogEquiv_log] at hx
  exact mul_right_cancel₀ hy₀ hx

/-- The line twists and endpoint untwists also transport the supported tensor families. -/
private theorem scalarIntervalSobolev_mellin_support_tensor (I : Set ℝ) (hI : IsClosed I)
    (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (U : Set ℝ) (hU : MeasurableSet U)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    let V₀ := sobolevFamilySupport volume (scalarIntervalSobolevFamily I s) U
    let H₀ := sobolevFamilySupport volume (hardySobolevIntervalTraces I s) U
    ∃ (S : V₀ ≃L[ℂ] H₀) (T : sobolevHilbertTensorFamily V₀ E ≃L[ℂ] sobolevHilbertTensorFamily H₀ E),
      IsSobolevFamilyMellin S ∧
      ∀ (v : V₀) (w : E) (u : sobolevHilbertTensorFamily V₀ E), (∀ D, u.val D = ↑(v.val D ⊗ₜ[ℂ] w)) →
        ∀ σ, (T u).val σ = ↑((S v).val σ ⊗ₜ[ℂ] w) := by
  intro V₀ H₀
  let h := scalarIntervalSobolev_mellin_support I hI hconn hne s hs U hU
  let S := h.choose
  let hS := h.choose_spec
  let A := intervalSobolev_mellin_tensor_forward_on s E V₀ H₀ S hS
  let B := intervalSobolev_mellin_tensor_backward_on s E V₀ H₀ S hS
  let T := sobolevHilbertTensorFamily_transport V₀ H₀ E S A.choose B.choose A.choose_spec B.choose_spec
  exact ⟨S, T.choose, hS, T.choose_spec⟩

/-- The supported group Mellin map is the composition of the supported compact
Fourier and radial Mellin tensor identifications. -/
private theorem modulatedIntervalSobolev_mellin_support (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s)
    (U : Set ℝ) (hU : MeasurableSet U) :
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))
    let W := sobolevFamilySupport (canonicalModulatedHaar m hm) (modulatedIntervalSobolevFamily m hm I s)
      (logModule m ⁻¹' U)
    let H := sobolevFamilySupport volume (hardySobolevIntervalTraces I s) U
    ∃ M : W ≃L[ℂ] sobolevHilbertTensorFamily H E, IsSplitSobolevFamilyMellin m hm τ μ₁ M := by
  intro E W H
  let V := scalarIntervalSobolevFamily I s
  let V₀ := sobolevFamilySupport volume V U
  let hFourier := sobolev_compact_positive_fourier m hm μ₁ hμ₁
  let Q : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] E := hFourier.choose
  let hQ := hFourier.choose_spec
  let hGroup := modulatedIntervalSobolev_tensor_support m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs U hU E Q
  let hScalar := scalarIntervalSobolev_mellin_support_tensor I hI hconn hne s hs U hU E
  let P := hGroup.choose
  let S := hScalar.choose
  let T := hScalar.choose_spec.choose
  have hS := hScalar.choose_spec.choose_spec.1
  have hT := hScalar.choose_spec.choose_spec.2
  refine ⟨P.trans T, fun u f g hg hf hu σ ↦ ?_⟩
  let b := hne.choose
  have hb : b ∈ I := hne.choose_spec
  let D₀ : SobolevSubinterval I := ⟨b, b, le_rfl, fun x hx ↦
    (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
  have hWs := ((modulatedIntervalSobolev_support_iff m hm I s hU u.val).mp u.property).2 D₀
  have hfs := modulatedIntervalSobolev_radial_support m hm τ hτ μ₁ hμ₁ U (u.val D₀) f g hg hWs (hu D₀)
  have hmem (D : SobolevSubinterval I) := modulatedIntervalSobolev_radial_memLp m hm τ hτ μ₁ hμ₁
    D.left D.right s (u.val D) f hf g hg (hu D)
  let v (D : SobolevSubinterval I) := (hmem D).toLp f
  have hv (D : SobolevSubinterval I) : (v D : ℝ → ℂ) =ᵐ[volume] f :=
    (intervalSobolev_base_ac volume id measurable_id D.left D.right s).ae_eq (hmem D).coeFn_toLp
  have hV : v ∈ V := scalarIntervalSobolev_mem_of_compatible I hconn hne s hs v
    (fun D F ↦ (hv D).trans (hv F).symm)
  let v₀ : V₀ := ⟨v, (scalarIntervalSobolev_support_iff I s hU v).mpr ⟨hV, fun D ↦ by
    filter_upwards [hv D, hfs] with x hx hsx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h] at hsx ⊢
      exact hx.trans hsx⟩⟩
  have hrep (D : SobolevSubinterval I) :
      (fun p : K × ℝ≥0ˣ ↦ u.val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        fun p ↦ v₀.val D (Real.log (p.2.val : ℝ)) * g p.1 := by
    refine (hu D).trans ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := positiveRealHaar)).ae
      (sobolevLog_ae (hv D))] with p hp
    exact congrArg (· * g p.1) hp.symm
  exact ⟨(S v₀).val σ, Q g, (hS v₀ σ D₀).trans ((hv D₀).mono fun x hx ↦
    congrArg ((Real.exp (σ * x) : ℂ) * ·) hx), hQ g, hT v₀ (Q g) (P u) (hGroup.choose_spec u v₀ g hrep) σ⟩

/-- A change of base that preserves the Haar class also preserves the elementary
Mellin formula. -/
private theorem modulatedIntervalSobolev_mellin_rebase (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    {I J : Set ℝ} {s : ℝ}
    {A : Submodule ℂ (∀ D : SobolevSubinterval I, ModulatedIntervalSobolev m hm D.left D.right s)}
    {B : Submodule ℂ (∀ D : SobolevSubinterval J, ModulatedIntervalSobolev m hm D.left D.right s)}
    {H : Submodule ℂ (J → CompactIntervalSobolev volume id 0 0 s)}
    (hne : I.Nonempty)
    (he : ∃ e : A ≃L[ℂ] B, ∀ u (D : SobolevSubinterval I) (F : SobolevSubinterval J),
      ((e u).val F : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] u.val D)
    (hT : ∃ T : B ≃L[ℂ] sobolevHilbertTensorFamily H (Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))),
      IsSplitSobolevFamilyMellin m hm τ μ₁ T) :
    ∃ T : A ≃L[ℂ] sobolevHilbertTensorFamily H (Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))),
      IsSplitSobolevFamilyMellin m hm τ μ₁ T := by
  obtain ⟨e, he⟩ := he
  obtain ⟨T, hT⟩ := hT
  obtain ⟨b, hb⟩ := hne
  let D₀ : SobolevSubinterval I := ⟨b, b, le_rfl, fun x hx ↦
    (le_antisymm hx.2 hx.1 : x = b).symm ▸ hb⟩
  refine ⟨e.trans T, fun u f g hg hf hu σ ↦ ?_⟩
  have hpres := sobolevSplit_measurePreserving m hm τ hτ μ₁ hμ₁
  have hrep (D : SobolevSubinterval J) :
      (fun p : K × ℝ≥0ˣ ↦ (e u).val D ((p.1 : G) * τ p.2)) =ᵐ[μ₁.prod positiveRealHaar]
        fun p ↦ u.val D₀ ((p.1 : G) * τ p.2) :=
    hpres.quasiMeasurePreserving.ae (he u D₀ D)
  exact hT (e u) f g hg hf (fun D ↦ (hrep D).trans (hu D₀)) σ

/-- On the positive half-line, rebase the physical profiles and apply the supported
Mellin transform on the enlarged base. -/
private theorem modulatedIntervalSobolev_mellin_positive (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I J : Set ℝ) (hJ : IsClosed J) (hconnI : OrdConnected I) (hconnJ : OrdConnected J)
    (hne : I.Nonempty) (hIJ : I ⊆ J) (hdown : ∀ d ∈ J, ∃ c ∈ I, d ≤ c) (s : ℝ) (hs : 0 ≤ s) :
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))
    let W := sobolevFamilySupport (canonicalModulatedHaar m hm) (modulatedIntervalSobolevFamily m hm I s)
      (logModule m ⁻¹' Ici 0)
    let H := sobolevFamilySupport volume (hardySobolevIntervalTraces J s) (Ici 0)
    ∃ T : W ≃L[ℂ] sobolevHilbertTensorFamily H E, IsSplitSobolevFamilyMellin m hm τ μ₁ T := by
  intro E W H
  let B := sobolevFamilySupport (canonicalModulatedHaar m hm) (modulatedIntervalSobolevFamily m hm J s)
    (logModule m ⁻¹' Ici 0)
  exact modulatedIntervalSobolev_mellin_rebase m hm τ hτ μ₁ hμ₁
    (I := I) (J := J) (s := s) (A := W) (B := B) (H := H) hne
    (modulatedIntervalSobolev_positive_support m hm I J hconnI hconnJ hne hIJ hdown s hs)
    (modulatedIntervalSobolev_mellin_support m hm τ hτ μ₁ hμ₁ J hJ hconnJ (hne.mono hIJ) s hs (Ici 0) measurableSet_Ici)

/-- The downward closure of a nonempty closed interval is a closed interval. -/
private theorem sobolev_downward_base (I : Set ℝ) (hI : IsClosed I) (hne : I.Nonempty) :
    let J := {d : ℝ | ∃ b ∈ I, d ≤ b}
    I ⊆ J ∧ IsClosed J ∧ OrdConnected J := by
  intro J
  refine ⟨fun x hx ↦ ⟨x, hx, le_rfl⟩, ?_, ⟨fun _ _ _ hy _ h ↦ ?_⟩⟩
  · by_cases h : BddAbove I
    · have hsup : sSup I ∈ I := by
        have hs' := csSup_mem_closure hne h
        rwa [hI.closure_eq] at hs'
      rw [show J = Iic (sSup I) from Set.ext fun x ↦
        ⟨fun ⟨b, hb, hxb⟩ ↦ hxb.trans (le_csSup h hb), fun hx ↦ ⟨sSup I, hsup, hx⟩⟩]
      exact isClosed_Iic
    · rw [show J = univ from eq_univ_of_forall fun x ↦
        let ⟨b, hb, hxb⟩ := not_bddAbove_iff.mp h x
        ⟨b, hb, hxb.le⟩]
      exact isClosed_univ
  · obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨b, hb, h.2.trans hyb⟩

/-- The vertical equivalences transport a product splitting together with the
formulas for its two projections. -/
private theorem sobolev_assemble_split_diagram
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup X₁] [Module ℂ X₁] [TopologicalSpace X₁]
    [AddCommGroup X₂] [Module ℂ X₂] [TopologicalSpace X₂]
    [AddCommGroup X₃] [Module ℂ X₃] [TopologicalSpace X₃]
    [AddCommGroup Y₁] [Module ℂ Y₁] [TopologicalSpace Y₁]
    [AddCommGroup Y₂] [Module ℂ Y₂] [TopologicalSpace Y₂]
    [AddCommGroup Y₃] [Module ℂ Y₃] [TopologicalSpace Y₃]
    {M₁ : (X₁ ≃L[ℂ] Y₁) → Prop} {M₂ : (X₂ ≃L[ℂ] Y₂) → Prop} {M₃ : (X₃ ≃L[ℂ] Y₃) → Prop}
    {S : (X₂ ≃L[ℂ] X₁ × X₃) → X₂ → Prop}
    (hL : ∃ L, M₁ L) (hM : ∃ M, M₂ M) (hT : ∃ T, M₃ T) (hp : ∃ p, ∀ u, S p u) :
    ∃ (L : X₁ ≃L[ℂ] Y₁) (M : X₂ ≃L[ℂ] Y₂) (T : X₃ ≃L[ℂ] Y₃)
      (p : X₂ ≃L[ℂ] X₁ × X₃) (q : Y₂ ≃L[ℂ] Y₁ × Y₃),
      M₁ L ∧ M₂ M ∧ M₃ T ∧ ∀ u, q (M u) = (L (p u).1, T (p u).2) ∧ S p u := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨M, hM⟩ := hM
  obtain ⟨T, hT⟩ := hT
  obtain ⟨p, hp⟩ := hp
  let q := M.symm.trans (p.trans (L.prodCongr T))
  refine ⟨L, M, T, p, q, hL, hM, hT, fun u ↦ ⟨?_, hp u⟩⟩
  change (L (p (M.symm (M u))).1, T (p (M.symm (M u))).2) = _
  rw [M.symm_apply_apply]

-- Keep the supported subspaces and the elementary Mellin condition folded when
-- comparing the types of the three arrows.
attribute [local irreducible] sobolevFamilySupport sobolevHilbertTensorFamily IsSplitSobolevFamilyMellin

/-- Paper: Theorem 10.2.2.13(3), p. 572. Mellin intertwines both support splittings
after completing the scalar analytic summands with the kernel-character Hilbert factor.
The quotient carries the supported topology for the downward closure of I. -/
theorem modulatedIntervalSobolev_cutoff_diagram (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace K] [BorelSpace K] (μ₁ : Measure K) [μ₁.IsHaarMeasure] (hμ₁ : μ₁ univ = 1)
    (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty)
    (s a : ℝ) (hs : 0 ≤ s) (ha : 1 < a) :
    let J := {d : ℝ | ∃ b ∈ I, d ≤ b}
    let l := -Real.log a
    let μ := canonicalModulatedHaar m hm
    let E := Lp ℂ 2 (Measure.count : Measure (PontryaginDual K))
    let W := fun U : Set ℝ ↦ sobolevFamilySupport μ (modulatedIntervalSobolevFamily m hm I s) ((logModule m) ⁻¹' U)
    let P := sobolevHilbertTensorFamily (hardySobolevPaleyWiener I s a) E
    let H := sobolevHilbertTensorFamily (sobolevFamilySupport volume (hardySobolevIntervalTraces I s) (Ici l)) E
    let R := sobolevHilbertTensorFamily (sobolevFamilySupport volume (hardySobolevIntervalTraces J s) (Ici 0)) E
    ∃ (L : W (Icc l 0) ≃L[ℂ] P) (M : W (Ici l) ≃L[ℂ] H) (T : W (Ici 0) ≃L[ℂ] R)
      (p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0)) (q : H ≃L[ℂ] P × R),
      IsSplitSobolevFamilyMellin m hm τ μ₁ L ∧ IsSplitSobolevFamilyMellin m hm τ μ₁ M ∧
      IsSplitSobolevFamilyMellin m hm τ μ₁ T ∧
      ∀ u, q (M u) = (L (p u).1, T (p u).2) ∧ ∀ D,
        ((p u).1.val D : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ico l 0).indicator (u.val D : G → ℂ) ∧
        ((p u).2.val D : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ici 0).indicator (u.val D : G → ℂ) := by
  intro J l μ E W P H R
  have hbase := sobolev_downward_base I hI hne
  have hIJ : I ⊆ J := hbase.1
  have hJ : IsClosed J := hbase.2.1
  have hJconn : OrdConnected J := hbase.2.2
  have hLeft : ∃ L : W (Icc l 0) ≃L[ℂ] P, IsSplitSobolevFamilyMellin m hm τ μ₁ L :=
    modulatedIntervalSobolev_mellin_support m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs (Icc l 0) measurableSet_Icc
  have hMiddle : ∃ M : W (Ici l) ≃L[ℂ] H, IsSplitSobolevFamilyMellin m hm τ μ₁ M :=
    modulatedIntervalSobolev_mellin_support m hm τ hτ μ₁ hμ₁ I hI hconn hne s hs (Ici l) measurableSet_Ici
  have hRight : ∃ T : W (Ici 0) ≃L[ℂ] R, IsSplitSobolevFamilyMellin m hm τ μ₁ T :=
    modulatedIntervalSobolev_mellin_positive m hm τ hτ μ₁ hμ₁ I J hJ hconn hJconn hne hIJ (fun _ h ↦ h) s hs
  let Cut (p : W (Ici l) ≃L[ℂ] W (Icc l 0) × W (Ici 0)) (u : W (Ici l)) :=
    ∀ D, ((p u).1.val D : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ico l 0).indicator (u.val D : G → ℂ) ∧
      ((p u).2.val D : G → ℂ) =ᵐ[μ] ((logModule m) ⁻¹' Ici 0).indicator (u.val D : G → ℂ)
  have hSplit : ∃ p, ∀ u, Cut p u :=
    modulatedIntervalSobolev_split_support m hm hτ.surjective I hconn hne s hs (l := l)
      (neg_lt_zero.mpr (Real.log_pos ha))
  have h := sobolev_assemble_split_diagram (S := Cut) hLeft hMiddle hRight hSplit
  exact h

end

end ModulatedInterval

/-- On the closed base interval, each admissible Mellin derivative is represented
by one continuous functional on the weighted scalar space. Its action agrees
with the Mellin derivative on profiles from every larger open strip. -/
theorem scalarIntervalSobolev_admitted_mellin_functional (a b s : ℝ) (hs : 0 ≤ s)
    (z : ℂ) (k : ℕ) (hz : z.re ∈ Ioo a b ∨ z.re ∈ Icc a b ∧ 2 * (k : ℝ) + 1 < s) :
    let E := CompactIntervalSobolev volume id a b s
    ∃ Λ : StrongDual ℂ E, ∀ (I : Set ℝ), IsOpen I → z.re ∈ I →
      ∀ (p : PositiveRealExponentialDecay I) (x : E), (x : ℝ → ℂ) =ᵐ[volume] p.val →
        Λ x = iteratedDeriv k (mellin (fun t ↦ p.val (Real.log t))) z := by
  intro E
  have hintegral : ∃ Λ : StrongDual ℂ E, ∀ x : E,
      Λ x = ∫ t : ℝ, x t * (t : ℂ)^k * Complex.exp (z * (t : ℂ)) := by
    rcases hz with h | ⟨h,hk⟩
    · obtain ⟨Λ,hΛ⟩ := scalarIntervalSobolev_eval_interior a b s hs z h k
      exact ⟨Λ, fun x ↦ (hΛ x).2⟩
    · obtain ⟨Λ,hΛ⟩ := intervalSobolev_boundary_moment_functional a b s k z h hk MeasurableSet.univ
      refine ⟨Λ, fun x ↦ ?_⟩
      simpa only [Set.indicator_univ, mul_assoc] using (hΛ x).2
  obtain ⟨Λ,hΛ⟩ := hintegral
  refine ⟨Λ, fun I hI hz p x hx ↦ ?_⟩
  rw [hΛ, scalarDecay_mellin_deriv hI p k hz, mellin_logProfile (fun t : ℝ ↦ (t : ℂ)^k * p.val t)]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]
  ring

end RiemannMasullo
