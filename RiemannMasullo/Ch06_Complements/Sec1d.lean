module

public import RiemannMasullo.Ch06_Complements.Sec1c

import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Algebra.Polynomial.OfFn
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.InfiniteSum
import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleInterpolation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Basic
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # The range of the relative zeta pair

Masullo, §6.1, pp. 293–297. -/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set Topology UniformSpace
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "Ω" => PontryaginDual (sIdeleQuotientNorm F S).ker
local notation "tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "Θₛ" => SLocalAdelicThetaSpace F S
local notation "I₊" => Ioi (0 : ℝ)
local notation "I₋" => Iio (1 : ℝ)
local notation "I₀" => Ioo (0 : ℝ) 1
local notation "chart(" B ")" => Completion (InductiveTensor (SchwartzBruhat Ω) (SchwartzBergman B))
local notation "pairs" => chart(I₊) × chart(I₋)

local notation "surjₛ" => (sIdeleQuotientNormSection_rightInverse F S).surjective
local notation "modₛ" => (show IsModulation mₛ from
  ⟨isProperMap_sIdeleQuotientNorm F S, (surjₛ).exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩)
local notation "coord(" B ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization mₛ modₛ surjₛ B ho hc hn).exists.choose
local notation "coord₊" => coord(I₊, isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi)
local notation "coord₋" => coord(I₋, isOpen_Iio, ordConnected_Iio, nonempty_Iio)

local notation "twist(" χ ", " s ")" => quasiCharacterNormTwist (sIdeleQuotientNorm F S) (mₛ).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ)) (s)

variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "liftχ(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose
local notation "ρ(" ω ", " s ")" => sLocalRhoFactor (F := F) (S := S) (twist(liftχ(ω), s))

local notation "finiteUnits" => (v : S) →
  (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v.val)).units

/-- The relative zeta pair determines the theta class. -/
theorem relativeZetaPair_injective : Injective (sLocalRelativeZetaPair τ hτ) := by
  refine (relativeZetaPair_model τ hτ).elim fun _ hE ↦ ?_
  refine hE.2.2.elim fun _ hJ ↦ ?_
  refine hJ.2.elim fun _ hV ↦ ?_
  refine hV.2.elim fun U hU ↦ ?_
  let K := existsUnique_sLocalRelativeZetaPair τ hτ
  have he : U = sLocalRelativeZetaPair τ hτ := K.unique hU.1 K.exists.choose_spec
  intro x y hxy
  exact hU.2.1 ((DFunLike.congr_fun he x).trans (hxy.trans (DFunLike.congr_fun he y).symm))

section RelativeRangeAssembly

/-- Counts of the signed letters in a shortest word embed a commutative group in a
finite product of integer lattices, with all coordinates bounded by the word length. -/
private theorem summable_inverse_word_weight {A ι : Type*} [CommGroup A] [Fintype ι]
    (gen : Group.Generators A ι) :
    ∃ k : ℕ, Summable (fun w : A ↦ ((1 + (gen.wordLength w : ℝ)) ^ k)⁻¹) := by
  classical
  choose word hmin hword using gen.exists_isGeodesic
  let counts (w : A) (i : ι × Bool) : ℤ := (word w).count i
  have hperm {l l' : List (ι × Bool)} (h : l.Perm l') : gen.wordProd l = gen.wordProd l' := by
    induction h with
    | nil => rfl
    | cons i h ih => rcases i with ⟨i,b⟩; simp only [gen.wordProd_cons, ih]
    | swap i j l => rcases i with ⟨i,b⟩; rcases j with ⟨j,c⟩; simp only [gen.wordProd_cons]; ac_rfl
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have hinj : Injective counts := by
    intro x y h
    have hcount (i : ι × Bool) : (word x).count i = (word y).count i := by
      exact Int.ofNat_inj.mp (congrFun h i)
    exact (hword x).symm.trans ((hperm (List.perm_iff_count.mpr hcount)).trans (hword y))
  refine ⟨2 * Fintype.card (ι × Bool), (summable_lattice_product.comp_injective hinj).of_nonneg_of_le
    (fun _ ↦ by positivity) (fun w ↦ ?_)⟩
  have hlen : (word w).length = gen.wordLength w := (hmin w).eq.symm.trans (congrArg gen.wordLength (hword w))
  change _ ≤ ∏ i, (1 + (counts w i : ℝ)^2)⁻¹
  rw [Finset.prod_inv_distrib]
  apply inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity)
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro i _
  have hi : 0 ≤ (counts w i : ℝ) := by dsimp [counts]; positivity
  have hle : (counts w i : ℝ) ≤ (gen.wordLength w : ℝ) := by
    dsimp only [counts, Int.cast_natCast]
    exact_mod_cast (List.count_le_length (l := word w) (a := i)).trans_eq hlen
  nlinarith [mul_self_le_mul_self hi hle]

/-- Paper: Theorem 6.1.1.1, p. 295. Remove the arbitrary error using uniqueness of
the one-character classes, sum their seminorms, and evaluate the sum coordinatewise. -/
private theorem range_of_summable_character_lifts
    {E Y Z D A : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [T2Space Z] [IsTopologicalAddGroup Z]
    (T : E →L[ℂ] Y) (J : D → Y →L[ℂ] Z) (hJ : ∀ x y, (∀ w, J w x = J w y) → x = y)
    (hT : Injective T) (i : A → D) (hi : Injective i) (len : A → ℕ)
    (hs : ∃ k : ℕ, Summable (fun w ↦ ((1 + (len w : ℝ)) ^ k)⁻¹))
    (p : Y) (hoff : ∀ w ∉ Set.range i, J w p = 0)
    (hlift : ∀ q : Seminorm ℂ E, Continuous q → ∀ k : ℕ, ∃ C : ℝ,
      ∀ w : A, ∀ ε > (0 : ℝ), ∃ x : E, q x ≤ C / (1 + (len w : ℝ)) ^ k + ε ∧
        J (i w) (T x) = J (i w) p ∧ ∀ v ≠ i w, J v (T x) = 0) :
    p ∈ T.toLinearMap.range := by
  classical
  obtain ⟨k, hk⟩ := hs
  obtain ⟨_, hzero⟩ := hlift 0 continuous_const k
  choose h _ hdiag hrest using fun w ↦ hzero w 1 one_pos
  have hu (w : A) (x : E) (hx : J (i w) (T x) = J (i w) p)
      (h0 : ∀ v ≠ i w, J v (T x) = 0) : h w = x := by
    apply hT
    apply hJ
    intro v
    by_cases hv : v = i w
    · exact hv ▸ (hdiag w).trans hx.symm
    · exact (hrest w v hv).trans (h0 v hv).symm
  have hsum : Summable h := by
    apply summable_of_summable_seminorms (PolynormableSpace.withSeminorms ℂ E)
    intro q
    obtain ⟨C,hC⟩ := hlift q.1 q.2 k
    apply (hk.mul_left C).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
    intro w
    rw [← div_eq_mul_inv]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x,hx,he,ho⟩ := hC w ε hε
    exact (hu w x he ho) ▸ hx
  refine ⟨∑' w, h w, hJ _ _ (fun v ↦ ?_)⟩
  have hval := ((J v).comp T).hasSum hsum.hasSum
  apply hval.unique
  by_cases hv : v ∈ Set.range i
  · obtain ⟨w,rfl⟩ := hv
    refine ((hasSum_ite_eq w (J (i w) p)).congr_fun fun u ↦ ?_)
    by_cases h : u = w
    · subst u; simpa using (hdiag w)
    · simpa [h] using (hrest u (i w) (fun e ↦ h (hi e).symm))
  · rw [hoff v hv]
    exact (hasSum_zero (β := A) (α := Z)).congr_fun fun w ↦ (hrest w v (fun e ↦ hv ⟨w,e.symm⟩))

end RelativeRangeAssembly

section RelativeRange

open Filter
open scoped TensorProduct NumberField.AdeleRing

local notation "ArchTest" => SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
local notation "ScalarPair" => SchwartzBergman I₊ × SchwartzBergman I₋
local notation "Trel" => sLocalRelativeZetaPair τ hτ
local notation "Λ(" V ")" => sLocalRelativeCharacterLevel (F := F) (S := S) V
local notation "stage(" V ")" =>
  (sLocalRelativeChartLevel (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi) ×
  (sLocalRelativeChartLevel (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio)

private theorem relativeZetaRange_le_matching :
    (Trel).toLinearMap.range ≤ sLocalRelativeZetaMatching τ hτ := by
  rintro _ ⟨x, rfl⟩
  refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
  apply (Submodule.mem_iInf _).mpr
  intro ω
  have he := (existsUnique_sLocalRelativeZetaPair τ hτ).exists.choose_spec f ω
  have hm : sLocalZetaPair liftχ(ω) (Submodule.Quotient.mk f) ∈ sLocalZetaMatching liftχ(ω) :=
    (sLocalZetaPair_range liftχ(ω)).le ⟨Submodule.Quotient.mk f, rfl⟩
  exact Eq.mpr (congrArg (fun z : ScalarPair ↦ z ∈ sLocalZetaMatching liftχ(ω)) he) hm

private def pairAtCharacter (ω : Ω) : pairs →L[ℂ] ScalarPair :=
  ((ContinuousLinearMap.proj ω).comp coord₊).prodMap ((ContinuousLinearMap.proj ω).comp coord₋)

private theorem common_support_level {D A B V : Type*} [CommGroup D]
    (P : V → Set A) (Q : V → Set B) (H : V → Subgroup D)
    (cover : ∀ L : Subgroup D, L.FG → ∃ v, L ≤ H v)
    (p : A) (q : B)
    (hp : ∃ L : Subgroup D, L.FG ∧ ∀ v, L ≤ H v → p ∈ P v)
    (hq : ∃ L : Subgroup D, L.FG ∧ ∀ v, L ≤ H v → q ∈ Q v) :
    ∃ v, ∃ y : P v × Q v, (y.1.val,y.2.val) = (p,q) := by
  obtain ⟨L,hL,hl⟩ := hp
  obtain ⟨M,hM,hm⟩ := hq
  obtain ⟨v,hv⟩ := cover (L ⊔ M) (hL.sup hM)
  exact ⟨v,(⟨p,hl v (le_sup_left.trans hv)⟩,⟨q,hm v (le_sup_right.trans hv)⟩),rfl⟩

private theorem chart_support_level (I : Set ℝ) (ho : IsOpen I) (hc : I.OrdConnected)
    (hn : I.Nonempty) (a : chart(I)) :
    ∃ L : Subgroup Ω, L.FG ∧ ∀ V : OpenSubgroup finiteUnits, L ≤ Λ(V) →
      a ∈ sLocalRelativeChartLevel V I ho hc hn := by
  refine (exists_relativeCauchy_characterStage mₛ modₛ surjₛ I ho hc hn a).elim fun L h ↦ ?_
  refine h.elim fun hfg hL ↦ ?_
  refine hL.elim fun _ hh ↦ ⟨L,hfg,fun V hV ↦ ?_⟩
  apply (mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I ho hc hn a).mpr
  exact fun w hw ↦ relativeBergman_ext fun z hz ↦ (hh.2.2 z hz).2 w (fun h ↦ hw (hV h))

private theorem relativePair_common_level (x : pairs) :
    ∃ V : OpenSubgroup finiteUnits, ∃ y : stage(V), (y.1.val, y.2.val) = x := by
  exact common_support_level
    (fun V ↦ (sLocalRelativeChartLevel (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi : Set _))
    (fun V ↦ (sLocalRelativeChartLevel (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio : Set _))
    (sLocalRelativeCharacterLevel (F := F) (S := S)) sLocalRelativeCharacterLevel_cofinal x.1 x.2
    (chart_support_level I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi x.1)
    (chart_support_level I₋ isOpen_Iio ordConnected_Iio nonempty_Iio x.2)

/-- The polynomial denominator removes precisely the finite Euler factors. -/
private def finiteChartDenominator (w : Ω) (z : ℂ) : ℂ :=
  ∏ v : S, (finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (twist(liftχ(w),z))))⁻¹

private theorem finiteChartDenominator_entire (w : Ω) : Differentiable ℂ (finiteChartDenominator τ hτ w) := by
  apply Differentiable.fun_finsetProd
  intro v _
  obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
  simpa only [hi] using (finite_euler_inv_entire v.val (liftχ(w).comp i)).1

private def archFiniteTensor (b : (v : S) → SchwartzBruhat (Multiplicative (v.val.adicCompletion F))) : ArchTest →ₗ[ℂ] tests :=
  let Z := FinestLocallyConvex (⨂[ℂ] v : S, SchwartzBruhat (Multiplicative (v.val.adicCompletion F)))
  let f : Z := PiTensorProduct.tprod ℂ b
  (sAdeleSchwartz_inductiveTensor_equiv F S).choose.toLinearMap.comp
    ((TensorProduct.mk ℂ ArchTest Z).flip f)

private def finiteTemplateTest (w : Ω) : ArchTest →ₗ[ℂ] tests :=
  archFiniteTensor fun v ↦ finiteStandardGaussian v.val (sLocalFiniteRestriction v (twist(liftχ(w),0)))

private local instance (v : InfinitePlace F) : MeasurableSpace v.Completion := borel _
private local instance (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F)ˣ := borel _

private def archMellinIntegral (w : Ω) (g : ArchTest) (z : ℂ) : ℂ :=
  ∫ u : (v : InfinitePlace F) → v.Completionˣ,
    g (Multiplicative.ofAdd (fun v ↦ (u v).val)) * (twist(liftχ(w),z))
      (QuotientGroup.mk ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
        ((v : S) → v.val.adicCompletion F)).symm
          ((ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))).symm u, 1)))
      ∂Measure.pi (infiniteLocalMultiplicativeTamagawaMeasure F)

private theorem finite_gaussian_eq_of_units (v : HeightOneSpectrum (𝓞 F))
    (c d : QuasiCharacter (v.adicCompletion F)ˣ)
    (he : ∀ u ∈ (v.adicCompletionIntegers F).units, c u = d u) :
    finiteStandardGaussian v c = finiteStandardGaussian v d := by
  classical
  let U := (v.adicCompletionIntegers F).units
  have hram : (∀ u ∈ U, c u = 1) ↔ ∀ u ∈ U, d u = 1 :=
    forall_congr' fun u ↦ forall_congr' fun h ↦ by rw [he u h]
  apply Subtype.ext
  funext x
  change (finiteStandardGaussian v c) (Multiplicative.ofAdd x.toAdd) =
    (finiteStandardGaussian v d) (Multiplicative.ofAdd x.toAdd)
  by_cases hx : x.toAdd ∈ Units.val '' U
  · obtain ⟨u,hh,heq⟩ := hx
    rw [← heq, finiteStandardGaussian_integerUnit v _ u hh, finiteStandardGaussian_integerUnit v _ u hh, he u hh]
  · dsimp only [U] at hx hram
    simp only [normalizedFiniteGaussian_apply, hram, indicator_of_notMem hx]

private theorem finite_gaussian_mellin_chart (v : HeightOneSpectrum (𝓞 F))
    (χ : PontryaginDual (v.adicCompletion F)ˣ) (z : ℂ) (hz : 0 < z.re) :
    let c := quasiCharacterNormTwist (Units.map nnNormHom.toMonoidHom :
      (v.adicCompletion F)ˣ →* ℝ≥0ˣ) (continuous_finiteLocalModule v)
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
    let f := finiteStandardGaussian v (c 0)
    finiteLocalEulerFactor v (c z) ≠ 0 ∧
      localIdelicZetaIntegral (finiteLocalMultiplicativeTamagawaMeasure F v)
        (fun x ↦ f (Multiplicative.ofAdd x)) (c z) = finiteLocalEulerFactor v (c z) := by
  classical
  intro c f
  let U := (v.adicCompletionIntegers F).units
  have hu (s : ℂ) (u : (v.adicCompletion F)ˣ) (h : u ∈ U) : c s u = (χ u : ℂ) := by
    change _ * (‖u.val‖ : ℂ)^s = _
    rw [Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp h),
      Complex.ofReal_one,Complex.one_cpow,mul_one]
    rfl
  have htest (s : ℂ) : finiteStandardGaussian v (c s) = f :=
    finite_gaussian_eq_of_units v _ _ (fun u h ↦ (hu s u h).trans (hu 0 u h).symm)
  let E (s : ℂ) := finiteLocalEulerFactor v (c s)
  have hE := finite_euler_inv_entire v χ
  have hhol : AnalyticAt ℂ E z := by
    have he : AnalyticAt ℂ (fun s ↦ (E s)⁻¹) z := hE.1.analyticAt z
    have han : AnalyticAt ℂ (fun s ↦ ((E s)⁻¹)⁻¹) z := he.inv (inv_ne_zero (hE.2 z hz))
    simpa only [inv_inv] using han
  obtain ⟨D,_,hn,he⟩ := finiteEigendistribution_normalized v χ
  have hnf := ((finiteLocalIdelicZFunction_existsUnique v f).exists.choose_spec χ).1 (mem_univ z)
  have hnear : (fun s ↦ finiteLocalIdelicZFunction v f (c s)) =ᶠ[𝓝[≠] z] E := by
    filter_upwards [nhdsNE_le_codiscrete z he] with s hs
    have hD := ((hn s (D s)).mp rfl).2
    rw [htest s] at hD
    exact (hs f).trans ((congrArg (E s * ·) hD).trans (mul_one _))
  exact ⟨hE.2 z hz,(finiteLocalIdelicZFunction_eq_integral v f χ hz).symm.trans
    ((hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hhol.meromorphicNFAt).mp hnear).eq_of_nhds⟩

/-- Paper: Theorem 6.1.1.1, p. 293. The normalized balls and character shells
have product Mellin factor 1/D on the right half-plane. -/
private theorem finiteTemplate_mellin (w : Ω) (g : ArchTest) (z : ℂ) (hz : 0 < z.re) :
    finiteChartDenominator τ hτ w z ≠ 0 ∧
    sLocalIdelicZetaIntegral (finiteTemplateTest τ hτ w g) (twist(liftχ(w),z)) =
      archMellinIntegral τ hτ w g z / finiteChartDenominator τ hτ w z := by
  let c (v : S) (s : ℂ) := sLocalFiniteRestriction v (twist(liftχ(w),s))
  let b (v : S) := finiteStandardGaussian v.val (c v 0)
  have hf (v : S) : finiteLocalEulerFactor v.val (c v z) ≠ 0 ∧
      localIdelicZetaIntegral (finiteLocalMultiplicativeTamagawaMeasure F v.val)
        (fun x ↦ b v (Multiplicative.ofAdd x)) (c v z) = finiteLocalEulerFactor v.val (c v z) := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    simpa only [b,c,hi] using finite_gaussian_mellin_chart v.val (liftχ(w).comp i) z hz
  have hprod := sLocalIdelicZetaIntegral_archimedeanTensor (twist(liftχ(w),z)) ⟨liftχ(w),z,hz,rfl⟩
    (finiteTemplateTest τ hτ w g) g b ((sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec g b)
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ ↦ inv_ne_zero (hf v).1),hprod.trans ?_⟩
  rw [Finset.prod_congr rfl (fun v _ ↦ (hf v).2)]
  simp only [finiteChartDenominator,c,div_eq_mul_inv,Finset.prod_inv_distrib,inv_inv,archMellinIntegral]

private def gluedArchData (w : Ω) (a : ScalarPair) (z : ℂ) : ℂ :=
  if 0 < z.re then finiteChartDenominator τ hτ w z * a.1.val z
  else finiteChartDenominator τ hτ w z * ρ(w,z) * a.2.val z

private def templatePair (w : Ω) : ArchTest →ₗ[ℂ] ScalarPair :=
  (pairAtCharacter (F := F) (S := S) w).toLinearMap.comp
    ((Trel).toLinearMap.comp ((sLocalAdelicTheta F S).ker.mkQ.comp (finiteTemplateTest τ hτ w)))

private def regularGerm (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ f =ᶠ[𝓝[≠] z] h

/-- The two Mellin lines enclosing the low candidates stay off all half-integer levels. -/
private def boundaryBound (m N : ℕ) (f : ℂ → ℂ) (b : ℝ) : Prop :=
  ∀ z : ℂ, z.re = -((m : ℝ) + 1/4) ∨ z.re = (m : ℝ) + 2 → (1 + |z.im|)^N * ‖f z‖ ≤ b

private def rectanglePolynomialIntegral (h Q : ℂ → ℂ) (l r a b : ℝ) (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    rectangleIntegral (fun w ↦ h w * dslope Q w s / Q w) ⟨l,a⟩ ⟨r,b⟩

/-- A rectangle in coordinates centered on the group of nodes. The holomorphic
functions U and V represent QG and QH. Thus V/U is H/G even at the nodes. -/
private def rectanglePrincipalParts : Prop :=
  ∀ (d : ℕ) (r A δ : ℝ), 0 < δ → ∃ C ≥ (0 : ℝ),
    ∀ (a b : ℝ) (Q : Polynomial ℂ) (U V : ℂ → ℂ) (B : ℝ),
    0 < a → 0 < b → a ≤ r → b ≤ r → 0 < Q.natDegree → Q.natDegree ≤ d →
    (∀ i, ‖Q.coeff i‖ ≤ A) →
    let K := {z : ℂ | z.re ∈ Icc (-a) a ∧ z.im ∈ Icc (-b) b}
    let Γ := rectBoundary (-a) a (-b) b
    AnalyticOnNhd ℂ U K → AnalyticOnNhd ℂ V K → (∀ z ∈ K, U z ≠ 0) →
    (∀ z ∈ Γ, Q.eval z ≠ 0 ∧ δ ≤ ‖U z‖ ∧ ‖V z / Q.eval z‖ ≤ B) →
    ∃ P : Polynomial ℂ, P.degree < (Q.natDegree : WithBot ℕ) ∧
      (∀ s, P.eval s = rectanglePolynomialIntegral (fun z ↦ V z / U z) (fun z ↦ Q.eval z) (-a) a (-b) b s) ∧
      (∀ z : ℂ, z.re ∈ Ioo (-a) a → z.im ∈ Ioo (-b) b →
        regularGerm (fun s ↦ (V s - P.eval s * U s) / Q.eval s) z) ∧
      ∀ i, ‖P.coeff i‖ ≤ C * B

section RectangleHermite

open Complex Filter Set Polynomial
open scoped Topology Real Interval

private def rectangleRemainderIntegral (h Q : ℂ → ℂ) (l r a b : ℝ) (s : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * rectangleIntegral (fun w ↦ h w / (Q w * (w-s))) ⟨l,a⟩ ⟨r,b⟩

private theorem rect_boundary_mem_closed {l r a b : ℝ} (hl : l ≤ r) (ha : a ≤ b) {z : ℂ}
    (hz : z ∈ rectBoundary l r a b) : z ∈ Icc l r ×ℂ Icc a b := by
  change z.re ∈ Icc l r ∧ z.im ∈ Icc a b
  rcases mem_rectBoundary_iff.mp hz with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
  · exact ⟨hx,(by rw [hy]; exact left_mem_Icc.mpr ha)⟩
  · exact ⟨hx,(by rw [hy]; exact right_mem_Icc.mpr ha)⟩
  · exact ⟨(by rw [hx]; exact left_mem_Icc.mpr hl),hy⟩
  · exact ⟨(by rw [hx]; exact right_mem_Icc.mpr hl),hy⟩

private theorem rectangle_cauchy_local {Φ : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hΦ : AnalyticOnNhd ℂ Φ (Icc x₁ x₂ ×ℂ Icc y₁ y₂))
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) {u : ℂ} (hu : u ∉ rectBoundary x₁ x₂ y₁ y₂) :
    rectangleIntegral (fun w ↦ Φ w / (w - u)) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ =
      Φ u * rectangleIntegral (fun w ↦ (w - u)⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ := by
  have hne (w : ℂ) (hw : w ∈ rectBoundary x₁ x₂ y₁ y₂) : w - u ≠ 0 := fun h0 ↦
    hu (sub_eq_zero.mp h0 ▸ hw)
  have hcongr : EqOn (fun w ↦ Φ w / (w - u)) (fun w ↦ dslope Φ u w - (-Φ u) * (w - u)⁻¹)
      (rectBoundary x₁ x₂ y₁ y₂) := by
    intro w hw
    have h1 : w ≠ u := fun h ↦ hne w hw (sub_eq_zero.mpr h)
    have h2 := hne w hw
    change Φ w / (w - u) = dslope Φ u w - (-Φ u) * (w - u)⁻¹
    rw [dslope_of_ne _ h1, slope_def_field]
    field_simp
    ring
  have hdd (w) (hw : w ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂) :
      DifferentiableAt ℂ (dslope Φ u) w := ((hΦ w hw).dslope u).differentiableAt
  have hzero : rectangleIntegral (dslope Φ u) ⟨x₁,y₁⟩ ⟨x₂,y₂⟩ = 0 := by
    have hd : DifferentiableOn ℂ (dslope Φ u) (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂) := by
      rw [uIcc_of_le hx,uIcc_of_le hy]
      exact fun w hw ↦ (hdd w hw).differentiableWithinAt
    simpa only [rectangleIntegral_mk,smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope Φ u)
        (⟨x₁,y₁⟩ : ℂ) (⟨x₂,y₂⟩ : ℂ) hd
  have hcinv : ContinuousOn (fun w : ℂ ↦ (w - u)⁻¹) (rectBoundary x₁ x₂ y₁ y₂) := fun w hw ↦
    ((continuousAt_id.sub continuousAt_const).inv₀ (hne w hw)).continuousWithinAt
  have hlin := rectangleIntegral_sub_const_mul (f := dslope Φ u)
    (g := fun w : ℂ ↦ (w - u)⁻¹) hx hy (fun w hw ↦ (hdd w (rect_boundary_mem_closed hx hy hw)).continuousAt.continuousWithinAt) hcinv (-Φ u)
  rw [rectangleIntegral_congr_of_eqOn_rectBoundary hx hy hcongr, hlin,
    hzero]
  ring

private theorem rect_remainder_holomorphic {Φ θ : ℂ → ℂ} (hθ : Differentiable ℂ θ) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hΦ : ContinuousOn Φ (rectBoundary x₁ x₂ y₁ y₂))
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0) :
    DifferentiableOn ℂ (rectangleRemainderIntegral Φ θ x₁ x₂ y₁ y₂) (rectBoundary x₁ x₂ y₁ y₂)ᶜ := by
  have hopen : IsOpen (rectBoundary x₁ x₂ y₁ y₂)ᶜ := (isClosed_rectBoundary _ _ _ _).isOpen_compl
  have hside (γ : ℝ → ℂ) (hγ : Continuous γ) (a b : ℝ) (hab : a ≤ b)
      (hmem : ∀ t ∈ Icc a b, γ t ∈ rectBoundary x₁ x₂ y₁ y₂) :
      DifferentiableOn ℂ (fun u ↦ ∫ t in a..b, Φ (γ t) / (θ (γ t) * (γ t - u)))
        (rectBoundary x₁ x₂ y₁ y₂)ᶜ := by
    refine differentiableOn_intervalIntegral_of_continuousOn hopen
      (F := fun u t ↦ Φ (γ t) / (θ (γ t) * (γ t - u))) hab ?_ fun t ht ↦ ?_
    · refine ContinuousOn.div ?_ (Continuous.continuousOn ?_)
        fun p hp ↦ mul_ne_zero (hne _ (hmem p.2 hp.2)) (sub_ne_zero.mpr fun h ↦ hp.1 ?_)
      · exact hΦ.comp (hγ.comp continuous_snd).continuousOn (fun t ht ↦ hmem _ ht.2)
      · exact (hθ.continuous.comp (hγ.comp continuous_snd)).mul
          ((hγ.comp continuous_snd).sub continuous_fst)
      · exact h ▸ hmem p.2 hp.2
    · refine DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_const _).mul ((differentiableOn_const _).sub differentiableOn_id))
        fun u hu ↦ mul_ne_zero (hne _ (hmem t ht)) (sub_ne_zero.mpr fun h ↦ hu ?_)
      exact h ▸ hmem t ht
  have h1 := hside (fun x : ℝ ↦ (x : ℂ) + y₁ * I) (by fun_prop) x₁ x₂ hx fun t ht ↦
    mem_rectBoundary_horizontal ht (Or.inl rfl)
  have h2 := hside (fun x : ℝ ↦ (x : ℂ) + y₂ * I) (by fun_prop) x₁ x₂ hx fun t ht ↦
    mem_rectBoundary_horizontal ht (Or.inr rfl)
  have h3 := hside (fun y : ℝ ↦ (x₂ : ℂ) + y * I) (by fun_prop) y₁ y₂ hy fun t ht ↦
    mem_rectBoundary_vertical ht (Or.inr rfl)
  have h4 := hside (fun y : ℝ ↦ (x₁ : ℂ) + y * I) (by fun_prop) y₁ y₂ hy fun t ht ↦
    mem_rectBoundary_vertical ht (Or.inl rfl)
  change DifferentiableOn ℂ (fun u ↦ (2 * π * I)⁻¹ *
    rectangleIntegral (fun w ↦ Φ w / (θ w * (w - u))) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) _
  simp only [rectangleIntegral_mk]
  exact (((h1.sub h2).add (h3.const_mul I)).sub (h4.const_mul I)).const_mul _

private theorem rect_interpolant_local {Φ θ : ℂ → ℂ} (hθ : Differentiable ℂ θ) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hΦ : AnalyticOnNhd ℂ Φ (Icc x₁ x₂ ×ℂ Icc y₁ y₂))
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0) {u : ℂ}
    (hu : u ∉ rectBoundary x₁ x₂ y₁ y₂) :
    rectanglePolynomialIntegral Φ θ x₁ x₂ y₁ y₂ u =
      (2 * π * I)⁻¹ * (Φ u * rectangleIntegral (fun w ↦ (w - u)⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) -
        θ u * rectangleRemainderIntegral Φ θ x₁ x₂ y₁ y₂ u := by
  have hwu (w : ℂ) (hw : w ∈ rectBoundary x₁ x₂ y₁ y₂) : w - u ≠ 0 := fun h0 ↦
    hu (sub_eq_zero.mp h0 ▸ hw)
  have hcongr : EqOn (fun w ↦ Φ w * dslope θ w u / θ w)
      (fun w ↦ Φ w / (w - u) - θ u * (Φ w / (θ w * (w - u)))) (rectBoundary x₁ x₂ y₁ y₂) := by
    intro w hw
    have h1 : u ≠ w := fun h ↦ hwu w hw (sub_eq_zero.mpr h.symm)
    have h2 := hwu w hw
    have h3 := hne w hw
    have h4 : u - w ≠ 0 := sub_ne_zero.mpr h1
    change Φ w * dslope θ w u / θ w = Φ w / (w - u) - θ u * (Φ w / (θ w * (w - u)))
    rw [dslope_of_ne _ h1, slope_def_field]
    field_simp
    ring
  have hc1 : ContinuousOn (fun w ↦ Φ w / (w - u)) (rectBoundary x₁ x₂ y₁ y₂) := fun w hw ↦
    ((hΦ w (rect_boundary_mem_closed hx hy hw)).continuousAt.div (continuousAt_id.sub continuousAt_const)
      (hwu w hw)).continuousWithinAt
  have hc2 : ContinuousOn (fun w ↦ Φ w / (θ w * (w - u))) (rectBoundary x₁ x₂ y₁ y₂) :=
    fun w hw ↦ ((hΦ w (rect_boundary_mem_closed hx hy hw)).continuousAt.div (hθ.continuous.continuousAt.mul
      (continuousAt_id.sub continuousAt_const)) (mul_ne_zero (hne w hw)
      (hwu w hw))).continuousWithinAt
  unfold rectanglePolynomialIntegral rectangleRemainderIntegral
  rw [rectangleIntegral_congr_of_eqOn_rectBoundary hx hy hcongr,
    rectangleIntegral_sub_const_mul hx hy hc1 hc2, rectangle_cauchy_local hΦ hx hy hu]
  ring

private theorem eval_divided_polynomial (Q : Polynomial ℂ) (w s : ℂ) :
    (Q /ₘ (X - C w)).eval s = dslope Q.eval w s := by
  have he (v : ℂ) (hv : v ≠ w) :
      (Q /ₘ (X - C w)).eval v = dslope Q.eval w v := by
    have h := congrArg (Polynomial.eval v) (Q.modByMonic_add_div (X - C w))
    rw [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_C] at h
    rw [dslope_of_ne _ hv,slope_def_field,eq_div_iff (sub_ne_zero.mpr hv)]
    linear_combination h
  by_cases hs : s = w
  · subst s
    have h := ((Q /ₘ (X - C w)).continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (((Q.differentiable.analyticAt w).dslope w).continuousAt)).mp
      (Filter.mem_of_superset self_mem_nhdsWithin (fun _ hv ↦ he _ hv))
    exact h.eq_of_nhds
  · exact he s hs

private theorem rectangle_interpolation_polynomial {a b r A δ B : ℝ} {d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hra : a ≤ r) (hrb : b ≤ r) (hδ : 0 < δ)
    (Q : Polynomial ℂ) (hn : 0 < Q.natDegree) (hd : Q.natDegree ≤ d)
    (hA : ∀ i, ‖Q.coeff i‖ ≤ A) (h : ℂ → ℂ)
    (hh : ContinuousOn h (rectBoundary (-a) a (-b) b))
    (hQ : ∀ z ∈ rectBoundary (-a) a (-b) b, Q.eval z ≠ 0)
    (hM : ∀ z ∈ rectBoundary (-a) a (-b) b, ‖h z / Q.eval z‖ ≤ B / δ) (hB : 0 ≤ B) :
    let c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    ∃ P : Polynomial ℂ, P.degree < (Q.natDegree : WithBot ℕ) ∧
      (∀ s, P.eval s = rectanglePolynomialIntegral h Q.eval (-a) a (-b) b s) ∧
      ∀ i, ‖P.coeff i‖ ≤ (‖c‖ * (8*|r|) * (((d:ℝ)+1) * (max 1 (2*|r|))^d * |A|) / δ) * B := by
  classical
  intro c
  let z₁ : ℂ := ⟨-a,-b⟩
  let z₂ : ℂ := ⟨a,b⟩
  have hx : -a ≤ a := by linarith
  have hy : -b ≤ b := by linarith
  let D (w : ℂ) := Q /ₘ (X - C w)
  let R := max 1 (2*|r|)
  let L := ((d:ℝ)+1) * R^d * |A|
  have hR : 1 ≤ R := le_max_left ..
  have hcD (i : ℕ) : Continuous fun w ↦ (D w).coeff i := by
    simp only [D,coeff_divByMonic_X_sub_C]
    fun_prop
  have hD (w : ℂ) (hw : w ∈ rectBoundary (-a) a (-b) b) (i : ℕ) : ‖(D w).coeff i‖ ≤ L := by
    have hZ := rect_boundary_mem_closed hx hy hw
    have hre : |w.re| ≤ a := abs_le.mpr hZ.1
    have him : |w.im| ≤ b := abs_le.mpr hZ.2
    have hwr : ‖w‖ ≤ R := (Complex.norm_le_abs_re_add_abs_im w).trans <|
      (add_le_add hre him).trans ((show a+b ≤ 2*|r| by linarith [le_abs_self r]).trans (le_max_right ..))
    let T := Finset.Icc (i+1) Q.natDegree
    have hwj (j : ℕ) (hj : j ∈ T) :
        ‖w ^ (j - (i+1)) * Q.coeff j‖ ≤ R^d * |A| := by
      rw [norm_mul,norm_pow]
      exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hwr _).trans
        (pow_le_pow_right₀ hR ((Nat.sub_le ..).trans ((Finset.mem_Icc.mp hj).2.trans hd))))
        ((hA j).trans (le_abs_self A)) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
    rw [show (D w).coeff i = _ from Q.coeff_divByMonic_X_sub_C w i]
    calc _ ≤ ∑ j ∈ T, ‖w ^ (j - (i+1)) * Q.coeff j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ T, R^d * |A| := Finset.sum_le_sum hwj
      _ ≤ L := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have ht : T.card ≤ d+1 := by dsimp [T]; rw [Nat.card_Icc]; omega
        have ht' : (T.card : ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast ht
        dsimp [L]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ R^d * |A|)
  let φ (w : ℂ) := h w / Q.eval w
  let bnd := rectBoundary (-a) a (-b) b
  have hφ : ContinuousOn φ bnd := hh.div Q.continuous.continuousOn hQ
  let g (i : Fin Q.natDegree) (w : ℂ) := φ w * (D w).coeff i
  let v (i : Fin Q.natDegree) := c * rectangleIntegral (g i) z₁ z₂
  let P := Polynomial.ofFn Q.natDegree v
  refine ⟨P,Polynomial.ofFn_degree_lt _,fun s ↦ ?_,fun i ↦ ?_⟩
  · have hcont (i : Fin Q.natDegree) : ContinuousOn (fun w ↦ s^(i:ℕ) * g i w) bnd :=
      continuousOn_const.mul (hφ.mul (hcD i).continuousOn)
    have hsum := rectangleIntegral_finsetSum (s := (Finset.univ : Finset (Fin Q.natDegree)))
      (z := z₁) (w := z₂) (F := fun (i : Fin Q.natDegree) w ↦ s^(i:ℕ) * g i w) hx hy
      (fun i _ ↦ (hcont i).mono (reProdIm_diff_subset_rectBoundary ..))
    have hnD (w : ℂ) : (D w).natDegree < Q.natDegree := by
      dsimp only [D]; rw [natDegree_divByMonic Q (monic_X_sub_C w),natDegree_X_sub_C]; omega
    have hint (w : ℂ) :
        (∑ i : Fin Q.natDegree, s^(i:ℕ) * g i w) = h w * dslope Q.eval w s / Q.eval w := by
      have hwe : ∑ i : Fin Q.natDegree, (D w).coeff i.val * s^i.val = (D w).eval s :=
        (Fin.sum_univ_eq_sum_range _ _).trans (Polynomial.eval_eq_sum_range' (hnD w) s).symm
      calc
        _ = φ w * ∑ i : Fin Q.natDegree, (D w).coeff i.val * s^i.val := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp only [g]; ring
        _ = _ := by rw [hwe,eval_divided_polynomial]; dsimp [φ]; ring
    calc
      P.eval s = ∑ i : Fin Q.natDegree, v i * s^i.val := by
        dsimp only [P]; rw [Polynomial.ofFn_eq_sum_monomial]; simp [eval_finsetSum]
      _ = c * ∑ i : Fin Q.natDegree, rectangleIntegral (fun w ↦ s^(i:ℕ) * g i w) z₁ z₂ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [rectangleIntegral_const_mul]; dsimp [v]; ring
      _ = _ := by rw [← hsum]; exact congrArg (fun f ↦ c * rectangleIntegral f z₁ z₂) (funext hint)
  · have hK : 0 ≤ ‖c‖ * (8*|r|) * L / δ * B := by dsimp [L]; positivity
    by_cases hi : i < Q.natDegree
    · let j : Fin Q.natDegree := ⟨i,hi⟩
      have hg (w) (hw : w ∈ bnd) : ‖g j w‖ ≤ B/δ*L := by
        dsimp only [g]; rw [norm_mul]; exact mul_le_mul (hM w hw) (hD w hw i) (norm_nonneg _) (div_nonneg hB hδ.le)
      have hr := norm_rectangleIntegral_le hx hy hg
      dsimp only [P]; rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
      change ‖c * rectangleIntegral (g j) z₁ z₂‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ ‖c‖ * (2*((a - -a)+(b - -b)) * (B/δ*L)) := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        _ ≤ ‖c‖ * ((8*|r|) * (B/δ*L)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg hB hδ.le) (by dsimp [L,R]; positivity))
          linarith [le_abs_self r]
        _ = _ := by dsimp only [L,R]; ring
    · dsimp only [P]; rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),norm_zero]
      exact hK

/-- Paper: Theorem 6.1.1.1, p. 294. The contour polynomial interpolates the
whole group, including multiplicities. Its coefficients are bounded in terms
of the boundary supremum of H independently of the separation of the nodes. -/
private theorem rectangle_principal_parts : rectanglePrincipalParts := by
  classical
  intro d r A δ hδ
  let c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  refine ⟨‖c‖ * (8*|r|) * (((d:ℝ)+1) * (max 1 (2*|r|))^d * |A|) / δ, by positivity, ?_⟩
  intro a b Q U V B ha hb hra hrb hn hd hA K Γ hU hV hu hΓ
  have hx : -a ≤ a := by linarith
  have hy : -b ≤ b := by linarith
  let h (z : ℂ) := V z / U z
  have hh : AnalyticOnNhd ℂ h K := fun z hz ↦ (hV z hz).div (hU z hz) (hu z hz)
  have hcont : ContinuousOn h Γ := fun z hz ↦ (hh z (rect_boundary_mem_closed hx hy hz)).continuousAt.continuousWithinAt
  have hQ (w : ℂ) (hw : w ∈ Γ) : Q.eval w ≠ 0 := (hΓ w hw).1
  have hB : 0 ≤ B := by
    let w : ℂ := ⟨a,b⟩
    have hw : w ∈ Γ := mem_rectBoundary_iff.mpr (Or.inl ⟨right_mem_Icc.mpr hx,Or.inr rfl⟩)
    exact (norm_nonneg _).trans (hΓ w hw).2.2
  have hM (w : ℂ) (hw : w ∈ Γ) : ‖h w / Q.eval w‖ ≤ B / δ := by
    dsimp only [h]; rw [div_right_comm,norm_div]
    exact div_le_div₀ hB (hΓ w hw).2.2 hδ (hΓ w hw).2.1
  obtain ⟨P,hP,hEval,hbound⟩ := rectangle_interpolation_polynomial ha hb hra hrb hδ Q hn hd hA h hcont hQ hM hB
  refine ⟨P,hP,hEval,?_,hbound⟩
  intro z hz hi
  let O := Ioo (-a) a ×ℂ Ioo (-b) b
  have ho : IsOpen O := isOpen_Ioo.reProdIm isOpen_Ioo
  have hzO : z ∈ O := ⟨hz,hi⟩
  have hdis (w : ℂ) (hw : w ∈ O) : w ∉ Γ := by
    intro hmem
    rcases mem_rectBoundary_iff.mp hmem with (⟨_,h'|h'⟩ | ⟨_,h'|h'⟩)
    · exact hw.2.1.ne' h'
    · exact hw.2.2.ne h'
    · exact hw.1.1.ne' h'
    · exact hw.1.2.ne h'
  have he (w : ℂ) (hw : w ∈ O) :
      P.eval w = h w - Q.eval w * rectangleRemainderIntegral h Q.eval (-a) a (-b) b w := by
    rw [hEval,rect_interpolant_local Q.differentiable hx hy hh hQ (hdis w hw),
      rectangleIntegral_sub_inv (z := ⟨-a,-b⟩) (w := ⟨a,b⟩) hw]
    have hne : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  have hR := (rect_remainder_holomorphic Q.differentiable hx hy hcont hQ).analyticAt
    ((isClosed_rectBoundary _ _ _ _).isOpen_compl.mem_nhds (hdis z hzO))
  refine ⟨fun w ↦ U w * rectangleRemainderIntegral h Q.eval (-a) a (-b) b w,
    (hU z ⟨Ioo_subset_Icc_self hz,Ioo_subset_Icc_self hi⟩).mul hR,?_⟩
  have hQ₀ : Q ≠ 0 := fun h ↦ by simp [h] at hn
  have hroots : {w : ℂ | Q.eval w = 0}.Finite := Q.finite_setOfPred_isRoot hQ₀
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hzO), nhdsNE_le_cofinite z hroots.compl_mem_cofinite] with w hw hwQ
  have hnQ : Q.eval w ≠ 0 := hwQ
  have hnU := hu w ⟨Ioo_subset_Icc_self hw.1,Ioo_subset_Icc_self hw.2⟩
  rw [he w hw]
  dsimp only [h]
  field_simp
  ring

end RectangleHermite

local notation "dataAt(" x "," w ")" => pairAtCharacter (F := F) (S := S) (w) ((x).1.val,(x).2.val)
local notation "Glued(" w "," a ")" => gluedArchData τ hτ (w) (a)
local notation "Mpair(" w ")" => templatePair τ hτ (w)
local notation "wt(" gen "," w "," k ")" => (1 + ((gen).wordLength (w) : ℝ))^(k)

private theorem finiteTemplate_continuous (w : Ω) : Continuous (finiteTemplateTest τ hτ w) := by
  let Z := FinestLocallyConvex (⨂[ℂ] v : S, SchwartzBruhat (Multiplicative (v.val.adicCompletion F)))
  let : T2Space ArchTest := schwartzBruhat_eval_t2
  let : T2Space Z := finestLocallyConvex_t2 _
  let T := (LinearMap.id : InductiveTensor ArchTest Z →ₗ[ℂ] InductiveTensor ArchTest Z)
  have h := ((continuous_inductiveTensor_iff T).mp continuous_id).2
  exact (sAdeleSchwartz_inductiveTensor_equiv F S).choose.continuous.comp (h _)

/-- Eventual seminorm estimates against a summable budget give convergence
of the series, including for seminorms not used in the first few cutoffs. -/
private theorem summable_with_budgets {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [PolynormableSpace ℂ E]
    {f : ℕ → E} {b : ℕ → ℝ} (hb : Summable b)
    (hq : ∀ q : Seminorm ℂ E, Continuous q → ∃ C : ℝ, ∀ᶠ j in atTop, q (f j) ≤ C*b j) :
    Summable f := by
  apply summable_of_summable_seminorms (PolynormableSpace.withSeminorms ℂ E)
  intro p
  obtain ⟨C,hC⟩ := hq p.1 p.2
  apply Summable.of_norm_bounded_eventually (hb.mul_left C)
  simpa only [Real.norm_of_nonneg (apply_nonneg _ _),Nat.cofinite_eq_atTop] using hC

private theorem seminorm_sum_le_budget {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (p : Seminorm ℂ E) (hp : Continuous p) {f : ℕ → E} {g : E} (hf : HasSum f g)
    {b : ℕ → ℝ} (hb : Summable b) (h : ∀ j, p (f j) ≤ b j) : p g ≤ ∑' j, b j := by
  apply le_of_tendsto_of_tendsto ((hp.tendsto g).comp hf) hb.hasSum
  exact Filter.Eventually.of_forall fun s ↦ (Finset.le_sum_of_subadditive p (map_zero _).le
    (map_add_le_add p) s f).trans (Finset.sum_le_sum fun j _ ↦ h j)

/-- The positive and reflected Mellin formulae give a continuous linear
functional of the pair at every point, including the two exterior lines. -/
private def gluedValue (w : Ω) (z : ℂ) : ScalarPair →L[ℂ] ℂ where
  toFun a := gluedArchData τ hτ w a z
  map_add' a b := by unfold gluedArchData; split <;> exact mul_add _ _ _
  map_smul' c a := by
    unfold gluedArchData
    split <;> change _ * (c * _) = c * (_ * _) <;> ring
  cont := by
    by_cases h : 0 < z.re
    · change Continuous (fun a : ScalarPair ↦ if 0 < z.re then _ else _)
      simp only [ite_eq_left h]
      exact continuous_const.mul ((bergman_eval_continuous isOpen_Ioi ordConnected_Ioi nonempty_Ioi z h).comp continuous_fst)
    · change Continuous (fun a : ScalarPair ↦ if 0 < z.re then _ else _)
      simp only [ite_eq_right h]
      have hz : z.re ∈ I₋ := lt_of_le_of_lt (le_of_not_gt h) zero_lt_one
      exact continuous_const.mul ((bergman_eval_continuous isOpen_Iio ordConnected_Iio nonempty_Iio z hz).comp continuous_snd)

private theorem boundaryBound_series (m N : ℕ) (w : Ω) {f : ℕ → ArchTest} {g : ArchTest} (hs : HasSum f g)
    {b : ℕ → ℝ} (hb : Summable b) (h : ∀ j, boundaryBound m N (Glued(w,Mpair(w) (f j))) (b j)) :
    boundaryBound m N (Glued(w,Mpair(w) g)) (∑' j,b j) := by
  intro z hz
  let L := (gluedValue τ hτ w z).toLinearMap.comp (Mpair(w))
  have hL : Continuous L := (gluedValue τ hτ w z).continuous.comp
    ((pairAtCharacter w).continuous.comp ((Trel).continuous.comp
      ((sLocalAdelicTheta F S).ker.continuous_mkQ.comp (finiteTemplate_continuous τ hτ w))))
  let c : ℝ≥0 := ⟨(1+|z.im|)^N,by positivity⟩
  let B : Seminorm ℂ ArchTest := c • (normSeminorm ℂ ℂ).comp L
  have hc : Continuous B := continuous_const.mul hL.norm
  exact seminorm_sum_le_budget B hc hs hb (fun j ↦ h j z hz)

private theorem boundaryBound_sub_data (w : Ω) {a b : ScalarPair} {m N : ℕ} {A B : ℝ}
    (ha : boundaryBound m N (Glued(w,a)) A) (hb : boundaryBound m N (Glued(w,b)) B) :
    boundaryBound m N (Glued(w,a-b)) (A+B) := by
  intro z hz
  have he : Glued(w,a-b) z = Glued(w,a) z - Glued(w,b) z := by
    unfold gluedArchData
    split <;> exact mul_sub _ _ _
  rw [he]
  calc
    _ ≤ (1+|z.im|)^N * (‖Glued(w,a) z‖ + ‖Glued(w,b) z‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ A+B := by rw [mul_add]; exact add_le_add (ha z hz) (hb z hz)

/-- Heights on a single candidate line form clusters with a uniform diameter
and a gap between the convex hulls of any two distinct clusters. -/
private def lineClusterCover : Prop :=
  ∀ (s : Finset ℝ) (δ : ℝ), 0 < δ → ∃ G : Finset (Finset ℝ),
    (∀ u ∈ G, u.Nonempty ∧ u ⊆ s) ∧ (∀ x ∈ s, ∃ u ∈ G, x ∈ u) ∧
    (∀ u ∈ G, ∀ x ∈ u, ∀ y ∈ u, x-y ≤ (u.card : ℝ)*δ) ∧
    ∀ u ∈ G, ∀ v ∈ G, u ≠ v →
      (∀ x ∈ u, ∀ y ∈ v, x+δ < y) ∨ (∀ y ∈ v, ∀ x ∈ u, y+δ < x)

/-- Paper: Theorem 6.1.1.1, p. 294. On a single vertical line, append the
next height to the preceding group precisely when its gap is at most δ. -/
private theorem separated_height_clusters : lineClusterCover := by
  classical
  intro s δ hδ
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp⟩
  | insert a s hmax ih =>
    obtain ⟨G,hG,hcover,hd,hs⟩ := ih
    let before (u v : Finset ℝ) := ∀ x ∈ u, ∀ y ∈ v, x+δ < y
    have old (u) (hu : u ∈ G) : u.Nonempty ∧ u ⊆ insert a s :=
      ⟨(hG u hu).1,(hG u hu).2.trans (Finset.subset_insert ..)⟩
    by_cases h : ∃ y ∈ s, a ≤ y+δ
    · obtain ⟨y,hy,hay⟩ := h
      obtain ⟨u,hu,hyu⟩ := hcover y hy
      let u' := insert a u
      let H := G.erase u
      have ha : a ∉ u := fun ha ↦ (hmax a ((hG u hu).2 ha)).false
      have hsize : (u'.card : ℝ) = u.card + 1 := by simp [u',Finset.card_insert_of_notMem ha]
      have hp {v} (hv : v ∈ H) : before v u' := by
        obtain ⟨hne,hvG⟩ := Finset.mem_erase.mp hv
        rcases hs v hvG u hu hne with hsep | hsep
        · intro b hb t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact (hsep b hb y hyu).trans (hmax y hy)
          · exact hsep b hb t ht
        · obtain ⟨b,hb⟩ := (hG v hvG).1
          exact False.elim (not_lt_of_ge (hay.trans (hsep y hyu b hb).le) (hmax b ((hG v hvG).2 hb)))
      refine ⟨insert u' H,?_,?_,?_,?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨Finset.insert_nonempty ..,Finset.insert_subset_insert _ (hG u hu).2⟩
        · exact old _ (Finset.mem_erase.mp hv).2
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
        obtain ⟨v,hv,hxv⟩ := hcover x hx
        by_cases he : v = u
        · subst v; exact ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_of_mem hxv⟩
        · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hv⟩),hxv⟩
      · intro v hv x hx t ht
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [hsize,add_mul,one_mul]
          change x ∈ insert a u at hx
          change t ∈ insert a u at ht
          rcases Finset.mem_insert.mp hx with hxa | hxu <;> rcases Finset.mem_insert.mp ht with hta | htu
          · rw [hxa,hta,sub_self]; positivity
          · linarith [hd u hu y hyu t htu]
          · linarith [hmax x ((hG u hu).2 hxu),mul_nonneg (Nat.cast_nonneg (α := ℝ) u.card) hδ.le]
          · linarith [hd u hu x hxu t htu]
        · exact hd v (Finset.mem_erase.mp hv).2 x hx t ht
      · intro v hv w hw hne
        rcases Finset.mem_insert.mp hv with rfl | hv <;> rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (hne rfl).elim
        · exact Or.inr (hp hw)
        · exact Or.inl (hp hv)
        · exact hs v (Finset.mem_erase.mp hv).2 w (Finset.mem_erase.mp hw).2 hne
    · have hp {u} (hu : u ∈ G) : before u {a} := fun x hx y hy ↦ by
        obtain rfl := Finset.mem_singleton.mp hy
        exact lt_of_not_ge fun ha ↦ h ⟨x,(hG u hu).2 hx,ha⟩
      refine ⟨insert {a} G,?_,?_,?_,?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)⟩
        · exact old u hu
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨_,Finset.mem_insert_self ..,Finset.mem_singleton_self _⟩
        obtain ⟨u,hu,hxu⟩ := hcover x hx
        exact ⟨u,Finset.mem_insert_of_mem hu,hxu⟩
      · intro u hu x hx y hy
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa only [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy,sub_self,Finset.card_singleton,Nat.cast_one,one_mul] using hδ.le
        · exact hd u hu x hx y hy
      · intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (hne rfl).elim
        · exact Or.inr (hp hv)
        · exact Or.inl (hp hu)
        · exact hs u hu v hv hne
/-- The finite Euler denominator is bounded throughout every closed right
half-plane, uniformly in the unit character. -/
private theorem finite_denominator_bound (l : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ (w : Ω) (z : ℂ), l ≤ z.re → ‖finiteChartDenominator τ hτ w z‖ ≤ C := by
  have hf (v : S) : ∃ C ≥ (0:ℝ), ∀ (w : Ω) (z : ℂ), l ≤ z.re →
      ‖(finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (twist(liftχ(w),z))))⁻¹‖ ≤ C := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    obtain ⟨C,hC,h⟩ := (finite_inverse_bounds v.val l l).1
    exact ⟨C,hC,fun w z hz ↦ by simpa only [hi] using h (liftχ(w).comp i) z hz⟩
  choose C hC h using hf
  refine ⟨∏ v,C v,Finset.prod_nonneg fun v _ ↦ hC v,fun w z hz ↦ ?_⟩
  rw [finiteChartDenominator,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ h v w z hz)

/-- The progressions start at the exponential and angular parameters of the
Archimedean gamma factors. Their spacings are two at real factors and one at
complex factors. Outside their disks the finite-cleared multiplier has joint
polynomial growth on every bounded strip. -/
private def relativeMultiplierEstimate (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) : Prop :=
  ∃ (t : InfinitePlace F → Λ(V) → ℂ) (k : InfinitePlace F → Λ(V) → ℝ) (step : InfinitePlace F → ℝ),
    (∀ v w, (t v w).re = 0) ∧ (∀ v w, 0 ≤ k v w) ∧ (∀ v w, ∃ j : ℕ, k v w = (j : ℝ)/2) ∧ (∀ v, step v = 2 ∨ step v = 1) ∧
    ∀ l r δ : ℝ, 0 < δ → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w (z : ℂ), z.re ∈ Icc l r →
      (∀ v (j : ℕ), δ ≤ ‖z+t v w+(k v w:ℂ)+(step v:ℂ)*j‖) →
      ‖finiteChartDenominator τ hτ w.val z * ρ(w.val,z)‖ ≤ C*(1+(gen.wordLength w : ℝ)+|z.im|)^N

private theorem relative_multiplier_estimate (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) : relativeMultiplierEstimate τ hτ V gen := by
  obtain ⟨χ,hχ⟩ := normalized_character_hom τ hτ
  obtain ⟨t,k,s,ht,hk,hhalf,hs,h⟩ := finite_cleared_rho_off_candidates gen (χ.comp (Λ(V)).subtype)
  refine ⟨t,k,s,ht,hk,hhalf,hs,fun l r δ hδ ↦ ?_⟩
  simpa only [finiteChartDenominator,MonoidHom.comp_apply,Subgroup.coe_subtype,hχ] using h l r δ hδ

/-- Paper: Theorem 6.1.1.1, p. 294. Above the finitely many candidate
heights of one character, the two chart bounds control its glued datum
on every bounded strip. -/
private theorem high_glued_decay (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (hM : relativeMultiplierEstimate τ hτ V gen)
    (w : Λ(V)) (a : ScalarPair) (ha : a ∈ sLocalZetaMatching liftχ(w.val)) :
    ∀ l r : ℝ, l ≤ r → ∀ N : ℕ, ∃ T C : ℝ, ∀ z : ℂ,
      z.re ∈ Icc l r → T ≤ |z.im| → (1+|z.im|)^N * ‖Glued(w.val,a) z‖ ≤ C := by
  classical
  obtain ⟨t,k,s,_,_,_,_,h⟩ := hM
  intro l r _ N
  obtain ⟨C,d,hC,hbound⟩ := h l r 1 one_pos
  obtain ⟨D,hD,hden⟩ := finite_denominator_bound τ hτ (1/2)
  obtain ⟨U,hu⟩ := bergman_abs_height_bounded a.1 (a := 1/2) (b := max (1/2) r) (le_max_left ..)
    (fun z hz ↦ (by norm_num : (0:ℝ)<1/2).trans_le hz.1) N
  obtain ⟨B,hb⟩ := bergman_abs_height_bounded a.2 (a := min l (1/2)) (b := 1/2) (min_le_right ..)
    (fun z hz ↦ hz.2.trans_lt (by norm_num : (1/2:ℝ)<1)) (N+d)
  let W : ℝ := 1+(gen.wordLength w:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let T := 1+ ∑ v, |(t v w).im|
  refine ⟨T,max (D*U) ((C*W^d)*B),fun z hz him ↦ ?_⟩
  by_cases hp : 1/2 ≤ z.re
  · have hpos : 0 < z.re := by linarith
    rw [gluedArchData,ite_eq_left hpos,norm_mul,mul_left_comm]
    exact (mul_le_mul (hden w.val z hp) (hu z ⟨hp,hz.2.trans (le_max_right ..)⟩)
      (by positivity) hD).trans (le_max_left ..)
  · have hleft : Glued(w.val,a) z = (finiteChartDenominator τ hτ w.val z * ρ(w.val,z)) * a.2.val z := by
      by_cases hpos : 0 < z.re
      · rw [gluedArchData,ite_eq_left hpos,(mem_sLocalZetaMatching liftχ(w.val) a).mp ha (show z.re ∈ I₀ from ⟨hpos,by linarith [lt_of_not_ge hp]⟩),mul_assoc]
      · exact ite_eq_right hpos
    have hnodes (v : InfinitePlace F) (j : ℕ) : 1 ≤ ‖z+t v w+(k v w:ℂ)+(s v:ℂ)*j‖ := by
      apply le_trans _ (Complex.abs_im_le_norm _)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.natCast_im,mul_zero,zero_mul,add_zero]
      have hv : |(t v w).im| ≤ ∑ u, |(t u w).im| := Finset.single_le_sum (f := fun u ↦ |(t u w).im|) (fun u _ ↦ abs_nonneg _) (Finset.mem_univ v)
      dsimp only [T] at him
      have htri : |z.im| ≤ |z.im+(t v w).im| + |(t v w).im| := by
        simpa only [add_sub_cancel_right] using abs_sub (z.im+(t v w).im) (t v w).im
      linarith only [htri,hv,him]
    have hgt : 1+(gen.wordLength w:ℝ)+|z.im| ≤ W*(1+|z.im|) := by
      dsimp only [W]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (gen.wordLength w)) (abs_nonneg z.im)]
    have hc : ‖finiteChartDenominator τ hτ w.val z * ρ(w.val,z)‖ ≤ (C*W^d)*(1+|z.im|)^d := by
      refine (hbound w z hz hnodes).trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgt d) hC
    rw [hleft,norm_mul]
    calc
      _ ≤ (1+|z.im|)^N * (((C*W^d)*(1+|z.im|)^d)*‖a.2.val z‖) := by gcongr
      _ = (C*W^d)*((1+|z.im|)^(N+d)*‖a.2.val z‖) := by rw [pow_add]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hb z ⟨(min_le_left ..).trans hz.1,(lt_of_not_ge hp).le⟩)
        (mul_nonneg hC (pow_nonneg hW _))).trans (le_max_right ..)
/-- The half-integer progression of each gamma factor stays at least a
quarter from the chosen negative Mellin line. -/
private theorem quarter_line_distance (m j : ℕ) (t : ℂ) (k s : ℝ) (ht : t.re = 0)
    (hk : ∃ d : ℕ, k = (d:ℝ)/2) (hs : s = 2 ∨ s = 1) (z : ℂ) (hz : z.re = -((m:ℝ)+1/4)) :
    (1/4 : ℝ) ≤ ‖z+t+(k:ℂ)+(s:ℂ)*j‖ := by
  obtain ⟨d,rfl⟩ := hk
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,
    Complex.ofReal_im,zero_mul,sub_zero,ht,hz,add_zero]
  by_contra! h
  rw [abs_lt] at h
  rcases hs with rfl | rfl
  · have h₁ : 2*m < d+4*j := by exact_mod_cast (show (2:ℝ)*m < d+4*j by linarith [h.1])
    have h₂ : d+4*j < 2*m+1 := by exact_mod_cast (show (d:ℝ)+4*j < 2*m+1 by linarith [h.2])
    omega
  · have h₁ : 2*m < d+2*j := by exact_mod_cast (show (2:ℝ)*m < d+2*j by linarith [h.1])
    have h₂ : d+2*j < 2*m+1 := by exact_mod_cast (show (d:ℝ)+2*j < 2*m+1 by linarith [h.2])
    omega

private theorem negative_boundary_multiplier (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (hM : relativeMultiplierEstimate τ hτ V gen) (m : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ (w : Λ(V)) (z : ℂ), z.re = -((m : ℝ)+1/4) →
      ‖finiteChartDenominator τ hτ w.val z * ρ(w.val,z)‖ ≤ C*((1+(gen.wordLength w:ℝ))*(1+|z.im|))^d := by
  let l : ℝ := -((m:ℝ)+1/4)
  obtain ⟨t,k,s,ht,_,hhalf,hstep,hmul⟩ := hM
  refine (hmul l l (1/4) (by norm_num)).elim fun C h ↦ ?_
  refine h.elim fun d hc ↦ ⟨C,d,hc.1,fun w z hz ↦ ?_⟩
  have hb := hc.2 w z ⟨hz.ge,hz.le⟩ (fun v j ↦ quarter_line_distance m j (t v w) (k v w) (s v)
    (ht v w) (hhalf v w) (hstep v) z hz)
  have hh : 1+(gen.wordLength w:ℝ)+|z.im| ≤ (1+(gen.wordLength w:ℝ))*(1+|z.im|) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (gen.wordLength w)) (abs_nonneg z.im)]
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hc.1)

section

private theorem lowCluster_weighted_multiplier {D a : ℂ} {W H C Q : ℝ} {j N d : ℕ}
    (hW : 1 ≤ W) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hD : ‖D‖ ≤ C*(W*H)^d) (h : W^(j+d)*H^(N+d)*‖a‖ ≤ Q) :
    H^N * ‖D*a‖ ≤ C*Q/W^j := by
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hW) _)).mpr
  rw [norm_mul]
  calc
    _ ≤ H^N*(C*(W*H)^d*‖a‖)*W^j := by gcongr
    _ = C*(W^(j+d)*H^(N+d)*‖a‖) := by rw [mul_pow,pow_add,pow_add]; ring
    _ ≤ C*Q := mul_le_mul_of_nonneg_left h hC

end

section

private theorem lowCluster_strip_seminorm (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (I : Set ℝ) (ho : IsOpen I) (hc : I.OrdConnected)
    (hn : I.Nonempty) (l r : ℝ) (hl : l ≤ r) (hsub : Icc l r ⊆ I) (j N : ℕ) :
    ∃ p : Seminorm ℂ (sLocalRelativeChartLevel (F := F) (S := S) V I ho hc hn), Continuous p ∧
      ∀ (x : sLocalRelativeChartLevel (F := F) (S := S) V I ho hc hn) (w : Λ(V)) (z : ℂ),
        z.re ∈ Icc l r → wt(gen,w,j)*(1+|z.im|)^N*‖(coord(I,ho,hc,hn) x.val w.val).val z‖ ≤ p x := by
  let d : {u : ℝ × ℝ // u.1 ≤ u.2 ∧ Icc u.1 u.2 ⊆ I} :=
    ⟨(l,r),hl,hsub⟩
  let H := sLocalRelativeChartLevel_withSeminorms (F := F) (S := S) V I ho hc hn gen
  exact ⟨H.choose (d,j,N),H.choose_spec.1.continuous_seminorm _,fun x w z hz ↦
    (H.choose_spec.2 d j N x).1 ⟨w,z,hz,rfl⟩⟩

end

section

private theorem lowCluster_line_seminorm (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (I : Set ℝ) (ho : IsOpen I) (hc : I.OrdConnected)
    (hn : I.Nonempty) (σ : ℝ) (hσ : σ ∈ I) (j N : ℕ) :
    ∃ p : Seminorm ℂ (sLocalRelativeChartLevel (F := F) (S := S) V I ho hc hn), Continuous p ∧
      ∀ (x : sLocalRelativeChartLevel (F := F) (S := S) V I ho hc hn) (w : Λ(V)) (z : ℂ),
        z.re = σ → wt(gen,w,j)*(1+|z.im|)^N*‖(coord(I,ho,hc,hn) x.val w.val).val z‖ ≤ p x := by
  refine (lowCluster_strip_seminorm V gen I ho hc hn σ σ le_rfl
    (by simpa only [Icc_self,singleton_subset_iff] using hσ) j N).elim fun P hP ↦ ?_
  exact ⟨P,hP.1,fun x w z hz ↦ hP.2 x w z ⟨hz.ge,hz.le⟩⟩

end

section

/-- Form the weighted chart seminorm on the product before evaluating any
character. Its value records both line budgets. -/
private theorem lowCluster_paired_bounds {X Y : Type*}
    [AddGroup X] [SMul ℂ X] [TopologicalSpace X]
    [AddGroup Y] [SMul ℂ Y] [TopologicalSpace Y]
    (P : Seminorm ℂ X) (L : Seminorm ℂ Y) (hp : Continuous P) (hl : Continuous L)
    (a c : ℝ≥0) : ∃ Q : Seminorm ℂ (X × Y), Continuous Q ∧
      ∀ x : X × Y, Q x = a * P x.1 + c * L x.2 := by
  let fst : Seminorm ℂ (X × Y) :=
    { toFun := fun x ↦ P x.1
      map_zero' := map_zero P
      add_le' := fun x y ↦ map_add_le_add P x.1 y.1
      neg' := fun x ↦ map_neg_eq_map P x.1
      smul' := fun t x ↦ map_smul_eq_mul P t x.1 }
  let snd : Seminorm ℂ (X × Y) :=
    { toFun := fun x ↦ L x.2
      map_zero' := map_zero L
      add_le' := fun x y ↦ map_add_le_add L x.2 y.2
      neg' := fun x ↦ map_neg_eq_map L x.2
      smul' := fun t x ↦ map_smul_eq_mul L t x.2 }
  have hf : Continuous fst := hp.comp continuous_fst
  have hs : Continuous snd := hl.comp continuous_snd
  exact ⟨a • fst + c • snd,(hf.const_smul a).add (hs.const_smul c),fun _ ↦ rfl⟩

end


section

/-- Combine the two numerical chart estimates at a fixed datum and character.
The negative-line estimate pays for the multiplier by increasing both weights. -/
private theorem lowCluster_two_lines (m j N d : ℕ) (W p l : ℝ) (a c : ℝ≥0)
    (hW : 1 ≤ W) (hp : 0 ≤ p) (hl : 0 ≤ l) (u v D E f : ℂ → ℂ)
    (hu : ∀ z : ℂ, z.re = (m:ℝ)+2 → W^j*(1+|z.im|)^N*‖u z‖ ≤ p)
    (hv : ∀ z : ℂ, z.re = -((m:ℝ)+1/4) → W^(j+d)*(1+|z.im|)^(N+d)*‖v z‖ ≤ l)
    (hD : ∀ z : ℂ, z.re = (m:ℝ)+2 → ‖D z‖ ≤ a)
    (hE : ∀ z : ℂ, z.re = -((m:ℝ)+1/4) → ‖E z‖ ≤ c*(W*(1+|z.im|))^d)
    (hr : ∀ z : ℂ, z.re = (m:ℝ)+2 → f z = D z * u z)
    (hleft : ∀ z : ℂ, z.re = -((m:ℝ)+1/4) → f z = E z * v z) :
    boundaryBound m N f ((a*p+c*l)/W^j) := by
  intro z hz
  have hh : 1 ≤ 1+|z.im| := le_add_of_nonneg_right (abs_nonneg _)
  have hw := pow_nonneg (zero_le_one.trans hW) j
  rcases hz with hz | hz
  · rw [hleft z hz]
    exact (lowCluster_weighted_multiplier hW hh c.2 (hE z hz) (hv z hz)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg a.2 hp)) hw)
  · rw [hr z hz]
    have hd : ‖D z‖ ≤ (a:ℝ)*(W*(1+|z.im|))^0 := by simpa only [pow_zero,mul_one] using hD z hz
    exact (lowCluster_weighted_multiplier (d := 0) hW hh a.2 hd (hu z hz)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg c.2 hl)) hw)

end

section

/-- The two chart seminorms give their weighted sum on the common level. -/
private theorem lowCluster_stage_seminorm (V : OpenSubgroup finiteUnits)
    (P : Seminorm ℂ (sLocalRelativeChartLevel (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi))
    (L : Seminorm ℂ (sLocalRelativeChartLevel (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio))
    (hp : Continuous P) (hl : Continuous L) (a c : ℝ≥0) :
    ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧
      ∀ x : stage(V), Q x = a * P x.1 + c * L x.2 :=
  lowCluster_paired_bounds P L hp hl a c

end

section

/-- Paper: Theorem 6.1.1.1, p. 294. The two outer lines of the original
glued datum have arbitrary joint decay in the height and word length. -/
private theorem lowCluster_glued_boundary_seminorm (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (hM : relativeMultiplierEstimate τ hτ V gen)
    (m j N : ℕ) : ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧ ∀ (x : stage(V)) (w : Λ(V)),
      boundaryBound m N (Glued(w.val,dataAt(x,w.val))) (Q x / wt(gen,w,j)) := by
  let l : ℝ := -((m:ℝ)+1/4)
  let r : ℝ := m+2
  have hl : l ≤ 0 := by dsimp only [l]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr : 0 < r := by dsimp only [r]; positivity
  refine (negative_boundary_multiplier τ hτ V gen hM m).elim fun C hC ↦ ?_
  refine hC.elim fun d hc ↦ ?_
  refine (finite_denominator_bound τ hτ r).elim fun A ha ↦ ?_
  refine (lowCluster_line_seminorm V gen I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi r hr j N).elim fun P hP ↦ ?_
  refine (lowCluster_line_seminorm V gen I₋ isOpen_Iio ordConnected_Iio nonempty_Iio l (hl.trans_lt zero_lt_one) (j+d) (N+d)).elim fun L hL ↦ ?_
  let X := sLocalRelativeChartLevel (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi
  let Y := sLocalRelativeChartLevel (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio
  let u (x : X) (w : Λ(V)) := (coord₊ x.val w.val).val
  let v (y : Y) (w : Λ(V)) := (coord₋ y.val w.val).val
  let D (w : Λ(V)) := finiteChartDenominator τ hτ w.val
  let E (w : Λ(V)) (z : ℂ) := D w z * ρ(w.val,z)
  let f (x : X × Y) (w : Λ(V)) := Glued(w.val,dataAt(x,w.val))
  have hright (x : X × Y) (w : Λ(V)) (z : ℂ) (hz : z.re = r) :
      f x w z = D w z * u x.1 w z := ite_eq_left (hr.trans_eq hz.symm)
  have hleft (x : X × Y) (w : Λ(V)) (z : ℂ) (hz : z.re = l) :
      f x w z = E w z * v x.2 w z := ite_eq_right (not_lt.mpr (hz.le.trans hl))
  let a : ℝ≥0 := ⟨A,ha.1⟩
  let c : ℝ≥0 := ⟨C,hc.1⟩
  refine (lowCluster_stage_seminorm V P L hP.1 hL.1 a c).elim fun Q hQ ↦ ?_
  refine ⟨Q,hQ.1,?_⟩
  intro x w
  let W : ℝ := 1 + (gen.wordLength w : ℝ)
  have eqB := congrArg (fun q : ℝ ↦ boundaryBound m N (f x w) (q / W^j)) (hQ.2 x)
  apply eqB.mpr
  exact lowCluster_two_lines m j N d W (P x.1) (L x.2) a c
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (apply_nonneg _ _) (apply_nonneg _ _)
    (u x.1 w) (v x.2 w) (D w) (E w) (f x w) (hP.2 x.1 w) (hL.2 x.2 w)
    (fun z hz ↦ ha.2 w.val z hz.ge) (hc.2 w) (hright x w) (hleft x w)

end

section

/-- Candidate number `j` of the local numerator in the unshifted unitary chart.
The place is retained even when its candidate coincides with another place's. -/
private def lowCluster_node (w : Ω) (v : InfinitePlace F) (j : ℕ) : ℂ :=
  open Classical in
  let c := sLocalInfiniteRestriction v (twist(liftχ(w), 0))
  if hv : v.IsReal then
    let e := (realLocalEulerParameters v hv c).exists.choose
    (-e.1 - (e.2.val : ℂ) - 2 * j)
  else
    let e := (complexLocalEulerParameters v (InfinitePlace.not_isReal_iff_isComplex.mp hv) c).exists.choose
    (-e.1 - (e.2.natAbs : ℂ) / 2 - j)

end

section

/-- The shift of the actual numerator has zero real radial part. In half-level
units the initial level is twice the sign parity or the absolute angular weight,
and the step is respectively four or two. -/
private theorem lowCluster_levels (w : Ω) (v : InfinitePlace F) :
    ∃ b t : ℕ, 0 < t ∧ ∃ y : ℝ, ∀ j : ℕ, lowCluster_node τ hτ w v j =
      ⟨-((b+t*j : ℕ) : ℝ)/2, y⟩ := by
  classical
  let c := sLocalInfiniteRestriction v (twist(liftχ(w), 0))
  have hunit (x : v.Completionˣ) : ‖c x‖ = 1 := by
    change ‖(liftχ(w) _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  by_cases hv : v.IsReal
  · let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm
    let i : ℝˣ →ₜ* v.Completionˣ := ⟨Units.map e.toMonoidHom,
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.units_map _⟩
    obtain ⟨p,hp,hs⟩ := (existsUnique_realUnits_character_parameters (c.comp i)
      (fun x ↦ hunit (i x))).exists
    have he := (realLocalEulerParameters v hv c).unique
      (realLocalEulerParameters v hv c).exists.choose_spec hs
    refine ⟨2*p.2.val,4,by decide,-p.1.im,fun j ↦ ?_⟩
    rw [lowCluster_node, dite_eq_left hv]
    change -(realLocalEulerParameters v hv c).exists.choose.1 - _ - _ = _
    rw [he]
    apply Complex.ext <;> simp [hp]
    ring
  · let hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv').symm
    let i : ℂˣ →ₜ* v.Completionˣ := ⟨Units.map e.toMonoidHom,
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm.continuous.units_map _⟩
    obtain ⟨p,hp,hs⟩ := (existsUnique_complexUnits_character_parameters (c.comp i)
      (fun x ↦ hunit (i x))).exists
    have he := (complexLocalEulerParameters v hv' c).unique
      (complexLocalEulerParameters v hv' c).exists.choose_spec hs
    refine ⟨p.2.natAbs,2,by decide,-p.1.im,fun j ↦ ?_⟩
    rw [lowCluster_node, dite_eq_right hv]
    change -(complexLocalEulerParameters v hv' c).exists.choose.1 - _ - _ = _
    rw [he]
    apply Complex.ext <;> simp [hp]
    ring

end

section

/-- The selected places and their progression indices on one candidate level.
All polynomials and rectangles below use coordinates relative to the centre. -/
private structure lowCluster_Box (ι : Type*) where
  center : ℂ
  a : ℝ
  b : ℝ
  places : Finset ι
  index : ι → ℕ

end

section

/-- One linear factor per selected place, including repeated roots. -/
private def lowCluster_polynomial {ι : Type*} (R : lowCluster_Box ι) (Z : ι → ℕ → ℂ) :=
  ∏ v ∈ R.places, (Polynomial.X - Polynomial.C (Z v (R.index v) - R.center))

end

section

/-- Geometry of a single low cluster. The closed rectangle contains exactly
its selected place-labelled candidates, all on the same vertical line. -/
private structure lowCluster_Fits {ι : Type*} (R : lowCluster_Box ι) (Z : ι → ℕ → ℂ)
    (m : ℕ) (radius δ : ℝ) : Prop where
  nonempty : R.places.Nonempty
  a_pos : 0 < R.a
  b_pos : 0 < R.b
  a_le : R.a ≤ radius / 4
  b_le : R.b ≤ radius / 4
  level : R.center.re ∈ Icc (-((m : ℝ) + 1/4)) 0
  same_level : ∀ v ∈ R.places, (Z v (R.index v)).re = R.center.re
  interior : ∀ v ∈ R.places, Z v (R.index v) - R.center ∈
    Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b
  exhaustive : ∀ v j, Z v j - R.center ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b →
    v ∈ R.places ∧ j = R.index v
  distance : ∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ∀ v j, δ ≤ ‖R.center + z - Z v j‖

end

section

/-- Geometry of the rectangle at one half-level. At other levels the real
coordinate is separated by at least one half. On this level the gap between
clusters separates the horizontal edges from every unselected height. -/
private theorem lowCluster_box_edges {ι : Type*} (Z : ι → ℕ → ℂ) (level : ι → ℕ → ℕ)
    (y : ι → ℝ) (he : ∀ v j, Z v j = ⟨-(level v j : ℝ)/2, y v⟩)
    (m k : ℕ) (hk : k ≤ 2*m) (radius δ lo hi : ℝ)
    (hδ : 0 < δ) (hd : δ ≤ 1/8) (hlo : lo ≤ hi) (hw : (hi-lo)/2 + δ ≤ radius/4)
    (h : Finset ι) (hne : h.Nonempty) (idx : ι → ℕ)
    (hsel : ∀ v ∈ h, level v (idx v) = k ∧ y v ∈ Icc lo hi)
    (hother : ∀ v j, level v j = k →
      (v ∈ h ∧ j = idx v) ∨ y v + 4*δ < lo ∨ hi + 4*δ < y v) :
    let R : lowCluster_Box ι := ⟨⟨-(k:ℝ)/2,(lo+hi)/2⟩,δ,(hi-lo)/2+δ,h,idx⟩
    lowCluster_Fits R Z m radius δ := by
  let c : ℂ := ⟨-(k:ℝ)/2,(lo+hi)/2⟩
  let b := (hi-lo)/2 + δ
  have hb : 0 < b := by dsimp [b]; linarith
  have hx (v j) (hx : level v j ≠ k) : 1/2 ≤ |(Z v j).re-c.re| := by
    rw [he, abs_sub_comm, le_abs]
    rcases lt_or_gt_of_ne hx with h | h
    · have hh : (level v j : ℝ)+1 ≤ k := by exact_mod_cast h
      exact Or.inr (by dsimp [c]; linarith)
    · have hh : (k : ℝ)+1 ≤ level v j := by exact_mod_cast h
      exact Or.inl (by dsimp [c]; linarith)
  have sep (z : ℂ) (hz : z.re ∈ Icc (-δ) δ) (v j) (hn : level v j ≠ k) :
      δ ≤ |(c+z-Z v j).re| := by
    have ht := abs_sub (c.re+z.re-(Z v j).re) z.re
    rw [show c.re+z.re-(Z v j).re-z.re = c.re-(Z v j).re by ring, abs_sub_comm] at ht
    have hz' := abs_le.mpr hz
    change δ ≤ |c.re + z.re - (Z v j).re|
    linarith [hx v j hn]
  refine ⟨hne,hδ,hb,by linarith,hw,?_,?_,?_,?_,?_⟩
  · have hk' : (k : ℝ) ≤ 2*m := by exact_mod_cast hk
    exact ⟨by dsimp; linarith, by dsimp; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  · intro v hv
    simp only [he, (hsel v hv).1]
  · intro v hv
    obtain ⟨hl,hy₁,hy₂⟩ := hsel v hv
    change (Z v (idx v)-c).re ∈ Ioo (-δ) δ ∧ (Z v (idx v)-c).im ∈ Ioo (-b) b
    rw [he]
    dsimp [c,b]
    rw [hl]
    constructor <;> constructor <;> linarith
  · intro v j hz
    change (Z v j-c).re ∈ Icc (-δ) δ ∧ (Z v j-c).im ∈ Icc (-b) b at hz
    have hk' : level v j = k := by
      by_contra hn
      have hh := abs_le.mpr hz.1
      change |(Z v j).re-c.re| ≤ δ at hh
      linarith [hx v j hn]
    rcases hother v j hk' with h | h | h
    · exact h
    all_goals
      have hy := hz.2
      rw [he] at hy
      dsimp [c,b] at hy
      obtain ⟨hy₁,hy₂⟩ := hy
      exfalso
      linarith
  · intro z hz v j
    change δ ≤ ‖c+z-Z v j‖
    have hcl := rect_boundary_mem_closed (le_trans (neg_nonpos.mpr hδ.le) hδ.le)
      (le_trans (neg_nonpos.mpr hb.le) hb.le) hz
    by_cases heq : level v j = k
    · rw [he, heq]
      rcases mem_rectBoundary_iff.mp hz with ⟨_, hy⟩ | ⟨_, hx'⟩
      · apply le_trans _ (Complex.abs_im_le_norm _)
        change δ ≤ |(lo+hi)/2 + z.im - y v|
        rcases hother v j heq with hs | hs | hs
        · have hh := (hsel v hs.1).2
          rcases hy with hy | hy <;> rw [hy, le_abs] <;> dsimp [b] <;>
            first | left; linarith [hh.1,hh.2] | right; linarith [hh.1,hh.2]
        all_goals
          rcases hy with hy | hy <;> rw [hy, le_abs] <;> dsimp [b] <;>
            first | left; linarith | right; linarith
      · apply le_trans _ (Complex.abs_re_le_norm _)
        change δ ≤ |-(k:ℝ)/2 + z.re - (-(k:ℝ)/2)|
        rw [add_sub_cancel_left]
        rcases hx' with h | h <;> simp [h, abs_of_pos hδ]
    · exact (sep z hcl.1 v j heq).trans (Complex.abs_re_le_norm _)

end

section

/-- Paper: Theorem 6.1.1.1, p. 294. Group the heights on each half-integer
level using the separated height cover, then recover *all* places over each
height. The strip bounds the number of groups uniformly in the character. -/
private theorem lowCluster_cover (hcluster : lineClusterCover) (m : ℕ)
    (radius : ℝ) (hr : 0 < radius) (hr' : radius ≤ 1) :
    ∃ δ > (0 : ℝ), ∃ J : ℕ, ∀ w : Ω,
      let Z := lowCluster_node τ hτ w
      ∃ (u : Finset ℕ) (R : ℕ → lowCluster_Box (InfinitePlace F)), u.card ≤ J ∧
        (∀ i ∈ u, lowCluster_Fits (R i) Z m radius δ) ∧
        (∀ v j, -((m : ℝ) + 1/4) ≤ (Z v j).re →
          ∃ i ∈ u, v ∈ (R i).places ∧ j = (R i).index v) ∧
        ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
          Disjoint (((R i).places).image fun v ↦ Z v ((R i).index v))
            (((R j).places).image fun v ↦ Z v ((R j).index v)) := by
  classical
  let d := Fintype.card (InfinitePlace F)
  let δ := radius / (32*((d : ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have heδ : 32*((d : ℝ)+1)*δ = radius := by dsimp [δ]; field_simp
  have hdδ : δ ≤ 1/8 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hδ.le]
  refine ⟨δ,hδ,(2*m+1)*2^d,fun w ↦ ?_⟩
  let Z := lowCluster_node τ hτ w
  choose b t ht y he using lowCluster_levels τ hτ w
  let level (v : InfinitePlace F) (j : ℕ) := b v+t v*j
  let active (k : ℕ) := Finset.univ.filter fun v ↦ ∃ j, level v j = k
  let idx (k : ℕ) (v : InfinitePlace F) :=
    if h : ∃ j, level v j = k then h.choose else 0
  have ha {v k} (h : v ∈ active k) : level v (idx k v) = k := by
    have hv := (Finset.mem_filter.mp h).2
    simp only [idx, dite_eq_left hv, hv.choose_spec]
  have hj {v j k} (h : level v j = k) : j = idx k v := by
    have h' := ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j,h⟩⟩ : v ∈ active k)
    exact Nat.eq_of_mul_eq_mul_left (ht v) (Nat.add_left_cancel (h.trans h'.symm))
  let heights (k : ℕ) := (active k).image y
  choose G hG hcov hdiam hgap using fun k ↦ hcluster (heights k) (4*δ) (by positivity)
  let keys := (Finset.range (2*m+1) ×ˢ (Finset.univ.image y).powerset).filter
    fun q ↦ q.2 ∈ G q.1
  have hkey {k : ℕ} {s : Finset ℝ} (hk : k ≤ 2*m) (hs : s ∈ G k) : (k,s) ∈ keys := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_powerset.mpr ?_⟩,hs⟩
    exact (hG k s hs).2.trans (Finset.image_subset_image (Finset.subset_univ _))
  have hcard : keys.card ≤ (2*m+1)*2^d := by
    refine (Finset.card_filter_le ..).trans ?_
    rw [Finset.card_product (Finset.range (2*m+1)) _, Finset.card_range, Finset.card_powerset]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Finset.card_image_le.trans (le_of_eq Finset.card_univ)))
  let places (k : ℕ) (s : Finset ℝ) := (active k).filter fun v ↦ y v ∈ s
  have box (q : keys) : ∃ R : lowCluster_Box (InfinitePlace F), lowCluster_Fits R Z m radius δ ∧
      R.places = places q.val.1 q.val.2 ∧ R.index = idx q.val.1 := by
    let k := q.val.1
    let s := q.val.2
    obtain ⟨hm',hs⟩ := Finset.mem_filter.mp q.property
    have hk : k ≤ 2*m := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hm').1)
    have hs' := (hG k s hs).1
    let lo := s.min' hs'
    let hi := s.max' hs'
    have hlo : lo ∈ s := s.min'_mem hs'
    have hhi : hi ∈ s := s.max'_mem hs'
    have hle (a) (ha : a ∈ s) : a ∈ Icc lo hi := ⟨s.min'_le _ ha, s.le_max' _ ha⟩
    have hsd : s.card ≤ d := (Finset.card_le_card (hG k s hs).2).trans
      (Finset.card_image_le.trans (Finset.card_le_univ _))
    have hw : (hi-lo)/2+δ ≤ radius/4 := by
      have hl : (s.card : ℝ)* (4*δ) ≤ d*(4*δ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsd) (by positivity)
      nlinarith [hdiam k s hs hi hhi lo hlo]
    obtain ⟨v,hv,hvy⟩ := Finset.mem_image.mp ((hG k s hs).2 hlo)
    have hn : (places k s).Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,hvy ▸ hlo⟩⟩
    refine ⟨_,lowCluster_box_edges Z level y he m k hk radius δ lo hi hδ hdδ (hle hi hhi).1 hw
      (places k s) hn (idx k) ?_ ?_, rfl, rfl⟩
    · intro v hv
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hv
      exact ⟨ha h₁, hle _ h₂⟩
    · intro v j heq
      have hv : v ∈ active k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,heq⟩⟩
      by_cases hys : y v ∈ s
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hv,hys⟩, hj heq⟩
      obtain ⟨s',hs',hys'⟩ := hcov k (y v) (Finset.mem_image_of_mem y hv)
      rcases hgap k s' hs' s hs (fun e ↦ hys (e ▸ hys')) with h | h
      · exact Or.inr (Or.inl (h _ hys' lo hlo))
      · exact Or.inr (Or.inr (h hi hhi _ hys'))
  choose R hfit hplaces hidx using box
  let e := keys.equivFin
  let R' (i : ℕ) := if h : i < keys.card then R (e.symm ⟨i,h⟩) else ⟨0,0,0,∅,fun _ ↦ 0⟩
  have hR (q : keys) : R' (e q).val = R q := by simp [R', (e q).isLt]
  refine ⟨Finset.range keys.card, R', by simpa only [Finset.card_range] using hcard, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [R', dite_eq_left (Finset.mem_range.mp hi)] using hfit (e.symm ⟨i,Finset.mem_range.mp hi⟩)
  · intro v j hz
    let k := level v j
    have hlev : (Z v j).re = -(k:ℝ)/2 := congrArg Complex.re (he v j)
    rw [hlev] at hz
    have hk' : (k:ℝ) < 2*m+1 := by linarith
    have hk : k ≤ 2*m := by exact Nat.le_of_lt_succ (by exact_mod_cast hk')
    have hv : v ∈ active k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,rfl⟩⟩
    obtain ⟨s,hs,hys⟩ := hcov k (y v) (Finset.mem_image_of_mem y hv)
    let q : keys := ⟨(k,s),hkey hk hs⟩
    refine ⟨(e q).val, Finset.mem_range.mpr (e q).isLt, ?_⟩
    rw [hR, hplaces, hidx]
    exact ⟨Finset.mem_filter.mpr ⟨hv,hys⟩, hj rfl⟩
  · intro i hi j hj hij
    let qi := e.symm ⟨i,Finset.mem_range.mp hi⟩
    let qj := e.symm ⟨j,Finset.mem_range.mp hj⟩
    have hri : R' i = R qi := dite_eq_left (Finset.mem_range.mp hi)
    have hrj : R' j = R qj := dite_eq_left (Finset.mem_range.mp hj)
    rw [hri,hrj,hplaces,hplaces,hidx,hidx]
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨u,hu,heq⟩ := Finset.mem_image.mp h₂
    obtain ⟨hva,hvy⟩ := Finset.mem_filter.mp hv
    obtain ⟨hua,huy⟩ := Finset.mem_filter.mp hu
    have eqn : (⟨-(qj.val.1:ℝ)/2,y u⟩ : ℂ) = ⟨-(qi.val.1:ℝ)/2,y v⟩ := by
      rw [he,he,show b u+t u*idx qj.val.1 u = qj.val.1 from ha hua,
        show b v+t v*idx qi.val.1 v = qi.val.1 from ha hva] at heq
      exact heq
    have hk : qj.val.1 = qi.val.1 := by
      have h : -(qj.val.1:ℝ)/2 = -(qi.val.1:ℝ)/2 := congrArg Complex.re eqn
      exact_mod_cast (show (qj.val.1 : ℝ) = qi.val.1 by linarith)
    have hy : y u = y v := congrArg Complex.im eqn
    have hs : qi.val.2 = qj.val.2 := by
      by_contra hn
      have hqj := (Finset.mem_filter.mp qj.property).2
      rw [hk] at hqj
      rcases hgap qi.val.1 _ (Finset.mem_filter.mp qi.property).2 _ hqj hn with h | h
      · linarith [h _ hvy _ huy]
      · linarith [h _ huy _ hvy]
    have he' : qi = qj := Subtype.ext (Prod.ext hk.symm hs)
    exact hij (by simpa only [qi,qj,e.apply_symm_apply] using congrArg (fun q ↦ (e q).val) he')

end

section

/-- Ordinary Schwartz seminorm controlling every derivative and weight through order `r`. -/
private def lowCluster_schwartzSeminorm (r : ℕ) : Seminorm ℂ ArchTest :=
  open Classical in
  let e := (archimedeanSchwartzBruhat_equiv (F := F)).choose
  ((Finset.Iic (r,r)).sup (schwartzSeminormFamily ℂ (mixedEmbedding.mixedSpace F) ℂ)).comp
    e.symm.toLinearMap

end

section

/-- Pass from a continuous seminorm to its finite bound in the defining
Schwartz family before choosing a character level or a strip. -/
private theorem lowCluster_order (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ (r : ℕ) (C : ℝ≥0), ∀ g, p g ≤ C * lowCluster_schwartzSeminorm r g := by
  classical
  let e := (archimedeanSchwartzBruhat_equiv (F := F)).choose
  let s := schwartzSeminormFamily ℂ (mixedEmbedding.mixedSpace F) ℂ
  obtain ⟨u,C,_,hu⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ _ ℂ)
    (p.comp e.toLinearMap) (hp.comp e.continuous)
  let r := u.sup fun j ↦ max j.1 j.2
  have hsub : u ⊆ Finset.Iic (r,r) := by
    intro j hj
    have h := Finset.le_sup (f := fun j : ℕ × ℕ ↦ max j.1 j.2) hj
    exact Finset.mem_Iic.mpr ⟨(le_max_left ..).trans h, (le_max_right ..).trans h⟩
  refine ⟨r,C,fun g ↦ ?_⟩
  have h : p (e (e.symm g)) ≤ C * u.sup s (e.symm g) := hu (e.symm g)
  rw [e.apply_symm_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((Finset.sup_mono (f := s) hsub) (e.symm g)) C.2)

end

section

/-- A smooth mass-one bump in log norm and its entire Mellin transform. Its
upper tail is the cutoff profile, and its transform is the cleared factor. -/
private theorem lowCutoff_profile :
    ∃ (b : ℝ → ℂ) (H : SchwartzBergman univ), ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      (∫ x, b x) = 1 ∧ H.val 0 = 1 ∧
      ∀ s, H.val s = ∫ x : ℝ, Complex.exp (s * x) * b x := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let c : ℝ := ∫ x, β x
  have hpos : 0 < c := β.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    β.hasCompactSupport (fun _ ↦ β.nonneg) (x := 0)
    ((β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)).trans_ne one_ne_zero)
  let b (x : ℝ) : ℂ := (c : ℂ)⁻¹ * (β x : ℂ)
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp β.contDiff)
  have hc : HasCompactSupport b := (β.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left
  have hi : (∫ x, b x) = 1 := by
    rw [show b = _ from rfl, integral_const_mul, integral_complex_ofReal]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  let f : PositiveRealExponentialDecay univ :=
    ⟨b, mem_logExponentialDecaySubmodule_of_hasCompactSupport _ hc hb⟩
  let H := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty f
  have he (s : ℂ) : H.val s = ∫ x : ℝ, Complex.exp (s*x) * b x := by
    rw [positiveRealFourierMellin_apply _ _ _ _ _ _ (mem_univ _), mellin, ← integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Real.log_exp, Complex.real_smul, smul_eq_mul]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    simp only [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  exact ⟨b, H, hb, hc, hi, by rw [he]; simpa using hi, he⟩

end

section

/-- The selected factors are translated to their nodes. The annular factors
are translated to the centre of the box. -/
private def lowCutoff_shift {ι : Type*} (R : lowCluster_Box ι) (Z : ι → ℕ → ℂ) (v : ι) : ℂ :=
  open Classical in if v ∈ R.places then Z v (R.index v) - R.center else 0

end

section

private theorem lowCutoff_shift_bound {ι : Type*} {R : lowCluster_Box ι} {Z : ι → ℕ → ℂ}
    {m : ℕ} {radius δ : ℝ} (h : lowCluster_Fits R Z m radius δ) (v : ι) :
    (lowCutoff_shift R Z v).re = 0 ∧ ‖lowCutoff_shift R Z v‖ ≤ R.b := by
  classical
  by_cases hv : v ∈ R.places
  · rw [lowCutoff_shift, ite_eq_left hv]
    have he : (Z v (R.index v)-R.center).re = 0 := sub_eq_zero.mpr (h.same_level v hv)
    have hi := (abs_lt.mpr (h.interior v hv).2).le
    exact ⟨he, (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [he]; simpa using hi)⟩
  · simp [lowCutoff_shift, hv, h.b_pos.le]

end

section

/-- A single disk about zero works for every factor and every fitting box.
In particular no inverse node separations enter the product bound. -/
private theorem lowCutoff_product_disk {ι : Type*} [Fintype ι]
    (H : ℂ → ℂ) (hH : ContinuousAt H 0) (h₀ : H 0 = 1) :
    ∃ radius > (0 : ℝ), radius ≤ 1 ∧ ∀ {m : ℕ} {δ : ℝ} {R : lowCluster_Box ι}
      {Z : ι → ℕ → ℂ}, lowCluster_Fits R Z m radius δ →
      ∀ z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b,
        (1/2 : ℝ) ^ Fintype.card ι ≤ ‖∏ v, H (z - lowCutoff_shift R Z v)‖ ∧
        ‖∏ v, H (z - lowCutoff_shift R Z v)‖ ≤ 2 ^ Fintype.card ι := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), ‖H t‖ ∈ Ioo (1/2 : ℝ) 2 :=
    hH.norm (isOpen_Ioo.mem_nhds (by change ‖H 0‖ ∈ _; norm_num [h₀, mem_Ioo]))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min ε 1, lt_min hε zero_lt_one, min_le_right .., ?_⟩
  intro m δ R Z h z hz
  have hz' : ‖z‖ ≤ R.a + R.b := (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (abs_le.mpr hz.1) (abs_le.mpr hz.2))
  have hv (v : ι) : ‖H (z-lowCutoff_shift R Z v)‖ ∈ Ioo (1/2 : ℝ) 2 := by
    apply hb
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_sub_le ..).trans_lt (by linarith only [(lowCutoff_shift_bound h v).2, hz', h.a_le, h.b_le, min_le_left ε 1, hε])
  rw [norm_prod]
  constructor
  · simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (fun _ _ ↦ (by norm_num : 0 ≤ (1/2 : ℝ)))
        (fun v _ ↦ (hv v).1.le)
  · simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (fun _ _ ↦ norm_nonneg _)
        (fun v _ ↦ (hv v).2.le)

end

section

/-- Restricting a twist to an infinite place gives the local twist by its
normalized module, with the character obtained from the same insertion. -/
private theorem lowCutoff_localChart (v : InfinitePlace F) :
    ∃ i : v.Completionˣ →ₜ* Jₛ, ∀ (χ : PontryaginDual Jₛ) (s : ℂ),
      sLocalInfiniteRestriction v (twist(χ,s)) =
        quasiCharacterNormTwist ((Units.map nnNormHom.toMonoidHom) ^ v.mult)
          (continuous_infiniteLocalModule v)
          ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ.comp i)) s := by
  let h := sLocalInfiniteInsertion_properties (S := S) v
  let insert : v.Completionˣ → Jₛ := fun x ↦ QuotientGroup.mk
    ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((u : S) → u.val.adicCompletion F)).symm
      ((ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))).symm
        (@Pi.mulSingle _ _ _ (Classical.decEq _) v x), 1))
  let i : v.Completionˣ →ₜ* Jₛ := ⟨⟨⟨insert, h.1⟩, h.2.1⟩, h.2.2⟩
  refine ⟨i, fun χ s ↦ ?_⟩
  ext1 x
  change (χ (i x) : ℂ) * (((((sIdeleQuotientNorm F S) (i x)).val : ℝ≥0) : ℝ) : ℂ)^s = (χ (i x) : ℂ) * _^s
  have hm := sLocalInfiniteRestriction_norm (S := S) v x
  change ((1 : PontryaginDual Jₛ) (i x) : ℂ) * _ ^ (1 : ℂ) = _ at hm
  simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at hm
  congr 2

end

section

/-- At a nonzero value of the multiplier every local Tate factor is nonzero,
so its normalized meromorphic representative is continuous there. -/
private theorem lowCutoff_rho_continuous (w : Ω) (z : ℂ) (hn : ρ(w,z) ≠ 0) :
    ContinuousAt (fun s ↦ ρ(w,s)) z := by
  let P (v : InfinitePlace F) (s : ℂ) :=
    infiniteLocalTateFactor v (sLocalInfiniteRestriction v (twist(liftχ(w),s)))
  let Q (v : S) (s : ℂ) :=
    finiteLocalTateFactor v.val (sLocalFiniteRestriction v (twist(liftχ(w),s)))
  change (∏ v, P v z) * (∏ v, Q v z) ≠ 0 at hn
  have reg {f : ℂ → ℂ} (hf : MeromorphicNFAt f z) (h : f z ≠ 0) : ContinuousAt f z :=
    ((meromorphicNFAt_iff_analyticAt_or.mp hf).resolve_right (fun e ↦ h e.2.2)).continuousAt
  refine (tendsto_finsetProd Finset.univ fun v hv ↦ reg (f := P v) ?_
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hn) v hv)).mul
    (tendsto_finsetProd Finset.univ fun v hv ↦ reg (f := Q v) ?_
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) v hv))
  · obtain ⟨i, hi⟩ := lowCutoff_localChart (S := S) v
    simpa only [P, hi] using (infiniteLocalTateFactor_spec v).1 (liftχ(w).comp i) (mem_univ z)
  · obtain ⟨i, hi⟩ := exists_finiteInsertion_chart v
    simpa only [Q, hi] using (finiteLocalTateFactor_spec v.val).1 (liftχ(w).comp i) (mem_univ z)

end

section

/-- Continue the right Mellin integral as a meromorphic germ. At a regular
point the pointwise glued value has norm at most that of the continuation.
A zero of a totalized local factor is harmless for this inequality. -/
private theorem lowCutoff_continue (w : Ω) (g : ArchTest) (G : ℂ → ℂ) (hG : Meromorphic G)
    (hpos : ∀ s : ℂ, 0 < s.re → archMellinIntegral τ hτ w g s = G s) :
    (∀ z, Glued(w,Mpair(w) g) =ᶠ[𝓝[≠] z] G) ∧
    ∀ z, AnalyticAt ℂ G z → ‖Glued(w,Mpair(w) g) z‖ ≤ ‖G z‖ := by
  let a := Mpair(w) g
  let f := Glued(w,a)
  let D := finiteChartDenominator τ hτ w
  have hD := (finiteChartDenominator_entire τ hτ w).analyticAt
  have hmatch : a ∈ sLocalZetaMatching liftχ(w) :=
    (Submodule.mem_iInf _).mp (relativeZetaRange_le_matching τ hτ
      (LinearMap.mem_range_self (Trel).toLinearMap (Submodule.Quotient.mk (finiteTemplateTest τ hτ w g)))) w
  have hright (s : ℂ) (hs : 0 < s.re) : f s = G s := by
    have he := (sLocalRelativeZetaPair_mk τ hτ (finiteTemplateTest τ hτ w g) w).1 hs
    have h := finiteTemplate_mellin τ hτ w g s hs
    change (if 0 < s.re then D s * a.1.val s else _) = G s
    rw [ite_eq_left hs, show a.1.val s = archMellinIntegral τ hτ w g s / D s from he.trans h.2, ← hpos s hs]
    field_simp [D, h.1]
  have hleft {s : ℂ} (hs : s.re < 1) : f s = D s * ρ(w,s) * a.2.val s := by
    by_cases hp : 0 < s.re
    · change (if 0 < s.re then D s * a.1.val s else _) = _
      rw [ite_eq_left hp, (mem_sLocalZetaMatching liftχ(w) a).mp hmatch (show s.re ∈ I₀ from ⟨hp,hs⟩),
        mul_assoc]
    · exact ite_eq_right hp
  have hl {z : ℂ} (hz : z.re < 1) :
      f =ᶠ[𝓝 z] (fun s ↦ D s * ρ(w,s) * a.2.val s) := by
    filter_upwards [(isOpen_Iio.preimage Complex.continuous_re).mem_nhds hz] with s hs using hleft hs
  have hA {z : ℂ} (hz : z.re < 1) : AnalyticAt ℂ a.2.val z := a.2.property.2.1.analyticOnNhd
    (isOpen_Iio.preimage Complex.continuous_re) z hz
  have hr {z : ℂ} (hz : 0 < z.re) : f =ᶠ[𝓝 z] G := by
    filter_upwards [(isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hz] with s hs using hright s hs
  have hdiff : MeromorphicOn (f - G) univ := by
    intro z _
    by_cases hp : 0 < z.re
    · exact ((hG z).congr ((hr hp).filter_mono nhdsWithin_le_nhds).symm).sub (hG z)
    · have hz := (le_of_not_gt hp).trans_lt zero_lt_one
      exact ((((hD z).meromorphicAt.mul (sLocalRhoFactor_meromorphic liftχ(w) z)).mul
        (hA hz).meromorphicAt).congr ((hl hz).filter_mono nhdsWithin_le_nhds).symm).sub (hG z)
  have he (z : ℂ) : f =ᶠ[𝓝[≠] z] G := by
    have h₁ : meromorphicOrderAt (f-G) 1 = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (((hr (z := 1) (by norm_num)).filter_mono nhdsWithin_le_nhds).mono
        fun s hs ↦ sub_eq_zero.mpr hs)
    exact (meromorphicOrderAt_eq_top_iff.mp (hdiff.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ z) h₁)).mono fun s hs ↦ sub_eq_zero.mp hs
  refine ⟨he, fun z hz ↦ ?_⟩
  by_cases hp : 0 < z.re
  · exact le_of_eq (congrArg norm (hright z hp))
  have hz' := (le_of_not_gt hp).trans_lt zero_lt_one
  by_cases hρ : ρ(w,z) = 0
  · change ‖f z‖ ≤ _
    rw [hleft hz', hρ, mul_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  have hc : ContinuousAt f z := (((hD z).continuousAt.mul (lowCutoff_rho_continuous τ hτ w z hρ)).mul
    (hA hz').continuousAt).congr (hl hz').symm
  exact le_of_eq (congrArg norm (tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt
    hz.continuousAt.continuousWithinAt (he z)))

end

section

/-- Dividing the local twist at z by the local twist at a cancels its
unitary character and leaves the exponential of (z-a) times log norm. -/
private theorem lowCutoff_twist_ratio (χ : PontryaginDual Jₛ) (v : InfinitePlace F)
    (z a : ℂ) (u : v.Completionˣ) :
    sLocalInfiniteRestriction v (twist(χ,z)) u / sLocalInfiniteRestriction v (twist(χ,a)) u =
      Complex.exp ((z-a) * Real.log (‖u.val‖ ^ v.mult)) := by
  obtain ⟨i,hi⟩ := lowCutoff_localChart (S := S) v
  rw [hi,hi]
  let t : ℝ := ‖u.val‖ ^ v.mult
  have ht : 0 < t := pow_pos (norm_pos_iff.mpr u.ne_zero) _
  let aNorm : ℝ := (((‖u.val‖₊^v.mult : ℝ≥0)) : ℝ)
  have hm : aNorm = t := NNReal.coe_pow ..
  change ((χ (i u) : ℂ) * (aNorm:ℂ)^z) / ((χ (i u) : ℂ) * (aNorm:ℂ)^a) = _
  rw [hm, mul_div_mul_left _ _ (Circle.coe_ne_zero _), ← Complex.cpow_sub _ _ (by exact_mod_cast ht.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le, mul_comm]

end

section

/-- Polar form of a local restriction in the normalized chart. With the
modulus raised to the local degree, the node cancels the radial character
and leaves precisely the degree of the conjugate angular monomial. -/
private theorem lowCutoff_polar (v : InfinitePlace F) (w : Ω) :
    ∃ (e : ℂ) (k : ℤ), e.re = 0 ∧
      (∀ u : v.Completionˣ, ∀ s : ℂ,
        let z := InfinitePlace.Completion.extensionEmbedding v u.val
        sLocalInfiniteRestriction v (twist(liftχ(w),s)) u =
          Complex.exp ((s+e) * Real.log (‖z‖^v.mult)) * (z / (‖z‖ : ℂ))^k) ∧
      ∀ j, lowCluster_node τ hτ w v j = -e - ((k.natAbs + 2*j : ℕ):ℂ) / v.mult := by
  classical
  let c := sLocalInfiniteRestriction v (twist(liftχ(w),0))
  have hu (u : v.Completionˣ) : ‖c u‖ = 1 := by
    change ‖(liftχ(w) _ : ℂ) * _ ^ (0 : ℂ)‖ = 1
    simp only [Complex.cpow_zero, mul_one, Circle.norm_coe]
  let Z (u : v.Completionˣ) := InfinitePlace.Completion.extensionEmbedding v u.val
  have hn (u : v.Completionˣ) : ‖Z u‖ = ‖u.val‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _
  have hpow (u : v.Completionˣ) (e : ℂ) :
      ((‖Z u‖^v.mult:ℝ):ℂ)^e = Complex.exp (e * Real.log (‖Z u‖^v.mult)) := by
    have hpos := pow_pos (show 0 < ‖Z u‖ by rw [hn]; exact norm_pos_iff.mpr u.ne_zero) v.mult
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hpos.le, mul_comm]
  have hext {e : ℂ} {k : ℤ} (h : ∀ u, c u = ((‖Z u‖^v.mult:ℝ):ℂ)^e *
      (Z u / (‖Z u‖:ℂ))^k) (u : v.Completionˣ) (s : ℂ) :
      sLocalInfiniteRestriction v (twist(liftχ(w),s)) u =
        Complex.exp ((s+e)* Real.log (‖Z u‖^v.mult)) * (Z u / (‖Z u‖:ℂ))^k := by
    have hr := lowCutoff_twist_ratio (liftχ(w)) v s 0 u
    change _ / c u = _ at hr
    rw [sub_zero,← hn] at hr
    rw [(div_eq_iff (norm_ne_zero_iff.mp ((hu u).trans_ne one_ne_zero))).mp hr, h, hpow, add_mul, Complex.exp_add]
    ring
  by_cases hv : v.IsReal
  · let E := InfinitePlace.Completion.ringEquivRealOfIsReal hv
    let i : ℝˣ →ₜ* v.Completionˣ := ⟨Units.map E.symm.toMonoidHom,
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.units_map _⟩
    obtain ⟨p,hp,hs⟩ := (existsUnique_realUnits_character_parameters (c.comp i) (fun x ↦ hu (i x))).exists
    have he := (realLocalEulerParameters v hv c).unique (realLocalEulerParameters v hv c).exists.choose_spec hs
    refine ⟨p.1,(p.2.val:ℤ),hp,hext ?_,fun j ↦ ?_⟩
    · intro u
      let x := Units.map E.toMonoidHom u
      have hmap : i x = u := Units.ext (E.symm_apply_apply _)
      have hex : (x.val : ℂ) = Z u := InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _
      have ha : (if 0 < x.val then (1:ℂ) else -1) = Z u / (‖Z u‖ : ℂ) := by
        rw [← hex,Complex.norm_real,Real.norm_eq_abs]
        rcases lt_or_gt_of_ne x.ne_zero with h | h
        · rw [ite_eq_right h.not_gt,abs_of_neg h, Complex.ofReal_neg,div_neg,
            div_self (Complex.ofReal_ne_zero.mpr x.ne_zero)]
        · rw [ite_eq_left h,abs_of_pos h,div_self (Complex.ofReal_ne_zero.mpr x.ne_zero)]
      have h := hs x
      change c (i x) = _ at h
      simpa only [hmap,hv.mult_eq_one,pow_one,← hex,Complex.norm_real,zpow_natCast] using h.trans
        (congrArg (fun t : ℂ ↦ (‖x.val‖:ℂ)^p.1 * t^p.2.val) ha)
    · rw [lowCluster_node,dite_eq_left hv]
      change -(realLocalEulerParameters v hv c).exists.choose.1 - _ - _ = _
      rw [he,hv.mult_eq_one]
      simp only [Int.natAbs_natCast]
      push_cast
      ring
  · let hc := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let E := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let i : ℂˣ →ₜ* v.Completionˣ := ⟨Units.map E.symm.toMonoidHom,
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).symm.continuous.units_map _⟩
    obtain ⟨p,hp,hs⟩ := (existsUnique_complexUnits_character_parameters (c.comp i) (fun x ↦ hu (i x))).exists
    have he := (complexLocalEulerParameters v hc c).unique (complexLocalEulerParameters v hc c).exists.choose_spec hs
    refine ⟨p.1,p.2,hp,hext ?_, fun j ↦ ?_⟩
    · intro u
      let x := Units.map E.toMonoidHom u
      have hmap : i x = u := Units.ext (E.symm_apply_apply _)
      have h := hs x
      change c (i x) = ((‖Z u‖^2:ℝ):ℂ)^p.1 * (Z u / (‖Z u‖:ℂ))^p.2 at h
      simpa only [hmap,hc.mult_eq_two] using h
    · rw [lowCluster_node,dite_eq_right hv]
      change -(complexLocalEulerParameters v hc c).exists.choose.1 - _ - _ = _
      rw [he,hc.mult_eq_two]
      push_cast
      ring

end

section

/-- At a selected node the inverse twist is an ordinary polynomial monomial
in the complex coordinate and its conjugate. Its total degree is minus the
local degree times the real part of the node. -/
private theorem lowCutoff_monomial (v : InfinitePlace F) (w : Ω) (j : ℕ) :
    let z := lowCluster_node τ hτ w v j
    ∃ a b : ℕ, ((a+b:ℕ):ℝ) = -(v.mult:ℝ)*z.re ∧ ∀ u : v.Completionˣ,
      let x := InfinitePlace.Completion.extensionEmbedding v u.val
      (sLocalInfiniteRestriction v (twist(liftχ(w),z)) u)⁻¹ = x^a * (starRingEnd ℂ x)^b := by
  intro z
  obtain ⟨e,k,he,hχ,hn⟩ := lowCutoff_polar τ hτ v w
  let d := v.mult
  let n := k.natAbs + 2*j
  have hdeg : (n:ℝ) = -(d:ℝ)*z.re := by
    change _ = -(d:ℝ)*(lowCluster_node τ hτ w v j).re
    rw [hn]
    change (n:ℝ) = -(d:ℝ)*(-e-(n:ℂ)/(d:ℂ)).re
    simp only [Complex.sub_re,Complex.neg_re,he,neg_zero,← Complex.ofReal_natCast n,
      ← Complex.ofReal_natCast d, ← Complex.ofReal_div, Complex.ofReal_re,zero_sub]
    dsimp only [d]
    field_simp [v.mult_coe_ne_zero]
  have hloc (u : v.Completionˣ) :
      let x := InfinitePlace.Completion.extensionEmbedding v u.val
      (sLocalInfiniteRestriction v (twist(liftχ(w),z)) u)⁻¹ =
        (‖x‖:ℂ)^n * ((x/(‖x‖:ℂ))^k)⁻¹ := by
    intro x
    have hx : x ≠ 0 := (map_ne_zero _).mpr u.ne_zero
    have hs : z+e = -(n:ℂ)/(d:ℂ) := by change lowCluster_node τ hτ w v j + _ = _; rw [hn]; dsimp [n,d]; ring
    have heq : (z+e) * (Real.log (‖x‖ ^ d) : ℝ) = -((n:ℂ)*(Real.log ‖x‖:ℝ)) := by
      rw [Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,hs]
      field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast v.mult_ne_zero]
    rw [hχ]
    change (Complex.exp ((z+e)*(Real.log (‖x‖^d):ℝ)) * _)⁻¹ = _
    rw [heq,Complex.exp_neg,Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr hx),
      mul_inv,inv_inv]
  have hp (u : v.Completionˣ) :
      let x := InfinitePlace.Completion.extensionEmbedding v u.val
      (‖x‖:ℂ)^2 = x*(starRingEnd ℂ x) := (Complex.mul_conj' _).symm
  rcases k with k | k
  · refine ⟨j,j+k,by simp [n,d] at hdeg ⊢; linarith,fun u ↦ ?_⟩
    let x := InfinitePlace.Completion.extensionEmbedding v u.val
    let t : ℂ := ‖x‖
    have hx : x ≠ 0 := (map_ne_zero _).mpr u.ne_zero
    have ht : t≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have ha : t * (x/t)⁻¹ = starRingEnd ℂ x := by
      rw [inv_div,← mul_div_assoc,← pow_two,show t^2 = _ from hp u, mul_div_cancel_left₀ _ hx]
    rw [hloc]
    change t^(k+2*j) * ((x/t)^(k:ℤ))⁻¹ = _
    rw [zpow_natCast,← inv_pow,pow_add,pow_mul,show t^2 = _ from hp u,mul_pow,pow_add]
    linear_combination x^j * (starRingEnd ℂ x)^j * (congrArg (·^k) ha)
  · refine ⟨j+(k+1),j,by simp [n,d] at hdeg ⊢; linarith,fun u ↦ ?_⟩
    let x := InfinitePlace.Completion.extensionEmbedding v u.val
    let t : ℂ := ‖x‖
    have hx : x ≠ 0 := (map_ne_zero _).mpr u.ne_zero
    have ht : t≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have ha : t * (x/t) = x := mul_div_cancel₀ _ ht
    rw [hloc]
    change t^((k+1)+2*j) * ((x/t)^Int.negSucc k)⁻¹ = _
    rw [zpow_negSucc, inv_inv, pow_add,pow_mul,show t^2 = _ from hp u,mul_pow,pow_add]
    linear_combination x^j * (starRingEnd ℂ x)^j * (congrArg (·^(k+1)) ha)

end

section

/-- A positive real section of the normalized local module. -/
private theorem lowCutoff_ray (v : InfinitePlace F) :
    ∃ σ : ℝ≥0ˣ →ₜ* v.Completionˣ, ∀ t : ℝ≥0ˣ,
      InfinitePlace.Completion.extensionEmbedding v (σ t).val =
        (((t.val : ℝ) ^ (v.mult : ℝ)⁻¹ : ℝ) : ℂ) ∧ ‖(σ t).val‖^v.mult = (t.val : ℝ) := by
  let γ := infinitePlaceRealPower F v (v.mult : ℝ)⁻¹
  have hc : Continuous γ := by
    apply Continuous.of_coeHom_comp
    apply (InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.continuous_iff.mpr
    change Continuous (fun t : ℝ≥0ˣ ↦ InfinitePlace.Completion.extensionEmbedding v (γ t).val)
    simp only [γ, infinitePlaceRealPower_apply]
    exact Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity : 0 ≤ (v.mult : ℝ)⁻¹)).comp
      (NNReal.continuous_coe.comp Units.continuous_val))
  refine ⟨⟨γ,hc⟩, fun t ↦ ⟨infinitePlaceRealPower_apply .., ?_⟩⟩
  have he := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) (γ t).val
  change ‖(γ t).val‖ ^ v.mult = _
  rw [← he, infinitePlaceRealPower_apply, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ (t.val : ℝ) from t.val.2) ((v.mult : ℝ)⁻¹)),
    ← Real.rpow_mul_natCast (show 0 ≤ (t.val : ℝ) from t.val.2), inv_mul_cancel₀ v.mult_coe_ne_zero, Real.rpow_one]

end

section

/-- Restriction of a character to the positive ray reads precisely the radial
Euler parameter. Thus every height in the local progression is its negative
imaginary part. -/
private theorem lowCutoff_ray_parameter (v : InfinitePlace F) (w : Ω) (σ : ℝ≥0ˣ →ₜ* v.Completionˣ)
    (hσ : ∀ t : ℝ≥0ˣ, InfinitePlace.Completion.extensionEmbedding v (σ t).val =
      (((t.val : ℝ)^(v.mult:ℝ)⁻¹ : ℝ) : ℂ) ∧ ‖(σ t).val‖^v.mult = (t.val:ℝ)) :
    ∃ e : ℂ, (∀ t : ℝ≥0ˣ, sLocalInfiniteRestriction v (twist(liftχ(w),0)) (σ t) =
      ((t.val : ℝ) : ℂ)^e) ∧ ∀ j, (lowCluster_node τ hτ w v j).im = -e.im := by
  obtain ⟨e,k,_,hχ,hn⟩ := lowCutoff_polar τ hτ v w
  refine ⟨e,fun t ↦ ?_,fun j ↦ ?_⟩
  · let x := InfinitePlace.Completion.extensionEmbedding v (σ t).val
    let a := (t.val:ℝ)^(v.mult:ℝ)⁻¹
    have ha : 0 < a := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (Units.zero_lt t)) _
    have hx : x = (a:ℂ) := (hσ t).1
    have hnorm : ‖x‖^v.mult = (t.val:ℝ) := by
      rw [(InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]
      exact (hσ t).2
    have hθ : x / (‖x‖:ℂ) = 1 := by rw [hx,Complex.norm_real,Real.norm_of_nonneg ha.le,div_self (Complex.ofReal_ne_zero.mpr ha.ne')]
    rw [hχ]
    change Complex.exp (((0:ℂ)+e)*Real.log (‖x‖^v.mult)) * (x/(‖x‖:ℂ))^k = _
    rw [hθ,one_zpow,mul_one,zero_add,hnorm,Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt t)).ne'),← Complex.ofReal_log (show 0 ≤ (t.val:ℝ) from t.val.2), mul_comm]
  · rw [hn]
    simp [Complex.div_im]

end

section

/-- Complex powers on a fixed positive ray add under multiplication of
characters. A shortest word therefore bounds the exponent by its length
times the largest generator exponent. -/
private theorem lowCutoff_ray_word {A ι : Type*} [CommGroup A] [Finite ι] (gen : Group.Generators A ι)
    (χ : A →* PontryaginDual ℝ≥0ˣ) (e : A → ℂ)
    (he : ∀ a (t : ℝ≥0ˣ), (χ a t : ℂ) = ((t.val : ℝ) : ℂ)^(e a)) :
    ∃ B : ℝ≥0, ∀ a, ‖e a‖ ≤ B * (gen.wordLength a : ℝ) := by
  classical
  let p : A →* Multiplicative ℂ := MonoidHom.mk' (fun a ↦ Multiplicative.ofAdd (e a)) fun a b ↦ by
    apply Multiplicative.toAdd.injective
    change e (a*b) = e a + e b
    apply (existsUnique_complexPower ((⟨Circle.coeHom,continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ (a*b)))).unique
      (he _)
    intro t
    change (χ (a*b) t : ℂ) = _
    rw [map_mul]
    change (χ a t : ℂ) * (χ b t : ℂ) = _
    rw [he, he, Complex.cpow_add]
    exact Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt t)).ne'
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i ↦ ‖e (gen.val i)‖)).bddAbove
  let B := Real.toNNReal C
  have hletter (i : ι) : ‖e (gen.val i)‖ ≤ B :=
    (hC (mem_range_self i)).trans (Real.le_coe_toNNReal _)
  have hw (l : List (ι × Bool)) : ‖(p (gen.wordProd l)).toAdd‖ ≤ B * (l.length : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      rw [gen.wordProd_cons, map_mul]
      change ‖(p (cond b (gen.val i) (gen.val i)⁻¹)).toAdd + _‖ ≤ _
      have hl : ‖(p (cond b (gen.val i) (gen.val i)⁻¹)).toAdd‖ ≤ B := by
        have h : ‖(p (gen.val i)).toAdd‖ ≤ B := hletter i
        cases b <;> simpa using h
      refine (norm_add_le _ _).trans ((add_le_add hl ih).trans_eq ?_)
      simp [mul_add, add_comm]
  refine ⟨B, fun a ↦ ?_⟩
  obtain ⟨l,hl,h⟩ := gen.exists_isGeodesic a
  exact h ▸ hl.eq.symm ▸ hw l

end

section

/-- The imaginary part of every local numerator candidate is a radial
character frequency. On a finite level it grows at most linearly with the
word length, uniformly over the finitely many infinite places. -/
private theorem lowCutoff_node_height (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) :
    ∃ B : ℝ≥0, ∀ (w : Λ(V)) (v : InfinitePlace F) (j : ℕ),
      |(lowCluster_node τ hτ w.val v j).im| ≤ B * (gen.wordLength w : ℝ) := by
  classical
  obtain ⟨χ,hχ⟩ := normalized_character_hom τ hτ
  have hb (v : InfinitePlace F) : ∃ B : ℝ≥0, ∀ w : Λ(V), ∀ j,
      |(lowCluster_node τ hτ w.val v j).im| ≤ B * (gen.wordLength w : ℝ) := by
    obtain ⟨σ,hσ⟩ := lowCutoff_ray v
    obtain ⟨i,hi⟩ := lowCutoff_localChart (S := S) v
    let ψ := (PontryaginDual.map (i.comp σ)).toMonoidHom.comp (χ.comp (Λ(V)).subtype)
    choose e he hj using fun w : Λ(V) ↦ lowCutoff_ray_parameter τ hτ v w.val σ hσ
    obtain ⟨B,hB⟩ := lowCutoff_ray_word gen ψ e (fun a t ↦ by
      have h := he a t
      rw [hi] at h
      change (liftχ(a.val) (i (σ t)) : ℂ) * _ ^ (0 : ℂ) = _ at h
      change (χ a.val (i (σ t)) : ℂ) = _
      rw [hχ]
      simpa only [Complex.cpow_zero, mul_one] using h)
    refine ⟨B, fun w j ↦ ?_⟩
    rw [hj, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (hB w)
  choose B hB using hb
  refine ⟨∑ v, B v, fun w v j ↦ (hB v w j).trans ?_⟩
  have h : B v ≤ ∑ i, B i := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ v)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

end

section

/-- A fitting centre lies within one unit of the height of a selected node.
Thus a single linear word weight bounds every centre on the level. -/
private theorem lowCutoff_center_bound (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) :
    ∃ B : ℝ≥0, ∀ (w : Λ(V)) {m : ℕ} {radius δ : ℝ} {R : lowCluster_Box (InfinitePlace F)},
      radius ≤ 1 → lowCluster_Fits R (lowCluster_node τ hτ w.val) m radius δ →
      1+|R.center.im| ≤ B*(1+(gen.wordLength w:ℝ)) := by
  obtain ⟨B,hB⟩ := lowCutoff_node_height τ hτ V gen
  refine ⟨2+B,?_⟩
  intro w m radius δ R hr hfit
  obtain ⟨v,hv⟩ := hfit.nonempty
  let z := lowCluster_node τ hτ w.val v (R.index v)
  have hi : |z.im-R.center.im| ≤ R.b := (abs_lt.mpr (hfit.interior v hv).2).le
  have ht := abs_sub z.im (z.im-R.center.im)
  rw [sub_sub_cancel] at ht
  have hw : |z.im| ≤ B*(gen.wordLength w:ℝ) := hB w v _
  push_cast
  nlinarith only [ht,hi,hw,hr,hfit.b_le,Nat.cast_nonneg (α := ℝ) (gen.wordLength w),
    (show 0 ≤ (B:ℝ) from B.2)]

end

section

/-- In the logarithm of the normalized local norm, the upper tail of the
bump is the selected cutoff. Differentiation after extracting the character
and the node weight acts on this profile by shift minus ordinary derivative. -/
private def lowCutoff_jet (b : ℝ → ℂ) (selected : Prop) (q : ℂ) (l : ℕ) : ℝ → ℂ :=
  open Classical in
  let f := (fun h : ℝ → ℂ ↦ fun x ↦ q * h x - deriv h x)^[l] b
  if selected then fun x ↦ ∫ y in Ioi x, f y else f

end

section

/-- The physical cutoff product on the units, normalized by the local annular
masses. The centred operator acts at the distinguished selected place. -/
private def lowCutoff_testValue (b : ℝ → ℂ) (w : Ω) (R : lowCluster_Box (InfinitePlace F))
    (v₀ : InfinitePlace F) (l : ℕ) (u : (v : InfinitePlace F) → v.Completionˣ) : ℂ :=
  open Classical in
  let Z := lowCluster_node τ hτ w
  let logNorm (v : InfinitePlace F) (x : v.Completionˣ) := Real.log (‖x.val‖^v.mult)
  ∏ v, let q := lowCutoff_shift R Z v
       let χ := sLocalInfiniteRestriction v (twist(liftχ(w),R.center+q))
       let K := lowCutoff_jet b (v ∈ R.places) q (if v = v₀ then l else 0)
       K (logNorm v (u v)) / (χ (u v) *
         ∫ x : v.Completionˣ, b (logNorm v x) ∂infiniteLocalMultiplicativeTamagawaMeasure F v)

end

section

/-- A product of unit-bounded letters has a derivative bound polynomial in
the number of letters. The binomial theorem counts the derivatives that
land on each side of the product. -/
private theorem lowCutoff_word_derivatives {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℂ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (r : ℕ) (M : ℝ) (hM : 0 ≤ M) (word : List ι) (x : E)
    (h : ∀ i j, j ≤ r → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ M^j) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun y ↦ (word.map (fun i ↦ f i y)).prod) x‖ ≤
      ((word.length : ℝ)*M)^j := by
  have hs (w : List ι) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (w.map (fun i ↦ f i y)).prod) := by
    induction w with
    | nil => exact contDiff_const
    | cons i w ih => exact (hf i).mul ih
  induction word with
  | nil =>
    intro j _
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_succ_const]
  | cons i w ih =>
    intro j hj
    let W := (w.length : ℝ)*M
    have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) hM
    have hx := norm_iteratedFDeriv_mul_le (hf i) (hs w) x (n := j) (by exact_mod_cast le_top)
    refine hx.trans ?_
    change _ ≤ (((w.length+1 : ℕ) : ℝ)*M)^j
    rw [Nat.cast_add_one, add_mul, one_mul, add_comm W, add_pow]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc
      _ ≤ (j.choose k : ℝ)*M^k * W^(j-k) := by
        gcongr
        · exact h i k (hkj.trans hj)
        · exact ih _ ((Nat.sub_le ..).trans hj)
      _ = _ := by ring

end

section

/-- The complex coordinate of an archimedean point in mixed space. Its norm
is exactly the norm at that place, including real places. -/
private theorem lowCutoff_coordinates :
    ∃ π : InfinitePlace F → mixedEmbedding.mixedSpace F →L[ℝ] ℂ,
      (∀ v x, ‖π v x‖ = mixedEmbedding.normAtPlace v x) ∧
      ∀ v (x : InfiniteAdeleRing F), π v (InfiniteAdeleRing.ringEquiv_mixedSpace F x) =
        InfinitePlace.Completion.extensionEmbedding v (x v) := by
  classical
  let E := mixedEmbedding.mixedSpace F
  let π (v : InfinitePlace F) : E →L[ℝ] ℂ := if hv : v.IsReal then
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) ⟨v,hv⟩).comp (ContinuousLinearMap.fst ℝ _ _))
    else (ContinuousLinearMap.proj (R := ℝ) ⟨v,InfinitePlace.not_isReal_iff_isComplex.mp hv⟩).comp
      (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨π, fun v x ↦ ?_, fun v x ↦ ?_⟩
  · by_cases h : v.IsReal
    · simp [π,h,mixedEmbedding.normAtPlace_apply_of_isReal h]
    · simp [π,h,mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)]
  · by_cases h : v.IsReal
    · simp [π,h,InfiniteAdeleRing.ringEquiv_mixedSpace_apply,InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
    · simp [π,h,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]

end

section

/-- Finite products of uniformly controlled local profiles give a classical
Schwartz function on the mixed space. The compact support controls the
weight and the product rule controls the Cartesian derivatives. -/
private theorem lowCutoff_cartesian {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (π : ι → E →L[ℝ] ℂ) (hπ : ∀ v, ‖π v‖ ≤ 1)
    (hn : ∀ {x : E} {T : ℝ}, (∀ v, ‖π v x‖ ≤ T) → ‖x‖ ≤ T)
    (r : ℕ) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (f : ι → ℂ → ℂ) (M : ℝ) (_hM : 0 ≤ M)
      (_hf : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (f v)) (_hs : ∀ v z, f v z ≠ 0 → ‖z‖ ≤ T)
      (_h : ∀ v j, j ≤ r → ∀ z, ‖iteratedFDeriv ℝ j (f v) z‖ ≤ M),
      ∃ g : SchwartzMap E ℂ, (∀ x, g x = ∏ v, f v (π v x)) ∧
        ((Finset.Iic (r,r)).sup (schwartzSeminormFamily ℂ E ℂ)) g ≤ C * M^(Fintype.card ι) := by
  classical
  let c (n : ℕ) : ℕ := ∑ p ∈ (Finset.univ : Finset ι).sym n, (p : Multiset ι).countPerms
  let C := (max T 1)^r * ∑ n ∈ Finset.range (r+1), (c n : ℝ≥0)
  refine ⟨C, fun f M hM hf hs h ↦ ?_⟩
  let a (v : ι) := f v ∘ π v
  let G (x : E) := ∏ v, a v x
  have ha (v : ι) := (hf v).comp (π v).contDiff
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_prod fun v _ ↦ ha v
  have hball : tsupport G ⊆ Metric.closedBall 0 (T:ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hn fun v ↦ hs v _ (Finset.prod_ne_zero_iff.mp hx v (Finset.mem_univ v))
  have hGc : HasCompactSupport G := (isCompact_closedBall (0:E) (T:ℝ)).of_isClosed_subset isClosed_closure hball
  let g := hGc.toSchwartzMap hG
  refine ⟨g,fun _ ↦ rfl,Seminorm.finset_sup_apply_le (mul_nonneg C.2 (pow_nonneg hM _)) ?_⟩
  intro j hj
  have hj' := Finset.mem_Iic.mp hj
  refine SchwartzMap.seminorm_le_bound ℂ j.1 j.2 g (mul_nonneg C.2 (pow_nonneg hM _)) fun x ↦ ?_
  change ‖x‖^j.1 * ‖iteratedFDeriv ℝ j.2 G x‖ ≤ _
  by_cases hx : x ∈ tsupport G
  · have hT : ‖x‖ ≤ T := by simpa only [Metric.mem_closedBall,dist_zero_right] using hball hx
    have ha' (v : ι) {i : ℕ} (hi : i ≤ r) : ‖iteratedFDeriv ℝ i (a v) x‖ ≤ M := by
      rw [show a v = _ from rfl,(π v).iteratedFDeriv_comp_right (hf v) x (by exact_mod_cast le_top)]
      have hd := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ i (f v) (π v x)) (fun _ ↦ π v)
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
      exact hd.trans ((mul_le_mul (h _ _ hi _) (pow_le_one₀ (norm_nonneg _) (hπ _))
        (pow_nonneg (norm_nonneg _) _) hM).trans_eq (mul_one _))
    have hder : ‖iteratedFDeriv ℝ j.2 G x‖ ≤ (c j.2:ℝ)*M^(Fintype.card ι) := by
      refine (norm_iteratedFDeriv_prod_le (fun v _ ↦ ha v) (by exact_mod_cast le_top)).trans ?_
      dsimp only [c]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [Finset.prod_const,Finset.card_univ] using Finset.prod_le_prod₀
        (s := Finset.univ) (fun v _ ↦ norm_nonneg _) (fun v _ ↦
          ha' v (((Multiset.count_le_card v p).trans_eq p.property).trans hj'.2))
    have hweight : ‖x‖^j.1 ≤ ((max T 1 : ℝ≥0):ℝ)^r :=
      (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (by exact_mod_cast le_max_left T 1)) _).trans
        (pow_le_pow_right₀ (by exact_mod_cast le_max_right T 1) hj'.1)
    have hsum : (c j.2 : ℝ≥0) ≤ ∑ n ∈ Finset.range (r+1), (c n : ℝ≥0) :=
      Finset.single_le_sum (f := fun i ↦ (c i : ℝ≥0)) (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'.2))
    dsimp only [C]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul hweight (hder.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (pow_nonneg hM _)))
      (norm_nonneg _) (by positivity)
  · have hd : iteratedFDeriv ℝ j.2 G x = 0 := notMem_support.mp fun h ↦ hx (support_iteratedFDeriv_subset _ h)
    rw [hd,norm_zero,mul_zero]
    positivity

end

section

/-- Differentiating the upper tail in log norm gives minus the annular density. -/
private theorem lowCutoff_tail_deriv {b : ℝ → ℂ} (hb : Continuous b) (hi : Integrable b) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in Ioi t, b y) (-b x) x := by
  have he : (fun x ↦ ∫ y in Ioi x, b y) = fun t ↦ (∫ y in Ioi 0, b y) - ∫ y in (0 : ℝ)..t, b y := by
    ext t
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable ..)
    hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).const_sub _

end

section

/-- A profile constant at the negative end and zero at the positive end
extends smoothly at zero after composition with log norm. -/
private theorem lowCutoff_radial (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (c : ℂ)
    (hl : ∀ᶠ x in atBot, b x = c) (hr : ∀ᶠ x in atTop, b x = 0)
    (d : ℕ) (hd : 0 < d) :
    ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ (f =ᶠ[𝓝 0] fun _ ↦ c) ∧
      ∀ z ≠ 0, f z = b (Real.log (‖z‖^d)) := by
  classical
  let L (z : ℂ) := (d:ℝ) * Real.log ‖z‖
  let f (z : ℂ) := if z = 0 then c else b (L z)
  have h₀ : Tendsto L (𝓝[≠] 0) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by exact_mod_cast hd)
  have hlarge : Tendsto L (cocompact ℂ) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop).const_mul_atTop (by exact_mod_cast hd)
  have hnear : f =ᶠ[𝓝 0] fun _ ↦ c := by
    apply (eventually_nhdsWithin_iff.mp (h₀.eventually hl)).mono
    intro z hz
    by_cases h : z = 0
    · simp [f,h]
    · simpa [f,h] using hz h
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun z ↦ ?_), ?_, hnear, fun z hz ↦ ?_⟩
  · by_cases hz : z = 0
    · subst z
      exact contDiffAt_const.congr_of_eventuallyEq hnear
    · have hL : ContDiffAt ℝ (⊤ : ℕ∞) L z :=
        contDiffAt_const.mul ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz))
      exact (hb.contDiffAt.comp z hL).congr_of_eventuallyEq
        (by filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy using ite_eq_right hy)
  · rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    filter_upwards [hlarge.eventually hr, (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with y hy hne
    simpa [f,show y ≠ 0 from hne] using hy
  · simp [f,hz,L,Real.log_pow]

end

section

/-- The upper tail of a smooth compact density is smooth, equals its mass
for small log radii, and vanishes for large log radii. -/
private theorem lowCutoff_tail_radial (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (d : ℕ) (hd : 0 < d) :
    ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      ∀ z ≠ 0, f z = ∫ y in Ioi (Real.log (‖z‖^d)), b y := by
  let K (x : ℝ) := ∫ y in Ioi x, b y
  have hi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hk
  have hK (x : ℝ) : HasDerivAt K (-b x) x := lowCutoff_tail_deriv hb.continuous hi x
  have hc : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hK x).differentiableAt, (show deriv K = -b from funext fun x ↦ (hK x).deriv) ▸ hb.neg⟩
  apply Exists.imp (p := fun f ↦ _ ∧ _ ∧ _ ∧ _) (fun f h ↦ ⟨h.1,h.2.1,h.2.2.2⟩)
  apply lowCutoff_radial K hc (∫ x, b x) _ _ d hd
  · obtain ⟨a,ha⟩ := hk.bddBelow
    filter_upwards [eventually_lt_atBot a] with x hx
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact notMem_support.mp fun h ↦ hx.not_ge ((ha (subset_tsupport _ h)).trans (le_of_not_gt hy))
  · obtain ⟨a,ha⟩ := hk.bddAbove
    filter_upwards [eventually_ge_atTop a] with x hx
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      notMem_support.mp fun h ↦ (hx.trans_lt hy).not_ge (ha (subset_tsupport _ h))

end

section

/-- All densities of a fixed order are linear combinations of finitely many
compact smooth densities with polynomial (in particular continuous)
coefficients in the shift. -/
private theorem lowCutoff_density_span (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (l : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → ℝ → ℂ) (c : ι → ℂ → ℂ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i) ∧ HasCompactSupport (f i) ∧ Continuous (c i)) ∧
        ∀ q, (fun h : ℝ → ℂ ↦ fun x ↦ q*h x - deriv h x)^[l] b =
          fun x ↦ ∑ i, c i q * f i x := by
  classical
  induction l with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ ↦ b,fun _ _ ↦ 1,fun _ ↦ ⟨hb,hk,continuous_const⟩,fun q ↦ ?_⟩
    funext x
    simp
  | succ l ih =>
    obtain ⟨ι,hι,f,c,hf,hc⟩ := ih
    let _ := hι
    let g : ι ⊕ ι → ℝ → ℂ := Sum.elim f (fun i ↦ deriv (f i))
    let a : ι ⊕ ι → ℂ → ℂ := Sum.elim (fun i q ↦ q * c i q) (fun i q ↦ -c i q)
    refine ⟨ι ⊕ ι,inferInstance,g,a,?_,fun q ↦ ?_⟩
    · intro i
      rcases i with i|i
      · exact ⟨(hf i).1,(hf i).2.1,continuous_id.mul (hf i).2.2⟩
      · exact ⟨(hf i).1.deriv',(hf i).2.1.deriv,(hf i).2.2.neg⟩
    · rw [Function.iterate_succ_apply',hc]
      funext x
      change q*(∑ i, c i q * f i x) - deriv (fun y ↦ ∑ i, c i q * f i y) x = _
      have hd (i : ι) := (((hf i).1.differentiable (by simp) x).hasDerivAt).const_mul (c i q)
      rw [(HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)).deriv, Fintype.sum_sum_type, Finset.mul_sum]
      simp only [a,g,Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib,mul_assoc,sub_eq_add_neg]

end

section

/-- For fixed degrees and local module, the selected Cartesian profiles form
a bounded family of smooth compact functions as the centred shift ranges
over the unit disk. -/
private theorem lowCutoff_selected_profiles (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (d l a a' r : ℕ) (hd : 0 < d) (mass : ℂ) :
    ∃ T A : ℝ≥0, ∀ q : ℂ, ‖q‖ ≤ 1 → ∃ f : ℂ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, f z ≠ 0 → ‖z‖ ≤ T) ∧
      (∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) ∧
      ∀ z ≠ 0, f z = lowCutoff_jet b True q l (Real.log (‖z‖^d)) *
        (z^a * (starRingEnd ℂ z)^a') / mass := by
  classical
  obtain ⟨ι,hι,b',c,hb',hspan⟩ := lowCutoff_density_span b hb hk l
  let _ := hι
  choose f hf hfc hval using fun i ↦ lowCutoff_tail_radial (b' i) (hb' i).1 (hb' i).2.1 d hd
  let P (z : ℂ) := z^a * (starRingEnd ℂ z)^a' / mass
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := ((contDiff_id.pow a).mul (Complex.conjCLE.contDiff.pow a')).div_const _
  let g (i : ι) : SchwartzMap ℂ ℂ := ((hfc i).mul_right (f' := P)).toSchwartzMap ((hf i).mul hP)
  let G (q : ℂ) := ∑ i, c i q • g i
  have hG : Continuous G := continuous_finsetSum _ fun i _ ↦ (hb' i).2.2.smul continuous_const
  let p := (Finset.Iic (r,r)).sup (schwartzSeminormFamily ℂ ℂ ℂ)
  have hp : Continuous p := (schwartz_withSeminorms ℂ ℂ ℂ).continuous_finsetSup_seminorm _
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image (hp.comp hG).continuousOn
  choose t ht using fun i ↦ (isBounded_iff_forall_norm_le.mp (hfc i).isBounded)
  let T := ∑ i, (t i).toNNReal
  refine ⟨T,B.toNNReal,fun q hq ↦ ⟨G q,(G q).smooth',?_,?_,?_⟩⟩
  · intro z hz
    by_contra! hn
    apply hz
    have he (i : ι) : f i z = 0 := by
      apply notMem_support.mp
      intro h
      have := (ht i z (subset_tsupport _ h)).trans (Real.le_coe_toNNReal _)
      exact hn.not_ge (this.trans (by exact_mod_cast (show (t i).toNNReal ≤ T from
        Finset.single_le_sum (f := fun i ↦ (t i).toNNReal) (fun _ _ ↦ zero_le) (Finset.mem_univ i))))
    simp only [G,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by change c i q * (f i z * P z) = 0; rw [he,zero_mul,mul_zero]
  · intro j hj z
    refine ((SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (G q) j z).trans
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ ℂ ℂ)
        (x := G q) (Finset.mem_Iic.mpr (show (0,j) ≤ (r,r) from ⟨Nat.zero_le _,hj⟩)))).trans ?_
    exact (hB (mem_image_of_mem _ (Metric.mem_closedBall.mpr (by simpa using hq)))).trans (Real.le_coe_toNNReal _)
  · intro z hz
    have hi (i : ι) : Integrable (b' i) := (hb' i).1.continuous.integrable_of_hasCompactSupport (hb' i).2.1
    rw [lowCutoff_jet,ite_eq_left trivial,hspan,integral_finsetSum _ (fun i _ ↦ (hi i).integrableOn.const_mul _)]
    simp only [G,sum_apply,smul_apply,smul_eq_mul,integral_const_mul,Finset.sum_mul,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i q * (f i z * P z) = _
    rw [hval i z hz]
    dsimp only [P]
    ring

end

section

/-- A smooth annulus and a real-valued annular cutoff equal to one on it.
Both vanish on a neighbourhood of the origin. -/
private theorem lowCutoff_annulus_data (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (d : ℕ) (hd : 0 < d) :
    ∃ B η : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧ (B =ᶠ[𝓝 0] 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ (η =ᶠ[𝓝 0] 0) ∧
      (∀ z, ‖η z‖ ≤ 1) ∧ (∀ z, B z ≠ 0 → η z = 1) ∧
      ∀ z ≠ 0, B z = b (Real.log (‖z‖^d)) := by
  have hends {f : ℝ → ℂ} (hf : HasCompactSupport f) :
      (∀ᶠ x in atBot, f x = 0) ∧ ∀ᶠ x in atTop, f x = 0 := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hf
    exact ⟨hf.filter_mono atBot_le_cocompact,hf.filter_mono atTop_le_cocompact⟩
  obtain ⟨B,hB,hBs,hB0,hBx⟩ := lowCutoff_radial b hb 0 (hends hk).1 (hends hk).2 d hd
  obtain ⟨T,hT⟩ := isBounded_iff_forall_norm_le.mp hk.isBounded
  let β : ContDiffBump (0:ℝ) := ⟨|T|+1, |T|+2, by positivity, by linarith⟩
  let a (t : ℝ) := (β t : ℂ)
  have hc : ContDiff ℝ (⊤ : ℕ∞) a := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hs : HasCompactSupport a := β.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨η,hη,hηs,hη0,hηx⟩ := lowCutoff_radial a hc 0 (hends hs).1 (hends hs).2 d hd
  refine ⟨B,η,hB,hBs,hB0,hη,hηs,hη0,fun z ↦ ?_,fun z h ↦ ?_, hBx⟩
  · by_cases hz : z = 0
    · subst z
      rw [hη0.eq_of_nhds]
      norm_num
    · rw [hηx z hz]
      simpa only [a,Complex.norm_real,Real.norm_of_nonneg β.nonneg] using β.le_one (x := Real.log (‖z‖^d))
  · have hz : z ≠ 0 := fun h' ↦ h (h' ▸ hB0.eq_of_nhds)
    rw [hηx z hz]
    apply Complex.ofReal_one ▸ congrArg Complex.ofReal (β.one_of_mem_closedBall ?_)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hT _ (subset_tsupport _ (show b (Real.log (‖z‖^d)) ≠ 0 from (hBx z hz) ▸ h))).trans
      ((le_abs_self T).trans (le_add_of_nonneg_right zero_le_one))

end

section

/-- Multiplying by an annular cutoff extends a smooth punctured family
through the origin, simultaneously for every value of the parameter. -/
private theorem lowCutoff_annulus_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : ℂ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (h0 : a =ᶠ[𝓝 0] 0)
    (f : P × ℂ → ℂ) (hf : ∀ x, x.2 ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : P × ℂ ↦ a x.2 * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x.2 = 0
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0:ℂ))
    have h := (continuous_snd.tendsto x).eventually (hx ▸ h0)
    filter_upwards [h] with y hy
    change a y.2 = 0 at hy
    rw [hy,zero_mul]
  · exact (ha.comp contDiff_snd).contDiffAt.mul (hf x hx)

end

section

/-- On a compact parameter set, a jointly smooth family with common
bounded support has uniformly bounded Cartesian derivatives in the fibres. -/
private theorem lowCutoff_fiber_bounds {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P × ℂ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : Set P} (hK : IsCompact K)
    {T : ℝ} (hs : ∀ p z, f (p,z) ≠ 0 → ‖z‖ ≤ T) (r : ℕ) :
    ∃ A : ℝ≥0, ∀ p ∈ K, ∀ i ≤ r, ∀ z, ‖iteratedFDeriv ℝ i (fun y ↦ f (p,y)) z‖ ≤ A := by
  let J := ContinuousLinearMap.inr ℝ P ℂ
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun z ↦ by simp [J,Prod.norm_def]
  have hd (i : ℕ) : ∃ A : ℝ≥0, ∀ p ∈ K, ∀ z, ‖iteratedFDeriv ℝ i (fun y ↦ f (p,y)) z‖ ≤ A := by
    obtain ⟨A,hA⟩ := (hK.prod (isCompact_closedBall (0:ℂ) T)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
    refine ⟨A.toNNReal,fun p hp z ↦ ?_⟩
    by_cases hz : z ∈ Metric.closedBall (0:ℂ) T
    · let a : P × ℂ := (p,0)
      let g (x : P × ℂ) := f (a+x)
      have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_const.add contDiff_id)
      have he (y : ℂ) : a + J y = (p,y) := by simp [a,J]
      rw [show (fun y ↦ f (p,y)) = g ∘ J from funext fun y ↦ congrArg f (he y).symm,
        J.iteratedFDeriv_comp_right hg z (i := i) (by exact_mod_cast le_top)]
      have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i g (J z)) (fun _ ↦ J)
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
      refine h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)).trans ?_)
      rw [show g = _ from rfl,iteratedFDeriv_comp_add_left,he]
      exact (hA (p,z) ⟨hp,hz⟩).trans (Real.le_coe_toNNReal _)
    · have hsub : tsupport (fun z : ℂ ↦ f (p,z)) ⊆ Metric.closedBall (0:ℂ) T :=
        closure_minimal (fun z h ↦ Metric.mem_closedBall.mpr (by simpa using hs p z h)) Metric.isClosed_closedBall
      have h : iteratedFDeriv ℝ i (fun y ↦ f (p,y)) z = 0 := notMem_support.mp
        (fun h ↦ hz (hsub (support_iteratedFDeriv_subset _ h)))
      rw [h,norm_zero]
      positivity
  choose A hA using hd
  refine ⟨∑ i ∈ Finset.range (r+1), A i,fun p hp i hi z ↦ (hA i p hp z).trans ?_⟩
  exact_mod_cast Finset.single_le_sum (f := A) (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

end

section

/-- Multiplying a uniformly bounded smooth amplitude by a word of phases
costs one power of the length for each derivative. -/
private theorem lowCutoff_amplitude_word {ι : Type*} {a : ℂ → ℂ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (f : ι → ℂ → ℂ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (r : ℕ) (M A : ℝ≥0) (w : List ι) (z : ℂ)
    (h : ∀ i j, j ≤ r → ‖iteratedFDeriv ℝ j (f i) z‖ ≤ (M:ℝ)^j)
    (hb : ∀ j ≤ r, ‖iteratedFDeriv ℝ j a z‖ ≤ A) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun y ↦ a y*(w.map (fun i ↦ f i y)).prod) z‖ ≤
      A*(1+(w.length : ℝ)*M)^j := by
  have hword (l : List ι) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (l.map (fun i ↦ f i y)).prod) := by
    induction l with
    | nil => exact contDiff_const
    | cons i l ih => exact (hf i).mul ih
  intro j hj
  refine (norm_iteratedFDeriv_mul_le ha (hword _) z (n := j) (by exact_mod_cast le_top)).trans ?_
  rw [add_pow,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hj
  have hrem := lowCutoff_word_derivatives f hf r M M.2 w z h (j-k) ((Nat.sub_le ..).trans hj)
  calc
    _ ≤ (j.choose k:ℝ)*A * ((w.length:ℝ)*M)^(j-k) := by gcongr; exact hb k hk'
    _ = _ := by rw [one_pow,one_mul]; ring

end

section

/-- A fixed annulus supports an arbitrary word in a finite family of unitary
phases. Writing the imaginary weight as a bounded frequency repeated one
more time than the length of the word gives uniform polynomial bounds. -/
private theorem lowCutoff_annular_profiles {ι : Type*} [Fintype ι] (ψ : ι → ℂ → ℂ)
    (hψ : ∀ i z, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) (ψ i) z)
    (hunit : ∀ i z, z ≠ 0 → ‖ψ i z‖ = 1) (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (d r : ℕ) (hd : 0 < d) (mass : ℂ) (K : ℝ≥0) :
    ∃ T A : ℝ≥0, ∀ (w : List ι) (s : ℂ), |s.re| ≤ K → |s.im| ≤ K*(1+(w.length:ℝ)) →
      ∃ f : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, f z ≠ 0 → ‖z‖ ≤ T) ∧
        (∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A * (1+(w.length:ℝ))^r) ∧
        ∀ z ≠ 0, f z = b (Real.log (‖z‖^d)) * Complex.exp (-s*Real.log (‖z‖^d)) *
          (w.map (fun i ↦ ψ i z)).prod / mass := by
  classical
  obtain ⟨B,η,hB,hBc,hB0,hη,hηc,hη0,hη1,hηB,hBx⟩ := lowCutoff_annulus_data b hb hk d hd
  obtain ⟨T,hT⟩ := isBounded_iff_forall_norm_le.mp hBc.isBounded
  obtain ⟨T',hT'⟩ := isBounded_iff_forall_norm_le.mp hηc.isBounded
  let L (z : ℂ) := Real.log (‖z‖^d)
  have hL (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) L z :=
    ((contDiffAt_norm ℝ hz).pow d).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  let amp (x : ℝ × ℂ) := B x.2 * (Complex.exp (-(x.1:ℂ) * L x.2) / mass)
  let phase (x : ℝ × ℂ) := η x.2 * Complex.exp (-Complex.I * x.1 * L x.2)
  have hamp : ContDiff ℝ (⊤ : ℕ∞) amp := lowCutoff_annulus_smooth _ hB hB0 _ fun x hx ↦ by
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x contDiffAt_fst).neg.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hL x.2 hx).comp x contDiffAt_snd))).cexp.div_const _
  have hphase : ContDiff ℝ (⊤ : ℕ∞) phase := lowCutoff_annulus_smooth _ hη hη0 _ fun x hx ↦ by
    exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x contDiffAt_fst)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hL x.2 hx).comp x contDiffAt_snd))).cexp
  let P := Metric.closedBall (0:ℝ) (K:ℝ)
  obtain ⟨A,hA⟩ := lowCutoff_fiber_bounds amp hamp (K := P) (isCompact_closedBall ..)
    (fun p z h ↦ hT z (subset_tsupport _ (left_ne_zero_of_mul h))) r
  obtain ⟨M,hM⟩ := lowCutoff_fiber_bounds phase hphase (K := P) (isCompact_closedBall ..)
    (fun p z h ↦ hT' z (subset_tsupport _ (left_ne_zero_of_mul h))) r
  let letter (i : ι) (z : ℂ) := η z * ψ i z
  have hc (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (letter i) := by
    have h := lowCutoff_annulus_smooth η hη hη0 (fun x : ℝ × ℂ ↦ ψ i x.2)
      (fun x hx ↦ (hψ i _ hx).comp x contDiffAt_snd)
    exact h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ((0:ℝ),z)))
  have hd' (i : ι) (j : ℕ) : ∃ a : ℝ≥0, ∀ z, ‖iteratedFDeriv ℝ j (letter i) z‖ ≤ a := by
    obtain ⟨a,ha⟩ := ((hc i).continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((show HasCompactSupport (letter i) from hηc.mul_right).iteratedFDeriv j)
    exact ⟨a.toNNReal, fun z ↦ (ha z).trans (Real.le_coe_toNNReal _)⟩
  choose c hc' using hd'
  let M' : ℝ≥0 := 1 + M + ∑ i, ∑ j ∈ Finset.range (r+1), c i j
  have hm' : 1 ≤ M' := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hmM : M ≤ M' := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hmc (i : ι) {j : ℕ} (hj : j ≤ r) : c i j ≤ M' := by
    refine (Finset.single_le_sum (f := c i) (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
    exact (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range (r+1), c i j)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans (le_add_left le_rfl)
  refine ⟨T.toNNReal, A*(1+2*M')^r,fun w s hs hi ↦ ?_⟩
  let W := 1+(w.length:ℝ)
  have hW : 1 ≤ W := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hw : 0 < W := zero_lt_one.trans_le hW
  let t := s.im/W
  have ht : t ∈ P := by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hw]
    exact (div_le_iff₀ hw).mpr hi
  have hre : s.re ∈ P := by simpa only [P,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hs
  let f : ι ⊕ Unit → ℂ → ℂ := Sum.elim letter (fun _ z ↦ phase (t,z))
  let l := (w.map Sum.inl) ++ List.replicate (w.length+1) (Sum.inr ())
  have hl (z : ℂ) : (l.map (fun i ↦ f i z)).prod =
      (w.map (fun i ↦ letter i z)).prod * phase (t,z)^(w.length+1) := by
    simp [l,f,Function.comp_def,List.map_map]
  have hf (i) : ContDiff ℝ (⊤ : ℕ∞) (f i) := by
    cases i with
    | inl i => exact hc i
    | inr i => exact hphase.comp (contDiff_const.prodMk contDiff_id)
  have hletter (i) (j : ℕ) (hj : j ≤ r) (z : ℂ) : ‖iteratedFDeriv ℝ j (f i) z‖ ≤ (M':ℝ)^j := by
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero,pow_zero]
      rcases i with i|i
      · change ‖η z * ψ i z‖ ≤ 1
        by_cases hz : z = 0
        · subst z; rw [hη0.eq_of_nhds]; simp
        · rw [norm_mul,hunit _ _ hz,mul_one]; exact hη1 z
      · change ‖η z * Complex.exp _‖ ≤ 1
        simp only [norm_mul,Complex.norm_exp, Complex.mul_re,Complex.neg_re,Complex.I_re,
          Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,neg_zero,Real.exp_zero,mul_one]
        exact hη1 z
    | succ j =>
      have hpow : (M':ℝ) ≤ (M':ℝ)^(j+1) := le_self_pow₀ (by exact_mod_cast hm') (Nat.succ_ne_zero _)
      apply le_trans _ hpow
      cases i with
      | inl i => exact (hc' i _ z).trans (by exact_mod_cast hmc i hj)
      | inr i => exact (hM t ht _ hj z).trans (by exact_mod_cast hmM)
  let g (z : ℂ) := amp (s.re,z) * (l.map (fun i ↦ f i z)).prod
  have hgc (w' : List (ι ⊕ Unit)) : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (w'.map (fun i ↦ f i z)).prod) := by
    induction w' with
    | nil => exact contDiff_const
    | cons i w' ih => exact (hf i).mul ih
  have hac : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ amp (s.re,z)) := hamp.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨g,hac.mul (hgc l),fun z h ↦ (hT z (subset_tsupport _ (left_ne_zero_of_mul
    (left_ne_zero_of_mul h)))).trans (Real.le_coe_toNNReal _), fun j hj z ↦ ?_, fun z hz ↦ ?_⟩
  · have h := lowCutoff_amplitude_word hac f hf r M' A l z (fun i j hj ↦ hletter i j hj z) (fun j hj ↦ hA _ hre j hj z) j hj
    have hlen : (l.length:ℝ) ≤ 2*W := by simp [l,W]; linarith
    have hbnd : 1+(l.length:ℝ)*M' ≤ (1+2*(M':ℝ))*W := by
      calc
        _ ≤ W + (2*W)*M' := add_le_add hW (mul_le_mul_of_nonneg_right hlen M'.2)
        _ = _ := by ring
    refine h.trans ((mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbnd _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hW) hj)) A.2).trans_eq ?_)
    change (A:ℝ) * ((1+2*(M':ℝ))*W)^r = ((A*(1+2*M')^r:ℝ≥0):ℝ)*W^r
    simp only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_add,NNReal.coe_one,NNReal.coe_ofNat,mul_pow,mul_assoc]
  · dsimp only [g]
    rw [hl, ← hBx z hz]
    by_cases hzero : B z = 0
    · simp [amp,hzero]
    have hηz := hηB z hzero
    simp only [amp,phase,letter,hηz,one_mul]
    rw [← Complex.exp_nat_mul,← mul_assoc,← mul_assoc]
    have he : (-(s.re:ℂ)*L z) + ((w.length+1:ℕ):ℂ)*(-Complex.I*t*L z) = -s * L z := by
      have ht : ((w.length+1:ℕ):ℂ)*(t:ℂ) = (s.im:ℂ) := by
        exact_mod_cast (show ((w.length+1:ℕ):ℝ)*t = s.im by
          have he : ((w.length+1:ℕ):ℝ) = W := by dsimp [W]; push_cast; ring
          rw [he]
          exact mul_div_cancel₀ _ hw.ne')
      calc
        _ = -(s.re:ℂ)*L z - Complex.I*(((w.length+1:ℕ):ℂ)*(t:ℂ))*L z := by ring
        _ = -s * L z := by rw [ht]; linear_combination -(L z : ℂ) * Complex.re_add_im s
    rw [← he, Complex.exp_add]
    ring_nf

end

section

/-- The inverse of a local character is the restriction of a smooth
unitary phase on the punctured complex plane. -/
private theorem lowCutoff_phase (v : InfinitePlace F) (w : Ω) :
    ∃ ψ : ℂ → ℂ, (∀ z ≠ 0, ContDiffAt ℝ (⊤ : ℕ∞) ψ z) ∧
      (∀ z ≠ 0, ‖ψ z‖ = 1) ∧ ∀ u : v.Completionˣ,
      ψ (InfinitePlace.Completion.extensionEmbedding v u.val) =
        (sLocalInfiniteRestriction v (twist(liftχ(w),0)) u)⁻¹ := by
  obtain ⟨e,k,he,hφ,_⟩ := lowCutoff_polar τ hτ v w
  let θ (z : ℂ) := z / (‖z‖:ℂ)
  let L (z : ℂ) := Real.log (‖z‖^v.mult)
  let f (z : ℂ) := Complex.exp (e * L z) * (θ z)^k
  have hθ (z : ℂ) (hz : z ≠ 0) : ‖θ z‖ = 1 := by
    rw [show θ z = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  have hnorm (z : ℂ) (hz : z ≠ 0) : ‖f z‖ = 1 := by
    simp only [f,norm_mul,norm_zpow,hθ z hz,one_zpow,mul_one,Complex.norm_exp,Complex.mul_re,
      he,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]
  refine ⟨fun z ↦ (f z)⁻¹,fun z hz ↦ ?_,fun z hz ↦ by simp [hnorm z hz],?_⟩
  · have hn := contDiffAt_norm (n := (↑(⊤:ℕ∞))) ℝ hz
    have hL : ContDiffAt ℝ (⊤ : ℕ∞) L z := (hn.pow _).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    have ht : ContDiffAt ℝ (⊤ : ℕ∞) θ z := by
      have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp z hn).fun_inv
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      simp only [θ,div_eq_mul_inv]
      exact contDiffAt_id.mul h
    have ht' : θ z ≠ 0 := norm_ne_zero_iff.mp ((hθ z hz).trans_ne one_ne_zero)
    have hpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ θ x ^ k) z := by
      cases k with
      | ofNat j => change ContDiffAt ℝ _ (fun x ↦ θ x ^ (j:ℕ)) z; exact ht.pow j
      | negSucc j => simp only [zpow_negSucc]; exact (ht.pow (j+1)).fun_inv (pow_ne_zero _ ht')
    have h : ContDiffAt ℝ (⊤ : ℕ∞) f z :=
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hL)).cexp.mul hpow
    exact h.inv (norm_ne_zero_iff.mp ((hnorm z hz).trans_ne one_ne_zero))
  · intro u
    rw [hφ]
    simp only [f,θ,L,zero_add]

end

section

/-- Relative characters at a fixed local unit multiply on the lattice. -/
private theorem lowCutoff_local_hom (v : InfinitePlace F) (V : OpenSubgroup finiteUnits)
    (u : v.Completionˣ) :
    ∃ φ : Λ(V) →* ℂ, ∀ w, φ w = sLocalInfiniteRestriction v (twist(liftχ(w.val),0)) u := by
  refine (normalized_character_hom τ hτ).elim fun χ hχ ↦ ?_
  refine (lowCutoff_localChart (S := S) v).elim fun j hj ↦ ?_
  let eval : PontryaginDual Jₛ →* Circle := MonoidHom.mk' (fun c ↦ c (j u)) (fun _ _ ↦ rfl)
  let φ := Circle.coeHom.comp (eval.comp (χ.comp (Λ(V)).subtype))
  refine ⟨φ,fun w ↦ ?_⟩
  have h := DFunLike.congr_fun (hj (liftχ(w.val)) 0) u
  change _ = (liftχ(w.val) (j u):ℂ) * _^(0:ℂ) at h
  rw [Complex.cpow_zero,mul_one] at h
  change (χ w.val (j u):ℂ) = _
  exact (congrArg (fun c : PontryaginDual Jₛ ↦ (c (j u):ℂ)) (hχ w.val)).trans h.symm

end

section

/-- Each signed lattice generator has a fixed smooth unitary polar phase on
the punctured plane. On local units the product for a word is the inverse
of its normalized character. -/
private theorem lowCutoff_letters (v : InfinitePlace F) (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) :
    ∃ ψ : Fin n × Bool → ℂ → ℂ,
      (∀ i z, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) (ψ i) z) ∧
      (∀ i z, z ≠ 0 → ‖ψ i z‖ = 1) ∧
      ∀ (l : List (Fin n × Bool)) (u : v.Completionˣ),
        (l.map (fun i ↦ ψ i (InfinitePlace.Completion.extensionEmbedding v u.val))).prod =
          (sLocalInfiniteRestriction v (twist(liftχ((gen.wordProd l).val),0)) u)⁻¹ := by
  classical
  let a (i : Fin n × Bool) := cond i.2 (gen.val i.1) (gen.val i.1)⁻¹
  choose ψ hs hu he using fun i ↦ lowCutoff_phase τ hτ v (a i).val
  refine ⟨ψ,hs,hu,fun l u ↦ ?_⟩
  obtain ⟨φ,hφ⟩ := lowCutoff_local_hom τ hτ v V u
  simp_rw [he,← hφ]
  induction l with
  | nil => simp
  | cons i l ih =>
    rcases i with ⟨x,b⟩
    simp only [List.map_cons,List.prod_cons,gen.wordProd_cons,map_mul,mul_inv,ih]
    rfl

end

section

/-- Cartesian smoothness, support and derivative bounds for a single local factor. -/
private def lowCutoff_localSpec (b : ℝ → ℂ) (w : Ω) (R : lowCluster_Box (InfinitePlace F))
    (v : InfinitePlace F) (l r : ℕ) (T A : ℝ) (f : ℂ → ℂ) : Prop :=
  let q := lowCutoff_shift R (lowCluster_node τ hτ w) v
  let χ := sLocalInfiniteRestriction v (twist(liftχ(w),R.center+q))
  let L (u : v.Completionˣ) := Real.log (‖u.val‖^v.mult)
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, f z ≠ 0 → ‖z‖ ≤ T) ∧
    (∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) ∧
    ∀ u : v.Completionˣ, f (InfinitePlace.Completion.extensionEmbedding v u.val) =
      lowCutoff_jet b (v ∈ R.places) q l (L u) /
      (χ u * ∫ t, b (L t) ∂infiniteLocalMultiplicativeTamagawaMeasure F v)

end

section

/-- The finitely many possible degrees bound the selected factors uniformly. -/
private theorem lowCutoff_selected_place (v : InfinitePlace F) (b : ℝ → ℂ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hk : HasCompactSupport b) (r m : ℕ) :
    ∃ T A : ℝ≥0, ∀ (w : Ω) {radius δ : ℝ} (R : lowCluster_Box (InfinitePlace F)),
      radius ≤ 1 → lowCluster_Fits R (lowCluster_node τ hτ w) m radius δ → v ∈ R.places →
      ∀ l ≤ Fintype.card (InfinitePlace F), ∃ f, lowCutoff_localSpec τ hτ b w R v l r T A f := by
  classical
  let mass := ∫ t : v.Completionˣ, b (Real.log (‖t.val‖^v.mult)) ∂infiniteLocalMultiplicativeTamagawaMeasure F v
  let p := Fintype.card (InfinitePlace F)
  let k := 2*(m+1)
  let I := Fin (k+1) × Fin (k+1) × Fin (p+1)
  have hd : 0 < v.mult := Nat.pos_of_ne_zero v.mult_ne_zero
  choose T A hsel using fun i : I ↦ lowCutoff_selected_profiles b hb hk v.mult
    i.2.2.val i.1.val i.2.1.val r hd mass
  refine ⟨∑ i, T i,∑ i, A i,?_⟩
  intro w radius δ R hr hfit hv l hl
  let Z := lowCluster_node τ hτ w
  let q := lowCutoff_shift R Z v
  let χ := sLocalInfiniteRestriction v (twist(liftχ(w),R.center+q))
  let L (u : v.Completionˣ) := Real.log (‖u.val‖^v.mult)
  have hnorm (u : v.Completionˣ) : ‖InfinitePlace.Completion.extensionEmbedding v u.val‖ = ‖u.val‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _
  have hne (u : v.Completionˣ) : InfinitePlace.Completion.extensionEmbedding v u.val ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  have hq : q = Z v (R.index v)-R.center := ite_eq_left hv
  have hZ : R.center+q = Z v (R.index v) := by rw [hq]; abel
  obtain ⟨a₁,a₂,hdeg,hmul⟩ := lowCutoff_monomial τ hτ v w (R.index v)
  have hdeg' : a₁+a₂ ≤ k := by
    change ((a₁+a₂:ℕ):ℝ) = -(v.mult:ℝ)*(Z v (R.index v)).re at hdeg
    rw [hfit.same_level v hv] at hdeg
    have hd' : v.mult ≤ 2 := by
      by_cases h : v.IsReal
      · simp [h.mult_eq_one]
      · rw [(InfinitePlace.not_isReal_iff_isComplex.mp h).mult_eq_two]
    have hs := mul_le_mul_of_nonneg_right (show (v.mult:ℝ) ≤ 2 by exact_mod_cast hd') (neg_nonneg.mpr hfit.level.2)
    apply (Nat.cast_le (α := ℝ)).mp
    dsimp only [k]
    push_cast
    push_cast at hdeg
    linarith [hfit.level.1]
  let i : I := (⟨a₁,by omega⟩,⟨a₂,by omega⟩,⟨l,by omega⟩)
  obtain ⟨f,hf,hs,hder,hf'⟩ := hsel i q ((lowCutoff_shift_bound hfit v).2.trans (by linarith [hfit.b_le]))
  have ht : T i ≤ ∑ j, T j := Finset.single_le_sum (f := T) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have ha : A i ≤ ∑ j, A j := Finset.single_le_sum (f := A) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  refine ⟨f,hf,fun z h ↦ (hs z h).trans (by exact_mod_cast ht),
    fun j hj z ↦ (hder j hj z).trans (by exact_mod_cast ha),fun u ↦ ?_⟩
  rw [hf' _ (hne u),hnorm]
  change lowCutoff_jet b True q l (L u) * (_^a₁ * _^a₂) / mass = _
  have hχ : χ = sLocalInfiniteRestriction v (twist(liftχ(w),Z v (R.index v))) := congrArg (fun s : ℂ ↦ sLocalInfiniteRestriction v (twist(liftχ(w),s))) hZ
  have hk' : lowCutoff_jet b (v ∈ R.places) q l = lowCutoff_jet b True q l :=
    congrArg (fun p ↦ lowCutoff_jet b p q l) (eq_true hv)
  have hmon := (congrArg (·⁻¹) (DFunLike.congr_fun hχ u)).trans (hmul u)
  have halg (b b' x y m : ℂ) (hb : b = b') (hx : x⁻¹ = y) :
      b' * y / m = b / (x * m) := by rw [hb,← hx]; simp only [div_eq_mul_inv,mul_inv,mul_assoc]
  exact halg _ _ _ _ mass (congrFun hk' _) hmon

end

section

/-- Evaluation of an annular jet after the inverse unitary phase and the
radial exponential have been extracted. -/
private theorem lowCutoff_annular_value (b : ℝ → ℂ) {p : Prop} (hp : ¬p)
    (q s : ℂ) (x : ℝ) (c c₀ m : ℂ) (hc : c = Complex.exp (s * x) * c₀) :
    b x * Complex.exp (-s * x) * c₀⁻¹ / m = lowCutoff_jet b p q 0 x / (c * m) := by
  rw [hc]
  simp only [lowCutoff_jet, ite_eq_right hp, Function.iterate_zero_apply, neg_mul, Complex.exp_neg,
    div_eq_mul_inv, mul_inv]
  ring

end

section

/-- The annular factor is the inverse angular word times its radial weight. -/
private theorem lowCutoff_annular_place (v : InfinitePlace F) (b : ℝ → ℂ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hk : HasCompactSupport b) (r m : ℕ)
    (V : OpenSubgroup finiteUnits) {n : ℕ} (gen : Group.Generators Λ(V) (Fin n)) :
    ∃ T A : ℝ≥0, ∀ (w : Λ(V)) {radius δ : ℝ} (R : lowCluster_Box (InfinitePlace F)),
      radius ≤ 1 → lowCluster_Fits R (lowCluster_node τ hτ w.val) m radius δ → v ∉ R.places →
      ∃ f, lowCutoff_localSpec τ hτ b w.val R v 0 r T (A*wt(gen,w,r)) f := by
  classical
  let mass := ∫ t : v.Completionˣ, b (Real.log (‖t.val‖^v.mult)) ∂infiniteLocalMultiplicativeTamagawaMeasure F v
  have hd : 0 < v.mult := Nat.pos_of_ne_zero v.mult_ne_zero
  obtain ⟨ψ,hψ,hunit,hprod⟩ := lowCutoff_letters τ hτ v V gen
  obtain ⟨B,hB⟩ := lowCutoff_center_bound τ hτ V gen
  let K : ℝ≥0 := B+m+1
  obtain ⟨T',A',hann⟩ := lowCutoff_annular_profiles ψ hψ hunit b hb hk v.mult r hd mass K
  refine ⟨T',A',?_⟩
  intro w radius δ R hr hfit hv
  let Z := lowCluster_node τ hτ w.val
  let q := lowCutoff_shift R Z v
  let χ := sLocalInfiniteRestriction v (twist(liftχ(w.val),R.center+q))
  let L (u : v.Completionˣ) := Real.log (‖u.val‖^v.mult)
  let W := 1+(gen.wordLength w:ℝ)
  have hW : 1 ≤ W := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hnorm (u : v.Completionˣ) : ‖InfinitePlace.Completion.extensionEmbedding v u.val‖ = ‖u.val‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _
  have hne (u : v.Completionˣ) : InfinitePlace.Completion.extensionEmbedding v u.val ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  obtain ⟨word,hmin,hword⟩ := gen.exists_isGeodesic w
  have hlen := hmin.eq.symm.trans (congrArg gen.wordLength hword)
  have hK : (B:ℝ) ≤ K := by exact_mod_cast (show B ≤ K from (le_add_right le_rfl).trans (le_add_right le_rfl))
  have hs : |R.center.re| ≤ K := by
    rw [abs_of_nonpos hfit.level.2]
    dsimp only [K]
    push_cast
    linarith [hfit.level.1,(show 0 ≤ (B:ℝ) from B.2)]
  have hi : |R.center.im| ≤ K*(1+(word.length:ℝ)) := by
    rw [hlen]
    exact (le_add_of_nonneg_left zero_le_one).trans ((hB w hr hfit).trans
      (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hW)))
  obtain ⟨f,hf,hs',hder,he⟩ := hann word R.center hs hi
  refine ⟨f,hf,hs',fun j hj z ↦ ?_,fun u ↦ ?_⟩
  · rw [← hlen]
    exact hder j hj z
  · let X := InfinitePlace.Completion.extensionEmbedding v u.val
    let χ₀ := sLocalInfiniteRestriction v (twist(liftχ(w.val),0)) u
    have hχ₀ : χ₀ ≠ 0 := ((Group.isUnit u).map (sLocalInfiniteRestriction v (twist(liftχ(w.val),0))).toMonoidHom).ne_zero
    have hq : q = 0 := ite_eq_right hv
    have ht := lowCutoff_twist_ratio (liftχ(w.val)) v R.center 0 u
    change _ / χ₀ = _ at ht
    rw [sub_zero] at ht
    have hχ : χ u = Complex.exp (R.center*(L u)) * χ₀ := by
      dsimp only [χ]; rw [hq,add_zero]; exact (div_eq_iff hχ₀).mp ht
    have hp := (hprod word u).trans (congrArg (fun a : Λ(V) ↦
      (sLocalInfiniteRestriction v (twist(liftχ(a.val),0)) u)⁻¹) hword)
    have eval := he _ (hne u)
    rw [hnorm] at eval
    change f X = b (L u) * Complex.exp (-R.center * L u) *
      (word.map (fun i ↦ ψ i X)).prod / mass at eval
    exact eval.trans ((congrArg (fun y ↦ b (L u) * Complex.exp (-R.center * L u) * y / mass) hp).trans
      (lowCutoff_annular_value b hv q R.center (L u) (χ u) χ₀ mass hχ))

end

section

/-- At one place the centred cutoff has a smooth extension to the complex
plane, evaluated on the embedded real line at real places. Both its support
radius and the constants in its derivative bound are uniform. -/
private theorem lowCutoff_place_profile (v : InfinitePlace F) (b : ℝ → ℂ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hk : HasCompactSupport b)
    (r m : ℕ) (V : OpenSubgroup finiteUnits) {n : ℕ} (gen : Group.Generators Λ(V) (Fin n)) :
    ∃ (T A : ℝ≥0) (D : ℕ), ∀ (w : Λ(V)) {radius δ : ℝ} (R : lowCluster_Box (InfinitePlace F)),
      let Z := lowCluster_node τ hτ w.val
      let q := lowCutoff_shift R Z v
      let χ := sLocalInfiniteRestriction v (twist(liftχ(w.val),R.center+q))
      let L (u : v.Completionˣ) := Real.log (‖u.val‖^v.mult)
      radius ≤ 1 → lowCluster_Fits R Z m radius δ → ∀ l ≤ Fintype.card (InfinitePlace F),
      (v ∉ R.places → l = 0) → ∃ f : ℂ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, f z ≠ 0 → ‖z‖ ≤ T) ∧
      (∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A * wt(gen,w,D)) ∧
      ∀ u : v.Completionˣ, f (InfinitePlace.Completion.extensionEmbedding v u.val) =
        lowCutoff_jet b (v ∈ R.places) q l (L u) / (χ u *
          ∫ t, b (L t) ∂infiniteLocalMultiplicativeTamagawaMeasure F v) := by
  classical
  obtain ⟨T,A,hsel⟩ := lowCutoff_selected_place τ hτ v b hb hk r m
  obtain ⟨T',A',hann⟩ := lowCutoff_annular_place τ hτ v b hb hk r m V gen
  refine ⟨T+T',A+A',r,?_⟩
  intro w radius δ R Z q χ L hr hfit l hl h₀
  let W := (1+(gen.wordLength w:ℝ))^r
  have hW : 1 ≤ W := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  by_cases hv : v ∈ R.places
  · obtain ⟨f,hf,hs,hj,he⟩ := hsel w.val R hr hfit hv l hl
    refine ⟨f,hf,fun z h ↦ (hs z h).trans (by exact_mod_cast (show T ≤ T+T' from le_add_right le_rfl)),
      fun j h z ↦ (hj j h z).trans ?_,he⟩
    exact ((show (A:ℝ) ≤ (A+A':ℝ≥0) by exact_mod_cast (show A ≤ A+A' from le_add_right le_rfl))).trans
      (le_mul_of_one_le_right (A+A').2 hW)
  · have hzero := h₀ hv
    subst l
    obtain ⟨f,hf,hs,hj,he⟩ := hann w R hr hfit hv
    exact ⟨f,hf,fun z h ↦ (hs z h).trans (by exact_mod_cast (show T' ≤ T+T' from le_add_left le_rfl)),
      fun j h z ↦ (hj j h z).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show A' ≤ A+A' from le_add_left le_rfl)) (zero_le_one.trans hW)),he⟩

end

section

/-- On the selected coordinates the local functions extend through zero as
cutoff monomials. On the other coordinates all twists are supported on fixed
annuli. Their Cartesian Schwartz seminorms cost a polynomial at a fixed level. -/
private theorem lowCutoff_test_seminorm (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (r m : ℕ) (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) :
    ∃ (A : ℝ≥0) (D : ℕ), ∀ (w : Λ(V)) {radius δ : ℝ} (R : lowCluster_Box (InfinitePlace F)),
      radius ≤ 1 → lowCluster_Fits R (lowCluster_node τ hτ w.val) m radius δ →
      ∀ v₀ ∈ R.places, ∀ l < R.places.card, ∃ g : ArchTest,
        lowCluster_schwartzSeminorm r g ≤ A * wt(gen,w,D) ∧
        ∀ u : (v : InfinitePlace F) → v.Completionˣ, g (Multiplicative.ofAdd (fun v ↦ (u v).val)) = lowCutoff_testValue τ hτ b w.val R v₀ l u := by
  classical
  obtain ⟨π,hπ,hcoord⟩ := lowCutoff_coordinates (F := F)
  have hπ' (v : InfinitePlace F) : ‖π v‖ ≤ 1 := (π v).opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul,hπ,mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ v) le_rfl
  have hn {x : mixedEmbedding.mixedSpace F} {T : ℝ} (h : ∀ v, ‖π v x‖ ≤ T) : ‖x‖ ≤ T := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.sup'_le _ _ fun v _ ↦ (hπ v x) ▸ h v
  choose T A d hs using fun v ↦ lowCutoff_place_profile τ hτ v b hb hk r m V gen
  let t := ∑ v, T v
  let a := ∑ v, A v
  let D := Finset.univ.sup d
  let k := Fintype.card (InfinitePlace F)
  obtain ⟨C,hC⟩ := lowCutoff_cartesian π hπ' hn r t
  refine ⟨C*a^k,D*k, fun w _ _ R hr hfit v₀ hv₀ l hl ↦ ?_⟩
  let j (v : InfinitePlace F) := if v = v₀ then l else 0
  have hj (v : InfinitePlace F) : j v ≤ k := by
    dsimp [j]
    split_ifs
    · exact hl.le.trans (Finset.card_le_univ _)
    · exact Nat.zero_le _
  choose f hf hT hder heq using fun v ↦ hs v w R hr hfit (j v) (hj v) (fun h ↦
    ite_eq_right (show v ≠ v₀ from fun e ↦ h (e.symm ▸ hv₀)))
  let W := 1+(gen.wordLength w : ℝ)
  have hW : 1 ≤ W := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g,hg,hbnd⟩ := hC f (a*W^D) (by positivity) hf
    (fun v z hz ↦ (hT v z hz).trans (by exact_mod_cast (show T v ≤ t from
      Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ v))))
    (fun v i hi z ↦ (hder v i hi z).trans (mul_le_mul
      (by exact_mod_cast (show A v ≤ a from Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ v)))
      (pow_le_pow_right₀ hW (Finset.le_sup (f := d) (Finset.mem_univ v)))
      (pow_nonneg (zero_le_one.trans hW) _) a.2))
  let J := (archimedeanSchwartzBruhat_equiv (F := F)).choose
  refine ⟨J g, ?_, fun u ↦ ?_⟩
  · change ((Finset.Iic (r,r)).sup (schwartzSeminormFamily ℂ _ ℂ)) (J.symm (J g)) ≤ _
    rw [J.symm_apply_apply]
    refine hbnd.trans_eq ?_
    push_cast
    rw [mul_pow, pow_mul, mul_assoc]
  · rw [(archimedeanSchwartzBruhat_equiv (F := F)).choose_spec, hg]
    exact Finset.prod_congr rfl fun v _ ↦ (congrArg (f v) (hcoord v _)).trans (heq v _)

end

section

/-- A local multiplicative Haar measure projects in log norm to a positive
multiple of Lebesgue measure. Normalizing the annulus by its mass cancels it. -/
private theorem lowCutoff_log_measure (v : InfinitePlace F) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : ℝ → ℂ, Continuous f →
      (∫ u : v.Completionˣ, f (Real.log (‖u.val‖^v.mult))
        ∂infiniteLocalMultiplicativeTamagawaMeasure F v) = (c : ℂ) * ∫ x, f x := by
  let : BorelSpace v.Completion := ⟨rfl⟩
  have hu (M : Type _) [GroupWithZero M] [TopologicalSpace M] [ContinuousInv₀ M]
      [MeasurableSpace M] [BorelSpace M] : BorelSpace Mˣ := by
    constructor
    change MeasurableSpace.comap Units.val ‹MeasurableSpace M› = _
    rw [Units.isEmbedding_val₀.eq_induced, borel_comap, BorelSpace.measurable_eq (α := M)]
  let : BorelSpace v.Completionˣ := hu v.Completion
  let μ := infiniteLocalMultiplicativeTamagawaMeasure F v
  let : μ.IsHaarMeasure := infiniteLocalMultiplicativeTamagawaMeasure_haar F v
  let ν : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let : ν.IsHaarMeasure := by
    let : IsFiniteMeasureOnCompacts ν := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
    let : Measure.IsOpenPosMeasure ν := inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure ℝ))
    let : ν.IsMulLeftInvariant :=
      ⟨fun t ↦ (measurePreserving_add_left (volume : Measure ℝ) t.toAdd).map_eq⟩
    constructor
  let m : v.Completionˣ →* ℝ≥0ˣ := (Units.map nnNormHom.toMonoidHom)^v.mult
  let φ := positiveRealLogEquiv.toMonoidHom.comp m
  have hm (u : v.Completionˣ) : ((m u).val : ℝ) = ‖u.val‖^v.mult := NNReal.coe_pow ..
  have hφ (u : v.Completionˣ) : (φ u).toAdd = Real.log (‖u.val‖^v.mult) :=
    (positiveRealLogEquiv_apply (m u)).trans (congrArg Real.log (hm u))
  have hmproper : IsProperMap m := by
    have h := (isProperMap_ideleClassNorm F).comp (isClosedEmbedding_ideleClass_ofCompletion F v).isProperMap
    have he : ideleClassNorm F ∘ IdeleClassGroup.ofCompletion (𝓞 F) F v = m :=
      funext (ideleClassNorm_ofCompletion F v)
    exact he ▸ h
  have hp : IsProperMap φ := positiveRealLogEquiv.toHomeomorph.isProperMap.comp hmproper
  obtain ⟨σ,hσ⟩ := lowCutoff_ray v
  have hs : Surjective m := fun t ↦ ⟨σ t, Units.ext (NNReal.coe_injective ((hm _).trans (hσ t).2))⟩
  let : (μ.map φ).IsHaarMeasure := Measure.isHaarMeasure_map μ φ hp.continuous
    (positiveRealLogEquiv.surjective.comp hs) (isProperMap_iff_tendsto_cocompact.mp hp).2
  let c := Measure.haarScalarFactor (μ.map φ) ν
  refine ⟨c, Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, fun f hf ↦ ?_⟩
  calc
    _ = ∫ t : Multiplicative ℝ, f t.toAdd ∂μ.map φ := by
      have hmeas : AEStronglyMeasurable (fun t : Multiplicative ℝ ↦ f t.toAdd) (μ.map φ) :=
        hf.aestronglyMeasurable
      rw [integral_map hp.continuous.aemeasurable hmeas]
      exact integral_congr_ae (ae_of_all _ fun u ↦ congrArg f (hφ u).symm)
    _ = _ := by
      rw [Measure.isMulLeftInvariant_eq_smul (μ.map φ) ν, integral_smul_nnreal_measure]
      rfl

end

section

/-- The Mellin integral of the upper tail of a compact profile gives its
Laplace transform divided by the variable. -/
private theorem lowCutoff_tail_integral {b : ℝ → ℂ} (hb : Continuous b)
    (hk : HasCompactSupport b) {d : ℂ} (hd : 0 < d.re) :
    let K (x : ℝ) := ∫ y in Ioi x, b y
    Continuous K ∧ (∫ x : ℝ, Complex.exp (d*x) * K x) =
      (∫ x : ℝ, Complex.exp (d*x) * b x) / d := by
  intro K
  let E (x : ℝ) := Complex.exp (d*x)
  have hi : Integrable b := hb.integrable_of_hasCompactSupport hk
  have hK (x : ℝ) : HasDerivAt K (-b x) x := lowCutoff_tail_deriv hb hi x
  have hc : Continuous K := continuous_iff_continuousAt.mpr fun x ↦ (hK x).continuousAt
  have hE (x : ℝ) : HasDerivAt E (d*E x) x := by
    simpa [E,mul_comm] using (((hasDerivAt_id x).ofReal_comp).const_mul d).cexp
  have hEb : Integrable (fun x ↦ E x * b x) :=
    ((continuous_iff_continuousAt.mpr fun x ↦ (hE x).continuousAt).mul hb).integrable_of_hasCompactSupport
      hk.mul_left
  have hEK : Integrable (fun x ↦ E x * K x) := by
    obtain ⟨T,hT⟩ := hk.bddAbove
    have hzero {x : ℝ} (hx : T ≤ x) : K x = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      apply Function.notMem_support.mp
      exact fun h ↦ (hx.trans_lt hy).not_ge (hT (subset_tsupport _ h))
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := T), integrableOn_union]
    refine ⟨?_, integrableOn_zero.congr (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ ?_)⟩
    · have h := (integrableOn_exp_mul_complex_Iic hd T).norm.mul_const (∫ x, ‖b x‖)
      refine h.mono' (((continuous_iff_continuousAt.mpr fun x ↦ (hE x).continuousAt).mul hc).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hi.norm (ae_of_all _ fun y ↦ norm_nonneg _))) (norm_nonneg _)
    · change 0 = _ * K x
      rw [hzero hx.le, mul_zero]
  refine ⟨hc, (eq_div_iff (by intro h; simp [h] at hd)).2 ?_⟩
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hE x) (fun x _ ↦ hK x)
    (by simpa only [Pi.mul_def, Pi.neg_def, mul_neg] using hEb.neg)
    (by simpa only [Pi.mul_def, mul_assoc] using hEK.const_mul d) hEK
  simp only [mul_neg, integral_neg, mul_assoc, integral_const_mul, neg_inj] at h
  rw [mul_comm, h]

end

section

/-- Repeated application of the centred operator to a compact annular
density multiplies its transform by the corresponding power. Each density
remains smooth and compactly supported. -/
private theorem lowCutoff_density_transform {b : ℝ → ℂ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hk : HasCompactSupport b) (q d : ℂ) (l : ℕ) :
    let E (x : ℝ) := Complex.exp (d*x)
    let f := (fun h : ℝ → ℂ ↦ fun x ↦ q*h x - deriv h x)^[l] b
    ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      (∫ x, E x * f x) = (d+q)^l * ∫ x, E x * b x := by
  intro E
  let L (h : ℝ → ℂ) := fun x ↦ q*h x - deriv h x
  have hE (x : ℝ) : HasDerivAt E (d * E x) x := by
    simpa [E,mul_comm] using (((hasDerivAt_id x).ofReal_comp).const_mul d).cexp
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE x).continuousAt
  induction l with
  | zero => simpa using And.intro hb hk
  | succ l ih =>
    let f := L^[l] b
    obtain ⟨hf,hfc,hi⟩ := ih
    change ContDiff ℝ (⊤ : ℕ∞) f at hf
    change HasCompactSupport f at hfc
    change (∫ x, E x * f x) = _ at hi
    have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := hf.deriv'
    have hEf : Integrable (fun x ↦ E x * f x) := (hEc.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
    have hEd : Integrable (fun x ↦ E x * deriv f x) := (hEc.mul hd.continuous).integrable_of_hasCompactSupport hfc.deriv.mul_left
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hE x)
      (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt) hEd
      (by simpa only [Pi.mul_def, mul_assoc] using hEf.const_mul d) hEf
    simp only [mul_assoc, integral_const_mul] at h
    change ContDiff ℝ (⊤ : ℕ∞) (L^[l+1] b) ∧ HasCompactSupport (L^[l+1] b) ∧ _
    rw [Function.iterate_succ_apply']
    refine ⟨(contDiff_const.mul hf).sub hd, hfc.mul_left.sub hfc.deriv, ?_⟩
    change (∫ x, E x * (q*f x - deriv f x)) = _
    simp_rw [mul_sub, mul_left_comm (E _) q]
    rw [integral_sub (hEf.const_mul q) hEd, integral_const_mul, h, hi, pow_succ]
    ring

end

section

/-- The one-place normalized integral. The annulus has transform H, the
upper tail has transform H divided by its argument, and Euler powers
multiply both transforms by a power of the centred variable. -/
private theorem lowCutoff_local_integral (v : InfinitePlace F) {b : ℝ → ℂ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hk : HasCompactSupport b) (hmass : (∫ x, b x) = 1)
    (q d : ℂ) (l : ℕ) (sel : Prop) [Decidable sel] (hd : sel → 0 < d.re) :
    let L (u : v.Completionˣ) := Real.log (‖u.val‖^v.mult)
    let μ := infiniteLocalMultiplicativeTamagawaMeasure F v
    let K := lowCutoff_jet b sel q l
    (∫ u, (Complex.exp (d * L u) * K (L u)) / (∫ x, b (L x) ∂μ) ∂μ) =
      (d+q)^l * (∫ x : ℝ, Complex.exp (d*x) * b x) / (if sel then d else 1) := by
  classical
  intro L μ K
  obtain ⟨c,hc,hlog⟩ := lowCutoff_log_measure v
  let f := (fun h : ℝ → ℂ ↦ fun x ↦ q*h x - deriv h x)^[l] b
  have ⟨hf,hfc,hi⟩ := lowCutoff_density_transform hb hk q d l
  have he : Continuous (fun x : ℝ ↦ Complex.exp (d*x)) := by fun_prop
  have hK : Continuous K ∧ (∫ x : ℝ, Complex.exp (d*x) * K x) =
      (d+q)^l * (∫ x : ℝ, Complex.exp (d*x) * b x) / (if sel then d else 1) := by
    by_cases hs : sel
    · have ht := lowCutoff_tail_integral hf.continuous hfc (hd hs)
      simpa only [K,lowCutoff_jet,ite_eq_left hs,hi] using ht
    · simpa only [K,lowCutoff_jet,ite_eq_right hs,div_one] using And.intro hf.continuous hi
  have hmass' : (∫ x, b (L x) ∂μ) = (c:ℂ) := by
    rw [hlog b hb.continuous, hmass, mul_one]
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [hmass', integral_div, hlog (fun x : ℝ ↦ Complex.exp (d*x) * K x) (he.mul hK.1),
    mul_div_cancel_left₀ _ hc', hK.2]

end

section

/-- Direct integration of the local products on the right. A selected upper
tail contributes a single denominator, and integrating its logarithmic
derivatives by parts contributes the centred power. -/
private theorem lowCutoff_test_integral (b : ℝ → ℂ) (H : ℂ → ℂ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hk : HasCompactSupport b) (hmass : (∫ x, b x) = 1)
    (hH : ∀ s, H s = ∫ x : ℝ, Complex.exp (s*x) * b x)
    (w : Ω) (R : lowCluster_Box (InfinitePlace F)) (v₀ : InfinitePlace F)
    (l : ℕ) (g : ArchTest)
    (hg : ∀ u : (v : InfinitePlace F) → v.Completionˣ,
      g (Multiplicative.ofAdd (fun v ↦ (u v).val)) = lowCutoff_testValue τ hτ b w R v₀ l u)
    (z : ℂ) (hz : 0 < z.re) :
    let Z := lowCluster_node τ hτ w
    archMellinIntegral τ hτ w g z = (z-R.center)^l * (∏ v, H ((z-R.center)-lowCutoff_shift R Z v)) /
      (lowCluster_polynomial R Z).eval (z-R.center) := by
  classical
  intro Z
  let μ := infiniteLocalMultiplicativeTamagawaMeasure F
  let (v : InfinitePlace F) : (μ v).IsHaarMeasure := infiniteLocalMultiplicativeTamagawaMeasure_haar F v
  let (v : InfinitePlace F) : LocallyCompactSpace v.Completionˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let (v : InfinitePlace F) : SecondCountableTopology v.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let (v : InfinitePlace F) : SecondCountableTopology v.Completionˣ := Units.isEmbedding_val₀.secondCountableTopology
  let s := z - R.center
  let q := lowCutoff_shift R Z
  let d (v : InfinitePlace F) := s-q v
  let L (v : InfinitePlace F) (x : v.Completionˣ) := Real.log (‖x.val‖^v.mult)
  let j (v : InfinitePlace F) := if v = v₀ then l else 0
  let K (v : InfinitePlace F) := lowCutoff_jet b (v ∈ R.places) (q v) (j v)
  let mass (v : InfinitePlace F) := ∫ x, b (L v x) ∂μ v
  let f (v : InfinitePlace F) (x : v.Completionˣ) := Complex.exp (d v * L v x) * K v (L v x) / mass v
  let c := twist(liftχ(w),z)
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
  let eArch := ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
  have hprod (u : (v : InfinitePlace F) → v.Completionˣ) :
      c (QuotientGroup.mk (e.symm (eArch.symm u, 1))) = ∏ v, sLocalInfiniteRestriction v c (u v) := by
    obtain ⟨a,b',ha,_,h⟩ := sIdeleQuotientCharacter_eq_prod_restrictions F S c
    have h' := h (e.symm (eArch.symm u,1))
    change c _ = (∏ v, a v (eArch (e _).1 v)) * _ at h'
    rw [e.apply_symm_apply, eArch.apply_symm_apply] at h'
    have hh : ∀ v, a v (u v) = sLocalInfiniteRestriction v c (u v) := fun v ↦ ha v (u v)
    simpa only [map_one, Pi.one_apply, Finset.prod_const_one, mul_one] using
      h'.trans (congrArg (· * _) (Finset.prod_congr rfl fun v _ ↦ hh v))
  have he : archMellinIntegral τ hτ w g z = ∏ v, ∫ x, f v x ∂μ v := by
    refine Eq.trans ?_ (integral_fintype_prod_eq_prod f)
    apply integral_congr_ae
    refine ae_of_all _ fun u ↦ ?_
    change g _ * c (QuotientGroup.mk (e.symm (eArch.symm u,1))) = _
    rw [hg u, hprod, lowCutoff_testValue, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    let χ := sLocalInfiniteRestriction v (twist(liftχ(w),R.center+q v))
    change K v (L v (u v)) / (χ (u v) * mass v) * sLocalInfiniteRestriction v c (u v) = _
    have ht := lowCutoff_twist_ratio (liftχ(w)) v z (R.center+q v) (u v)
    change sLocalInfiniteRestriction v c (u v) / χ (u v) = _ at ht
    have hs : z - (R.center+q v) = d v := by dsimp only [d,s]; ring
    rw [hs] at ht
    change _ = Complex.exp (d v * L v (u v)) * K v (L v (u v)) / mass v
    rw [← ht]
    ring
  have hd (v : InfinitePlace F) (h : v ∈ R.places) : 0 < (d v).re := by
    obtain ⟨b',k,_,y,hy⟩ := lowCluster_levels τ hτ w v
    have hq : q v = Z v (R.index v) - R.center := ite_eq_left h
    simp only [d,s,hq,sub_sub_sub_cancel_right]
    rw [show Z v (R.index v) = _ from hy (R.index v)]
    simp only [Complex.sub_re]
    have := Nat.cast_nonneg (α := ℝ) (b'+k*R.index v)
    linarith
  have hfactor (v : InfinitePlace F) : (∫ x, f v x ∂μ v) =
      s^(j v) * H (d v) / (if v ∈ R.places then d v else 1) := by
    have hi := lowCutoff_local_integral v hb hk hmass (q v) (d v) (j v) _ (hd v)
    simpa only [d,sub_add_cancel,hH] using hi
  have hpow : (∏ v, s^(j v)) = s^l := by simp [j, apply_ite (s^·)]
  have hden : (∏ v, if v ∈ R.places then d v else 1) = (lowCluster_polynomial R Z).eval s := by
    rw [Finset.prod_ite_mem_eq,lowCluster_polynomial,Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp [d,q,lowCutoff_shift,hv]
  rw [he, Finset.prod_congr rfl (fun v _ ↦ hfactor v), Finset.prod_div_distrib,
    Finset.prod_mul_distrib, hpow, hden]

end

section

/-- Rapid decay of a product on a bounded strip survives bounded imaginary
translations of its factors. One factor supplies the full requested decay. -/
private theorem lowCutoff_product_decay {ι : Type*} [Fintype ι]
    (H : SchwartzBergman univ) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (q : ι → ℂ) (_v₀ : ι), (∀ v, (q v).re = 0 ∧ ‖q v‖ ≤ 1) →
      ∀ z : ℂ, |z.re| ≤ B → (1 + ‖z‖)^k * ‖∏ v, H.val (z-q v)‖ ≤ C := by
  classical
  obtain ⟨A, hA⟩ := bergman_abs_height_bounded H (a := -B) (b := B) (by linarith)
    (subset_univ _) k
  let L := max A 1
  let M := (B + 2)^k * L
  have hL : 1 ≤ L := le_max_right ..
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg (by linarith) _) (zero_le_one.trans hL)
  refine ⟨⟨M * L^(Fintype.card ι), by positivity⟩, fun q v₀ hq z hz ↦ ?_⟩
  have hv (v : ι) : (1 + |(z-q v).im|)^k * ‖H.val (z-q v)‖ ≤ L := by
    apply (hA _ _).trans (le_max_left ..)
    simpa only [mem_Icc, Complex.sub_re, (hq v).1, sub_zero] using abs_le.mp hz
  have hsmall (v : ι) : ‖H.val (z-q v)‖ ≤ L :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))).trans (hv v)
  have hbig : (1 + ‖z‖)^k * ‖H.val (z-q v₀)‖ ≤ M := by
    have hy := abs_sub (z-q v₀).im (-(q v₀).im)
    rw [Complex.sub_im, sub_neg_eq_add, sub_add_cancel, abs_neg] at hy
    have hyq := (Complex.abs_im_le_norm (q v₀)).trans (hq v₀).2
    change |z.im| ≤ |(z-q v₀).im| + |(q v₀).im| at hy
    have hsize : 1 + ‖z‖ ≤ (B+2) * (1+|(z-q v₀).im|) := by
      nlinarith only [Complex.norm_le_abs_re_add_abs_im z, hz, hy, hyq,
        abs_nonneg (z-q v₀).im, mul_nonneg hB (abs_nonneg (z-q v₀).im)]
    calc
      _ ≤ ((B+2)*(1+|(z-q v₀).im|))^k * ‖H.val (z-q v₀)‖ := by gcongr
      _ = (B+2)^k * ((1+|(z-q v₀).im|)^k * ‖H.val (z-q v₀)‖) := by rw [mul_pow, mul_assoc]
      _ ≤ M := mul_le_mul_of_nonneg_left (hv _) (by positivity)
  let t := Finset.univ.erase v₀
  have hrest : ∏ v ∈ t, ‖H.val (z-q v)‖ ≤ L^(Fintype.card ι) := by
    calc
      _ ≤ ∏ _v ∈ t, L := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hsmall _)
      _ ≤ L^(Fintype.card ι) := by rw [Finset.prod_const]; exact pow_le_pow_right₀ hL (Finset.card_le_univ _)
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), ← mul_assoc]
  exact mul_le_mul hbig hrest (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM

end

section

/-- The nodes have nonpositive half-integer real parts. In either outer line
all factors in the denominator have modulus at least one quarter. -/
private theorem lowCutoff_line_denominator {ι : Type*} [Fintype ι] {m : ℕ}
    {R : lowCluster_Box ι} {Z : ι → ℕ → ℂ} {radius δ : ℝ}
    (h : lowCluster_Fits R Z m radius δ) (hk : ∃ k : ℕ, R.center.re = -(k : ℝ)/2)
    (z : ℂ) (hz : z.re = -((m : ℝ)+1/4) ∨ z.re = (m : ℝ)+2) :
    (1/4 : ℝ)^(Fintype.card ι) ≤ ‖(lowCluster_polynomial R Z).eval (z-R.center)‖ := by
  obtain ⟨k, hk⟩ := hk
  have hkm : k ≤ 2*m := by
    have hh := h.level.1
    rw [hk] at hh
    have h' : (k : ℝ) < (2*m+1 : ℕ) := by push_cast; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  have dist : (1/4 : ℝ) ≤ |z.re - R.center.re| := by
    rcases hz with he | he
    · apply le_abs.mpr (Or.inr ?_)
      have h' : (k : ℝ) ≤ 2*m := by exact_mod_cast hkm
      linarith [hk]
    · exact (by linarith [h.level.2, Nat.cast_nonneg (α := ℝ) m] : (1/4:ℝ) ≤ z.re - R.center.re).trans (le_abs_self _)
  rw [lowCluster_polynomial, Polynomial.eval_prod, norm_prod]
  calc
    _ ≤ (1/4 : ℝ)^R.places.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_univ _)
    _ = ∏ _v ∈ R.places, (1/4 : ℝ) := by rw [Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
      intro v hv
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_sub_sub_cancel_right]
      exact (by simpa only [Complex.sub_re, h.same_level v hv] using dist :
        (1/4:ℝ) ≤ |(z-Z v (R.index v)).re|).trans (Complex.abs_re_le_norm _)

end

section

/-- For the scalar product model, moving from centred height to absolute height
costs at most the specified weight in the centre. The denominator is bounded
using the common half-level, independently of the positions of its nodes. -/
private theorem lowCutoff_model_lines {ι : Type*} [Fintype ι] (H : SchwartzBergman univ)
    (m N : ℕ) : ∃ A : ℝ≥0, ∀ {R : lowCluster_Box ι} {Z : ι → ℕ → ℂ} {radius δ : ℝ},
      radius ≤ 1 → lowCluster_Fits R Z m radius δ →
      (∃ k : ℕ, R.center.re = -(k : ℝ)/2) → ∀ l < R.places.card,
      boundaryBound m N (fun z ↦ (z-R.center)^l *
        (∏ v, H.val ((z-R.center) - lowCutoff_shift R Z v)) /
          (lowCluster_polynomial R Z).eval (z-R.center)) (A * (1+|R.center.im|)^N) := by
  let d := Fintype.card ι
  obtain ⟨C, hC⟩ := lowCutoff_product_decay (ι := ι) H (B := 2*(m:ℝ)+3) (by positivity) (N+d)
  let j : ℝ≥0 := (1/4)^d
  have hj : 0 < (j : ℝ) := by dsimp [j]; positivity
  refine ⟨C / j, ?_⟩
  intro R Z radius δ hr hfit hk l hl z hz
  let t := z - R.center
  let U := ∏ v, H.val (t - lowCutoff_shift R Z v)
  obtain ⟨v, hv⟩ := hfit.nonempty
  have hreal : |t.re| ≤ 2*(m:ℝ)+3 := by
    dsimp only [t, Complex.sub_re]
    rcases hz with h | h <;> apply abs_le.mpr <;> constructor <;>
      linarith [hfit.level.1,hfit.level.2,Nat.cast_nonneg (α := ℝ) m]
  have hub := hC (lowCutoff_shift _ _) v (fun u ↦
    ⟨(lowCutoff_shift_bound hfit u).1, (lowCutoff_shift_bound hfit u).2.trans (by linarith [hfit.b_le])⟩) t hreal
  have hden := lowCutoff_line_denominator hfit hk z hz
  have ht : 1 ≤ 1+‖t‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hw : 1+|z.im| ≤ (1+|R.center.im|)*(1+‖t‖) := by
    have hy : |z.im| ≤ |t.im| + |R.center.im| := by
      simpa only [t, Complex.sub_im, sub_add_cancel] using abs_add_le t.im R.center.im
    nlinarith only [hy, Complex.abs_im_le_norm t, mul_nonneg (abs_nonneg R.center.im) (norm_nonneg t)]
  have hd : l ≤ d := (Nat.le_of_lt hl).trans (Finset.card_le_univ _)
  have hpow : ‖t‖^l ≤ (1+‖t‖)^d :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖t‖ ≤ 1+‖t‖) l).trans (pow_le_pow_right₀ ht hd)
  rw [norm_div, norm_mul, norm_pow, ← mul_div_assoc]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  calc
    _ ≤ ((1+|R.center.im|)*(1+‖t‖))^N * ((1+‖t‖)^d * ‖U‖) := by gcongr
    _ = (1+|R.center.im|)^N * ((1+‖t‖)^(N+d) * ‖U‖) := by rw [mul_pow,pow_add]; ring
    _ ≤ (1+|R.center.im|)^N * C := mul_le_mul_of_nonneg_left hub (by positivity)
    _ = ((C / j : ℝ≥0) * (1+|R.center.im|)^N) * (j : ℝ) := by
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

end

section

/-- Read the global meromorphic model at the outer lines and in the punctured
germs used by the contour argument. -/
private theorem lowCutoff_model_germs (w : Ω) (g : ArchTest) {R : lowCluster_Box (InfinitePlace F)}
    (Z : InfinitePlace F → ℕ → ℂ) (U : ℂ → ℂ) (hU : Differentiable ℂ U) (l m N : ℕ) (C : ℝ)
    (hpos : ∀ s : ℂ, 0 < s.re → archMellinIntegral τ hτ w g s =
      (s-R.center)^l * U (s-R.center) / (lowCluster_polynomial R Z).eval (s-R.center))
    (hline : boundaryBound m N (fun s ↦ (s-R.center)^l * U (s-R.center) /
      (lowCluster_polynomial R Z).eval (s-R.center)) C)
    (hne : ∀ z : ℂ, z.re = -((m:ℝ)+1/4) ∨ z.re = (m:ℝ)+2 →
      (lowCluster_polynomial R Z).eval (z-R.center) ≠ 0) :
    boundaryBound m N (Glued(w,Mpair(w) g)) C ∧
    (∀ z ∉ R.places.image (fun v ↦ Z v (R.index v)), regularGerm (Glued(w,Mpair(w) g)) z) ∧
    ∀ z : ℂ, (fun s ↦ Glued(w,Mpair(w) g) (R.center+s)) =ᶠ[𝓝[≠] z]
      (fun s ↦ s^l * U s / (lowCluster_polynomial R Z).eval s) := by
  let Q := lowCluster_polynomial R Z
  let P (s : ℂ) := (s-R.center)^l * U (s-R.center)
  let G (s : ℂ) := P s / Q.eval (s-R.center)
  have hP (s : ℂ) : AnalyticAt ℂ P s :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul ((hU.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hQ (s : ℂ) : AnalyticAt ℂ (fun s ↦ Q.eval (s-R.center)) s :=
    (Q.differentiable.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have reg (z : ℂ) (h : Q.eval (z-R.center) ≠ 0) : AnalyticAt ℂ G z := (hP z).div (hQ z) h
  obtain ⟨he, hb⟩ := lowCutoff_continue τ hτ w g G
    (fun z ↦ (hP z).meromorphicAt.div (hQ z).meromorphicAt) hpos
  refine ⟨fun z hz ↦ (mul_le_mul_of_nonneg_left (hb z (reg z (hne z hz))) (by positivity)).trans
    (hline z hz), fun z hz ↦ ⟨G, reg z ?_, he z⟩, fun z ↦ ?_⟩
  · simp only [Q,lowCluster_polynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_sub_sub_cancel_right]
    exact Finset.prod_ne_zero_iff.mpr fun v hv ↦ sub_ne_zero.mpr fun h ↦
      hz (h.symm ▸ Finset.mem_image_of_mem _ hv)
  · have ht : Tendsto (fun s : ℂ ↦ R.center+s) (𝓝[≠] z) (𝓝[≠] (R.center+z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,
        (show ∀ᶠ s in 𝓝[≠] z, s ≠ z from self_mem_nhdsWithin).mono fun _ hs e ↦ hs (add_left_cancel e)⟩
    filter_upwards [ht.eventually (he _)] with s hs
    simpa only [G, P, Q, add_sub_cancel_left] using hs

end

section

/-- Paper: Theorem 6.1.1.1, p. 294. On one rectangle the product of normalized
cutoff monomials and annular twists has a holomorphic cleared transform `U`
bounded above and away from zero. Its centred Euler derivatives through the
required degree have polynomial cost and have poles only at the selected nodes. -/
private theorem lowCluster_cutoff_derivatives (p : Seminorm ℂ ArchTest)
    (r : ℕ) (D₀ : ℝ≥0) (hp : ∀ g, p g ≤ D₀ * lowCluster_schwartzSeminorm r g)
    (m : ℕ) (hm : 2*r+4 ≤ m) (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (N : ℕ) :
      ∃ radius > (0 : ℝ), radius ≤ 1 ∧ ∃ c > (0 : ℝ), ∃ (A : ℝ≥0) (D : ℕ),
      ∀ (w : Λ(V)) (δ : ℝ) (R : lowCluster_Box (InfinitePlace F)),
        let Z := lowCluster_node τ hτ w.val
        let Q := lowCluster_polynomial R Z
        lowCluster_Fits R Z m radius δ →
        ∃ (U : ℂ → ℂ) (g : ℕ → ArchTest),
          AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b, c ≤ ‖U z‖ ∧ ‖U z‖ ≤ A) ∧
          ∀ l < R.places.card,
            p (g l) ≤ A * wt(gen,w,D) ∧
            boundaryBound m N (Glued(w.val,Mpair(w.val) (g l))) (A * wt(gen,w,D)) ∧
            (∀ z ∉ R.places.image (fun v ↦ Z v (R.index v)),
              regularGerm (Glued(w.val,Mpair(w.val) (g l))) z) ∧
            ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
              (fun s ↦ Glued(w.val,Mpair(w.val) (g l)) (R.center + s)) =ᶠ[𝓝[≠] z]
                (fun s ↦ s^l * U s / Q.eval s) := by
  classical
  -- The cutoff estimates themselves hold for every strip index and seminorm order.
  refine lowCutoff_profile.elim fun b hex ↦ ?_
  refine hex.elim fun H hprofile ↦ ?_
  obtain ⟨hb,hk,hmass,h₀,hH⟩ := hprofile
  have hd : Differentiable ℂ H.val := fun s ↦
    (H.property.2.1.differentiableAt (by simp : Complex.re ⁻¹' (univ : Set ℝ) ∈ 𝓝 s))
  refine (lowCutoff_product_disk (ι := InfinitePlace F) H.val hd.continuous.continuousAt h₀).elim fun radius hrad ↦ ?_
  obtain ⟨hr,hr₁,hdisk⟩ := hrad
  refine (lowCutoff_test_seminorm τ hτ b hb hk r m V gen).elim fun P hex ↦ ?_
  refine hex.elim fun d htest ↦ ?_
  refine (lowCutoff_center_bound τ hτ V gen).elim fun B hheight ↦ ?_
  refine (lowCutoff_model_lines (ι := InfinitePlace F) H m N).elim fun C hline ↦ ?_
  let a : ℝ≥0 := 2 ^ Fintype.card (InfinitePlace F) + D₀ * P + C*B^N
  refine ⟨radius, hr, hr₁, (1/2 : ℝ) ^ Fintype.card (InfinitePlace F), by positivity, a, max d N, ?_⟩
  intro w δ R Z Q hfit
  obtain ⟨v,hv⟩ := hfit.nonempty
  let U (s : ℂ) := ∏ u, H.val (s-lowCutoff_shift R Z u)
  have hU : Differentiable ℂ U := Differentiable.fun_finsetProd fun u _ ↦
    hd.comp (differentiable_id.sub_const _)
  let t (l : ℕ) (hl : l < R.places.card) := htest w R hr₁ hfit v hv l hl
  let f (l : ℕ) (hl : l < R.places.card) := (t l hl).choose
  let g (l : ℕ) := if hl : l < R.places.card then f l hl else 0
  have hA : 2 ^ Fintype.card (InfinitePlace F) ≤ (a : ℝ) := by
    exact_mod_cast (show (2 : ℝ≥0) ^ Fintype.card (InfinitePlace F) ≤ a from
      (le_add_right le_rfl).trans (le_add_right le_rfl))
  refine ⟨U, g, fun s _ ↦ hU.analyticAt s, fun s hs ↦ ⟨(hdisk hfit s hs).1,
    (hdisk hfit s hs).2.trans hA⟩, ?_⟩
  intro l hl
  have hg := (t l hl).choose_spec
  rw [show g l = f l hl from dite_eq_left hl]
  let W := 1+(gen.wordLength w : ℝ)
  have hW : 1 ≤ W := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hP : (D₀ : ℝ)*P ≤ a := by exact_mod_cast (show D₀ * P ≤ a from (le_add_left le_rfl).trans (le_add_right le_rfl))
  have hC : (C : ℝ)*B^N ≤ a := by exact_mod_cast (show C * B^N ≤ a from le_add_left le_rfl)
  refine ⟨(hp _).trans ((mul_le_mul_of_nonneg_left hg.1 D₀.2).trans ?_), ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul hP (pow_le_pow_right₀ hW (le_max_left ..)) (pow_nonneg (zero_le_one.trans hW) _) a.2
  obtain ⟨k,t,_,y,hy⟩ := lowCluster_levels τ hτ w.val v
  have hlevel : ∃ k : ℕ, R.center.re = -(k:ℝ)/2 :=
    ⟨_, (hfit.same_level v hv).symm.trans (congrArg Complex.re (hy (R.index v)))⟩
  have hc := hheight w hr₁ hfit
  have hbudget : (C : ℝ)*(1+|R.center.im|)^N ≤ a*W^(max d N) := by
    calc
      _ ≤ C * (((B:ℝ)*W)^N) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) C.2
      _ = ((C : ℝ)*B^N)*W^N := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul hC (pow_le_pow_right₀ hW (le_max_right ..)) (pow_nonneg (zero_le_one.trans hW) _) a.2
  have hM := lowCutoff_model_germs τ hτ w.val (f l hl) Z U hU l m N _
    (lowCutoff_test_integral τ hτ b H.val hb hk hmass hH w.val R v l _ hg.2)
    (hline hr₁ hfit hlevel l hl)
    (fun z hz ↦ norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (lowCutoff_line_denominator hfit hlevel z hz)))
  exact ⟨fun z hz ↦ (hM.1 z hz).trans hbudget, hM.2.1, fun z _ ↦ hM.2.2 z⟩

end

section

/-- At an infinite place, twisting by the global norm multiplies the restriction at zero by the local norm power. -/
private theorem lowMult_restriction (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (z : ℂ) (g : w.Completionˣ) :
    sLocalInfiniteRestriction w (twist(χ,z)) g =
      sLocalInfiniteRestriction w (twist(χ,0)) g *
        ((((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) g : ℝ≥0) : ℝ) :
          ℂ) ^ z := by
  have hn := sLocalInfiniteRestriction_normTwist (S := S) w z g
  change (1 : ℂ) * _ = _ at hn
  rw [one_mul] at hn
  change (χ _ : ℂ) * _ = ((χ _ : ℂ) * _ ^ (0 : ℂ)) * _
  rw [Complex.cpow_zero, mul_one]
  exact congrArg₂ (· * ·) rfl hn

end

section

/-- Along a norm-twist chart, the Euler factor at a real place is a translate of the real
Gamma factor. -/
private theorem lowMult_real (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsReal) :
    let p := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (twist(χ,0)))).exists.choose
    ∀ z : ℂ, infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (twist(χ,z))) =
      Complex.Gammaℝ (z + (p.1 + (p.2.val : ℂ))) := by
  intro p z
  let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
  have hp := (realLocalEulerParameters w hw
    (sLocalInfiniteRestriction w (twist(χ,0)))).exists.choose_spec
  have hshape : ∀ x : ℝˣ, sLocalInfiniteRestriction w (twist(χ,z))
      (Units.map e.toMonoidHom x) =
        (‖(x : ℝ)‖ : ℂ) ^ (z + p.1) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ p.2.val := by
    intro x
    have hn : ‖(e (x : ℝ) : w.Completion)‖ = ‖(x : ℝ)‖ :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
        (map_zero e) (x : ℝ)
    have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
        (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
      simp [InfinitePlace.mult, hw, hn]
    rw [lowMult_restriction, hp x, hm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
    ring
  have hq := (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (twist(χ,z)))).unique
    (realLocalEulerParameters w hw (sLocalInfiniteRestriction w (twist(χ,z)))).exists.choose_spec
    (y₂ := (z + p.1, p.2)) hshape
  simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hq, add_assoc]

end

section

/-- Along a norm-twist chart, the Euler factor at a complex place is half a translate of the
complex Gamma factor. -/
private theorem lowMult_complex (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsComplex) :
    let p := (complexLocalEulerParameters w hw (sLocalInfiniteRestriction w (twist(χ,0)))).exists.choose
    ∀ z : ℂ, infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (twist(χ,z))) =
      Complex.Gammaℂ (z + (p.1 + (p.2.natAbs : ℂ) / 2)) / 2 := by
  intro p z
  let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
  have hp := (complexLocalEulerParameters w hw
    (sLocalInfiniteRestriction w (twist(χ,0)))).exists.choose_spec
  have hshape : ∀ x : ℂˣ, sLocalInfiniteRestriction w (twist(χ,z))
      (Units.map e.toMonoidHom x) =
        ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z + p.1) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ p.2 := by
    intro x
    have hn : ‖(e (x : ℂ) : w.Completion)‖ = ‖(x : ℂ)‖ :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).symm.isometry.norm_map_of_map_zero (map_zero e) (x : ℂ)
    have hm : (((Units.map nnNormHom.toMonoidHom ^ w.mult : w.Completionˣ →* ℝ≥0ˣ)
        (Units.map e.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℂ)‖ ^ 2 := by
      simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw, hn]
    rw [lowMult_restriction, hp x, hm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
        (pow_ne_zero _ (norm_ne_zero_iff.mpr x.ne_zero)))]
    ring
  have hq := (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (twist(χ,z)))).unique
    (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (twist(χ,z)))).exists.choose_spec
    (y₂ := (z + p.1, p.2)) hshape
  simp only [infiniteLocalEulerFactor, InfinitePlace.not_isReal_iff_isComplex.mpr hw,
    ↓reduceDIte, hq, add_assoc]

end

section

/-- The local numerator is meromorphic and analytic away from its own progression. -/
private theorem lowMult_numerator (w : Ω) (v : InfinitePlace F) (z : ℂ) :
    let E := fun s ↦ infiniteLocalEulerFactor v (sLocalInfiniteRestriction v (twist(liftχ(w),s)))
    MeromorphicAt E z ∧ ((∀ j, lowCluster_node τ hτ w v j ≠ z) → AnalyticAt ℂ E z) := by
  classical
  intro E
  suffices h : AnalyticAt ℂ (fun s ↦ (E s)⁻¹) z ∧
      ((∀ j, lowCluster_node τ hτ w v j ≠ z) → E z ≠ 0) by
    have he : (fun s ↦ ((E s)⁻¹)⁻¹) = E := funext fun _ ↦ inv_inv _
    exact ⟨he ▸ h.1.meromorphicAt.inv, fun haway ↦ he ▸ h.1.inv (inv_ne_zero (h.2 haway))⟩
  let c := sLocalInfiniteRestriction v (twist(liftχ(w),0))
  by_cases hv : v.IsReal
  · let p := (realLocalEulerParameters v hv c).exists.choose
    have he : E = fun s ↦ Complex.Gammaℝ (s + (p.1 + (p.2.val : ℂ))) :=
      funext (lowMult_real liftχ(w) v hv)
    rw [he]
    refine ⟨(Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)).analyticAt z, ?_⟩
    intro haway hz
    obtain ⟨j,hj⟩ := Complex.Gammaℝ_eq_zero_iff.mp hz
    apply haway j
    rw [lowCluster_node, dite_eq_left hv]
    change -p.1 - (p.2.val : ℂ) - 2*j = z
    linear_combination -hj
  · let hc := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let p := (complexLocalEulerParameters v hc c).exists.choose
    have he : E = fun s ↦ Complex.Gammaℂ (s + (p.1 + (p.2.natAbs : ℂ)/2)) / 2 :=
      funext (lowMult_complex liftχ(w) v hc)
    rw [he]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    refine ⟨((Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)).const_mul 2).analyticAt z, ?_⟩
    intro haway
    apply mul_ne_zero _ (inv_ne_zero two_ne_zero)
    rw [Complex.Gammaℂ_def]
    have hπ : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    apply mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)))
    apply Complex.Gamma_ne_zero
    intro j hj
    apply haway j
    rw [lowCluster_node, dite_eq_right hv]
    change -p.1 - (p.2.natAbs : ℂ)/2 - j = z
    linear_combination -hj

end

section

/-- Finite Euler factors cancel as germs, including at their exceptional values. -/
private theorem lowMult_factor (w : Ω) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ᶠ z in codiscrete ℂ,
      finiteChartDenominator τ hτ w z * ρ(w,z) =
        A z * ∏ v, infiniteLocalEulerFactor v (sLocalInfiniteRestriction v (twist(liftχ(w),z))) := by
  let χ := liftχ(w)
  let A := fun z ↦ sLocalEpsilonFactor (twist(χ,z)) * (sLocalHeckeL (twist(χ⁻¹,1-z)))⁻¹
  refine ⟨A, ?_, ?_⟩
  · intro z
    exact ((sLocalEpsilonFactor_entire χ z trivial).differentiableAt).mul
      (((sLocalHeckeL_inv_differentiable χ⁻¹).comp ((differentiable_const _).sub differentiable_id)) z)
  · filter_upwards [sLocalRhoFactor_eq_epsilon_mul χ, sLocalRhoFactor_mul_dual χ] with z hz hpair
    have hρ := left_ne_zero_of_mul (hpair.trans_ne
      ((Group.isUnit (QuotientGroup.mk (-1 : (SAdeleRing F S)ˣ) : Jₛ)).map (twist(χ,z))).ne_zero)
    have hn : sLocalHeckeL (twist(χ,z)) ≠ 0 := fun h ↦ hρ (hz.trans (by rw [h, zero_div, mul_zero]))
    change finiteChartDenominator τ hτ w z * sLocalRhoFactor (twist(χ,z)) = _
    rw [hz, dual_sLocal_chart]
    let B := ∏ v : S, finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (twist(χ,z)))
    have hB : B ≠ 0 := right_ne_zero_of_mul hn
    have hD : finiteChartDenominator τ hτ w z = B⁻¹ := by
      simp only [finiteChartDenominator, B, Finset.prod_inv_distrib, χ]
    rw [hD]
    dsimp only [A, sLocalHeckeL, div_eq_mul_inv]
    change B⁻¹ * (_ * ((_ * B) * _)) = _
    field_simp [hB]
    rfl

end

section

/-- The entire prefactor times the product of the local numerators is an analytic
representative away from the labelled nodes. -/
private theorem lowMult_model (w : Ω) :
    let M := fun s ↦ finiteChartDenominator τ hτ w s * ρ(w,s)
    ∃ H : ℂ → ℂ, (∀ z, (∀ v j, lowCluster_node τ hτ w v j ≠ z) → AnalyticAt ℂ H z) ∧
      ∀ z, M =ᶠ[𝓝[≠] z] H := by
  intro M
  obtain ⟨A,hA,he⟩ := lowMult_factor τ hτ w
  refine ⟨_, fun z hn ↦ (hA.analyticAt z).mul (Finset.univ.analyticAt_fun_prod
    fun v _ ↦ (lowMult_numerator τ hτ w v z).2 (hn v)), fun z ↦ nhdsNE_le_codiscrete z he⟩

end

section

/-- The order of the multiplier is bounded below by minus the number of places
supplying a pole. The simple-pole count is Proposition 4.3.4.5(2). -/
private theorem lowMult_order (w : Ω) (z : ℂ) (T : Finset (InfinitePlace F))
    (hT : ∀ v j, lowCluster_node τ hτ w v j = z → v ∈ T) :
    let M := fun s ↦ finiteChartDenominator τ hτ w s * ρ(w,s)
    ((-(T.card : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt M z := by
  classical
  intro M
  let χ := liftχ(w)
  let E := fun (v : InfinitePlace F) s ↦ infiniteLocalEulerFactor v (sLocalInfiniteRestriction v (twist(χ,s)))
  obtain ⟨A,hA,he⟩ := lowMult_factor τ hτ w
  have hv (v) : MeromorphicAt (E v) z := (lowMult_numerator τ hτ w v z).1
  have hprod := MeromorphicAt.fun_prod (s := Finset.univ) fun v _ ↦ hv v
  have he' : M =ᶠ[𝓝[≠] z] (A * fun s ↦ ∏ v, E v s) := nhdsNE_le_codiscrete z he
  have hcard : sLocalArchimedeanPoleMultiplicity χ z ≤ T.card := by
    apply Finset.card_le_card
    intro v hv'
    have hneg : meromorphicOrderAt (E v) z < 0 := (Finset.mem_filter.mp hv').2
    by_contra h
    exact hneg.not_ge ((lowMult_numerator τ hτ w v z).2
      (fun j hj ↦ h (hT v j hj))).meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr he', meromorphicOrderAt_mul (hA.analyticAt z).meromorphicAt hprod,
    meromorphicOrderAt_fun_prod fun v _ ↦ hv v]
  calc
    _ ≤ ((-(sLocalArchimedeanPoleMultiplicity χ z : ℤ) : ℤ) : WithTop ℤ) := by
      exact_mod_cast neg_le_neg (Int.ofNat_le.mpr hcard)
    _ = ∑ v, min 0 (meromorphicOrderAt (E v) z) := sLocalArchimedeanPoleMultiplicity_eq_sum χ z
    _ ≤ ∑ v, meromorphicOrderAt (E v) z := Finset.sum_le_sum fun _ _ ↦ min_le_right ..
    _ ≤ _ := le_add_of_nonneg_left (hA.analyticAt z).meromorphicOrderAt_nonneg

end

section

/-- The order of the clearing polynomial counts the place labels above the point. -/
private theorem lowMult_linearOrder {ι : Type*} (T : Finset ι) (p : ι → ℂ) (z : ℂ) :
    meromorphicOrderAt (fun s ↦ ∏ v ∈ T, (s - p v)) z =
      ((T.filter (fun v ↦ p v = z)).card : WithTop ℤ) := by
  classical
  rw [meromorphicOrderAt_fun_prod fun v _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt]
  have h (v : ι) : meromorphicOrderAt (fun s ↦ s - p v) z = if p v = z then 1 else 0 := by
    split_ifs with hv
    · rw [hv, meromorphicOrderAt_id_sub_const]
    · exact (analyticAt_id.sub analyticAt_const).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (sub_ne_zero.mpr (Ne.symm hv))
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_one]

end

section

/-- Fill the removable values of the product in absolute coordinates, then
translate it to the rectangle. The filter counts all places over a common node. -/
private theorem lowMult_rectangle (w : Ω) (R : lowCluster_Box (InfinitePlace F))
    {m : ℕ} {radius δ : ℝ} (hδ : 0 < δ)
    (hfit : lowCluster_Fits R (lowCluster_node τ hτ w) m radius δ) :
    let Z := lowCluster_node τ hτ w
    let Q := lowCluster_polynomial R Z
    let M := fun z ↦ finiteChartDenominator τ hτ w z * ρ(w,z)
    ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
      (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, Q.eval z ≠ 0) ∧
      ∀ z, (fun s ↦ M (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ U s / Q.eval s) := by
  classical
  intro Z Q M
  let p := fun v ↦ Z v (R.index v)
  let P := fun s ↦ ∏ v ∈ R.places, (s - p v)
  have hP (s : ℂ) : AnalyticAt ℂ P s := R.places.analyticAt_fun_prod fun _ _ ↦ analyticAt_id.sub analyticAt_const
  have hM (s : ℂ) : MeromorphicAt M s := ((finiteChartDenominator_entire τ hτ w).analyticAt s).meromorphicAt.mul
    (sLocalRhoFactor_meromorphic liftχ(w) s)
  have hm : MeromorphicOn (P*M) univ := fun z _ ↦ (hP z).meromorphicAt.mul (hM z)
  let f := toMeromorphicNFOn (P*M) univ
  have hnf (z : ℂ) : MeromorphicNFAt f z := meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
  have he (z : ℂ) : f =ᶠ[𝓝[≠] z] P*M := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hq (s : ℂ) : Q.eval s = P (R.center+s) := by
    simp only [Q, lowCluster_polynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, P, p]
    exact Finset.prod_congr rfl fun v _ ↦ by ring
  refine ⟨fun s ↦ f (R.center+s), ?_, ?_, ?_⟩
  · intro s hs
    let z := R.center+s
    have hz : z-R.center ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b := by simpa [z] using hs
    let T := R.places.filter fun v ↦ p v = z
    have hT (v j) (hv : Z v j = z) : v ∈ T := by
      obtain ⟨hsel, rfl⟩ := hfit.exhaustive v j (show Z v j-R.center ∈ _ from hv ▸ hz)
      exact Finset.mem_filter.mpr ⟨hsel,hv⟩
    have h := lowMult_order τ hτ w z T hT
    have hn : 0 ≤ meromorphicOrderAt f z := by
      rw [meromorphicOrderAt_congr (he z), meromorphicOrderAt_mul (hP z).meromorphicAt (hM z),
        lowMult_linearOrder]
      have hh := add_le_add_right h ((T.card : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero] at hh
      exact hh
    exact ((hnf z).meromorphicOrderAt_nonneg_iff_analyticAt.mp hn).comp
      (f := fun s : ℂ ↦ R.center+s) (analyticAt_const.add analyticAt_id)
  · intro s hs
    rw [hq]
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact sub_ne_zero.mpr fun h ↦ by
      have hd := hfit.distance s hs v (R.index v)
      rw [show R.center+s = Z v (R.index v) from h, sub_self, norm_zero] at hd
      exact hδ.not_ge hd
  · intro z
    have ht : Tendsto (fun s : ℂ ↦ R.center+s) (𝓝[≠] z) (𝓝[≠] (R.center+z)) := by
      rw [Filter.Tendsto, map_add_left_nhdsNE]
    have hne : ∀ᶠ s in 𝓝[≠] (R.center+z), P s ≠ 0 := by
      have hv (v : InfinitePlace F) : ∀ᶠ s in 𝓝[≠] (R.center+z), s ≠ p v :=
        nhdsNE_le_cofinite _ (eventually_cofinite_ne _)
      filter_upwards [(eventually_all_finset R.places).mpr fun v _ ↦ hv v] with s hs
      exact Finset.prod_ne_zero_iff.mpr fun v h ↦ sub_ne_zero.mpr (hs v h)
    filter_upwards [ht.eventually (he _), ht.eventually hne] with s h hs
    rw [hq, h, Pi.mul_apply, mul_div_cancel_left₀ _ hs]

end

section

/-- In any interval of a fixed length one can choose a radius separated uniformly
from a fixed number of forbidden radii. -/
private theorem lowMult_gap {ι : Type*} (s : Finset ι) (r : ℝ) (hr : 0 < r) :
    ∃ e > (0 : ℝ), ∀ (b : ι → ℝ) (c : ℝ), ∃ x ∈ Icc (c-r) (c+r),
      ∀ i ∈ s, e ≤ |x - b i| := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨r,hr,fun _ c ↦ ⟨c,⟨by linarith,by linarith⟩,by simp⟩⟩
  | insert i s his ih =>
    obtain ⟨e,he,h⟩ := ih (r/4) (by positivity)
    refine ⟨min e (r/4), lt_min he (by positivity), fun b c ↦ ?_⟩
    let c' := if b i ≤ c then c+r/2 else c-r/2
    obtain ⟨x,⟨hx₁,hx₂⟩,hx⟩ := h b c'
    have hx' : x ∈ Icc (c-r) (c+r) := by
      dsimp only [c'] at hx₁ hx₂
      split_ifs at hx₁ hx₂ <;> constructor <;> linarith
    refine ⟨x,hx',fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply (min_le_right ..).trans
      rw [le_abs]
      dsimp only [c'] at hx₁ hx₂
      split_ifs at hx₁ hx₂ with h
      · left; linarith
      · right; linarith
    · exact (min_le_left ..).trans (hx j hj)

end

section

/-- Choose a small circle around the evaluation point missing all progressions
from the off-pole estimate. Only finitely many indices can meet the strip. -/
private theorem lowMult_circle {ι : Type*} [Fintype ι] (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hr' : r ≤ 1/8) :
    ∃ e > (0 : ℝ), ∀ (x : ℂ) (t : ι → ℂ) (k step : ι → ℝ),
      -(m : ℝ)-1 ≤ x.re → (∀ v, (t v).re = 0) → (∀ v, 0 ≤ k v) →
      (∀ v, 1 ≤ step v) → ∃ a ∈ Icc r (3*r), ∀ y : ℂ, dist y x = a →
        ∀ v (j : ℕ), e ≤ ‖y+t v+(k v:ℂ)+(step v:ℂ)*j‖ := by
  classical
  let T := (Finset.univ : Finset ι) ×ˢ Finset.range (m+4)
  obtain ⟨e,he,hgap⟩ := lowMult_gap T r hr
  refine ⟨min e 1, lt_min he one_pos, fun x t k step hx ht hk hs ↦ ?_⟩
  let node (v : ι) (j : ℕ) := -(t v) - (k v : ℂ) - (step v : ℂ)*j
  obtain ⟨a,⟨ha₁,ha₂⟩,ha⟩ := hgap (fun q ↦ dist x (node q.1 q.2)) (2*r)
  refine ⟨a,⟨by linarith,by linarith⟩,fun y hy v j ↦ ?_⟩
  have heq : y+t v+(k v:ℂ)+(step v:ℂ)*j = y-node v j := by dsimp [node]; ring
  rw [heq, ← dist_eq_norm]
  by_cases hj : j < m+4
  · have hdist := abs_dist_sub_le y (node v j) x
    rw [hy, dist_comm (node v j) x] at hdist
    exact (min_le_left ..).trans ((ha (v,j) (Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩)).trans hdist)
  · have hj' : (m : ℝ)+4 ≤ j := by exact_mod_cast Nat.le_of_not_gt hj
    have hxy := Complex.abs_re_le_norm (y-x)
    rw [← dist_eq_norm,hy,Complex.sub_re,abs_le] at hxy
    apply (min_le_right ..).trans
    rw [dist_eq_norm]
    apply le_trans _ (Complex.re_le_norm (y-node v j))
    dsimp only [node]
    simp only [Complex.sub_re, Complex.neg_re, ht, neg_zero, Complex.ofReal_re,
      Complex.mul_re, Complex.natCast_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hxy.1, hk v, mul_le_mul_of_nonneg_right (hs v) (Nat.cast_nonneg (α := ℝ) j)]

end

section

/-- The estimate for the pointwise multiplier also bounds its continuous
representative wherever an auxiliary circle stays away from its candidates. -/
private theorem lowMult_circle_bound {ι : Type*} (t : ι → ℂ) (k step : ι → ℝ)
    {M H : ℂ → ℂ} {x : ℂ} {r e B : ℝ} (hr : 0 < r) (hr' : r ≤ 3/8) (he : 0 < e)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall x r))
    (heq : ∀ y, M =ᶠ[𝓝[≠] y] H)
    (hc : ∀ y : ℂ, dist y x = r → ∀ v (j : ℕ), e ≤ ‖y+t v+(k v:ℂ)+(step v:ℂ)*j‖)
    (hb : ∀ z : ℂ, dist z x ≤ 1/2 → (∀ v (j : ℕ), e/2 ≤ ‖z+t v+(k v:ℂ)+(step v:ℂ)*j‖) →
      ‖M z‖ ≤ B) : ‖H x‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hH.differentiableOn.diffContOnCl_ball (Subset.rfl)) ?_ (subset_closure (Metric.mem_ball_self hr))
  intro y hy
  have hxy : dist y x = r := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hy)
  have hyH := (hH y (Metric.mem_closedBall.mpr hxy.le)).continuousAt.norm
  refine le_of_tendsto (hyH.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y (lt_min (half_pos he) (by norm_num : (0:ℝ)<1/8))),
    heq y] with z hz heq'
  rw [← heq']
  have hd := lt_min_iff.mp (Metric.mem_ball.mp hz)
  apply hb z (by linarith [dist_triangle z y x, hd.2])
  intro v j
  have hn := norm_sub_norm_le (y+t v+(k v:ℂ)+(step v:ℂ)*j) (z+t v+(k v:ℂ)+(step v:ℂ)*j)
  simp only [add_sub_add_right_eq_sub] at hn
  rw [← dist_eq_norm, dist_comm] at hn
  linarith [hc y hxy v j, hd.1]

end

section

/-- Apply the strip estimate on a circle inside the pole-free disk about a boundary
point. This permits using its existential progressions without identifying them
with the place-labelled nodes used for clearing. -/
private theorem lowMult_boundary {W ι : Type*} [Fintype ι] (len : W → ℕ)
    (M : W → ℂ → ℂ) (Z : W → ι → ℕ → ℂ) (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (t : ι → W → ℂ) (k : ι → W → ℝ) (step : ι → ℝ)
    (ht : ∀ v w, (t v w).re = 0) (hk : ∀ v w, 0 ≤ k v w) (hs : ∀ v, 1 ≤ step v)
    (hm : ∀ e > (0:ℝ), ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ w (z : ℂ), z.re ∈ Icc (-(m:ℝ)-2) (3/4) →
      (∀ v (j : ℕ), e ≤ ‖z+t v w+(k v w:ℂ)+(step v:ℂ)*j‖) →
      ‖M w z‖ ≤ C*(1+(len w:ℝ)+|z.im|)^d) :
    ∃ (C : ℝ≥0) (d : ℕ), ∀ w (x : ℂ) (H : ℂ → ℂ),
      x.re ∈ Icc (-(m:ℝ)-1) (1/4) → (∀ v j, δ ≤ ‖x-Z w v j‖) →
      (∀ z, (∀ v j, Z w v j ≠ z) → AnalyticAt ℂ H z) →
      (∀ z, M w =ᶠ[𝓝[≠] z] H) →
      ‖H x‖ ≤ C*((1+(len w:ℝ))*(1+|x.im|))^d := by
  let r := min (δ/4) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr' : r ≤ 1/8 := min_le_right ..
  have hrδ : r ≤ δ/4 := min_le_left ..
  obtain ⟨e,he,hcircle⟩ := lowMult_circle (ι := ι) m r hr hr'
  obtain ⟨C,d,hC,hb⟩ := hm (e/2) (half_pos he)
  refine ⟨⟨C*2^d, by positivity⟩,d,fun w x H hx hd hH heq ↦ ?_⟩
  obtain ⟨a,ha,hcirc⟩ := hcircle x (fun v ↦ t v w) (fun v ↦ k v w) step hx.1
    (fun v ↦ ht v w) (fun v ↦ hk v w) hs
  refine lowMult_circle_bound (fun v ↦ t v w) (fun v ↦ k v w) step (M := M w)
    (hr.trans_le ha.1) (by linarith [ha.2]) he ?_ heq hcirc ?_
  · intro z hz
    have hz' := Metric.mem_closedBall.mp hz
    apply hH z
    intro v j hn
    have hdist := hd v j
    rw [hn, ← dist_eq_norm, dist_comm] at hdist
    linarith [ha.2]
  · intro z hz hnodes
    have hzr := Complex.abs_re_le_norm (z-x)
    have hzi := Complex.abs_im_le_norm (z-x)
    rw [← dist_eq_norm, Complex.sub_re, abs_le] at hzr
    rw [← dist_eq_norm, Complex.sub_im] at hzi
    have hstrip : z.re ∈ Icc (-(m:ℝ)-2) (3/4) := ⟨by linarith [hx.1,hzr.1],by linarith [hx.2,hzr.2]⟩
    refine (hb w z hstrip hnodes).trans ?_
    change _ ≤ (C*2^d)*_
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) _ _) hC
    have htri := abs_sub_abs_le_abs_sub z.im x.im
    nlinarith [Nat.cast_nonneg (α := ℝ) (len w), abs_nonneg x.im,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (len w)) (abs_nonneg x.im)]

end

section

/-- Identify the boundary values by continuity of both representatives. -/
private theorem lowMult_edge {ι : Type*} (R : lowCluster_Box ι) (Z : ι → ℕ → ℂ)
    (m : ℕ) (radius δ : ℝ) (hr : radius ≤ 1) (hδ : 0 < δ)
    (hfit : lowCluster_Fits R Z m radius δ) (M H U : ℂ → ℂ) (B : ℂ → ℝ)
    (hH : ∀ z, (∀ v j, Z v j ≠ z) → AnalyticAt ℂ H z) (he : ∀ z, M =ᶠ[𝓝[≠] z] H)
    (hb : ∀ x : ℂ, x.re ∈ Icc (-(m:ℝ)-1) (1/4) → (∀ v j, δ ≤ ‖x-Z v j‖) → ‖H x‖ ≤ B x)
    (Q : Polynomial ℂ) (hU : AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b))
    (hQ : ∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, Q.eval z ≠ 0)
    (hrep : ∀ z, (fun s ↦ M (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ U s / Q.eval s))
    (z : ℂ) (hz : z ∈ rectBoundary (-R.a) R.a (-R.b) R.b) : ‖U z / Q.eval z‖ ≤ B (R.center+z) := by
  let x := R.center+z
  have hcl := rect_boundary_mem_closed (by linarith [hfit.a_pos]) (by linarith [hfit.b_pos]) hz
  have hx : x.re ∈ Icc (-(m:ℝ)-1) (1/4) := by
    have hzr : z.re ∈ Icc (-R.a) R.a := hcl.1
    change R.center.re+z.re ∈ _
    constructor <;> linarith [hzr.1,hzr.2,hfit.a_le,hfit.level.1,hfit.level.2]
  have hd := hfit.distance z hz
  have haway (v j) : Z v j ≠ x := by
    intro hn
    have hh := hd v j
    rw [show Z v j = R.center+z from hn, sub_self, norm_zero] at hh
    exact hδ.not_ge hh
  have hcont := ((hH x haway).comp (f := fun s : ℂ ↦ R.center+s)
    (analyticAt_const.add analyticAt_id)).continuousAt
  have hc := (hU z hcl).continuousAt.div Q.continuous.continuousAt (hQ z hz)
  have ht : Tendsto (fun s : ℂ ↦ R.center+s) (𝓝[≠] z) (𝓝[≠] x) := by
    rw [Filter.Tendsto, map_add_left_nhdsNE]
  have eqv : U z / Q.eval z = H x :=
    tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt hcont.continuousWithinAt
      ((hrep z).symm.trans (ht.eventually (he x)))
  rw [eqv]
  exact hb x hx hd

end

section

/-- Paper: Theorem 6.1.1.1, pp. 293–294. Each local numerator has at most its
single simple pole at a selected node. Clearing one factor per place gives a
holomorphic representative of the finite-cleared multiplier on the rectangle.
The estimate on its boundary is uniform over the character level. -/
private theorem lowCluster_cleared_multiplier (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (m : ℕ) (radius δ : ℝ)
    (hr : radius ≤ 1) (hδ : 0 < δ) :
    ∃ (C : ℝ≥0) (d : ℕ), ∀ w : Λ(V),
      let Z := lowCluster_node τ hτ w.val
      let M := fun z ↦ finiteChartDenominator τ hτ w.val z * ρ(w.val,z)
      (∀ z : ℂ, z.re < 1 → (∀ v j, Z v j ≠ z) → regularGerm M z) ∧
      ∀ R : lowCluster_Box (InfinitePlace F), lowCluster_Fits R Z m radius δ →
        let Q := lowCluster_polynomial R Z
        ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖U z / Q.eval z‖ ≤
            C * ((1 + (gen.wordLength w : ℝ)) * (1 + |(R.center+z).im|))^d) ∧
          ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
            (fun s ↦ M (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ U s / Q.eval s) := by
  let M := fun (w : Λ(V)) s ↦ finiteChartDenominator τ hτ w.val s * ρ(w.val,s)
  let Z := fun (w : Λ(V)) ↦ lowCluster_node τ hτ w.val
  obtain ⟨t,k,step,ht,hk,_,hs,hm⟩ := relative_multiplier_estimate τ hτ V gen
  have hstep (v) : 1 ≤ step v := (hs v).elim (fun h ↦ by rw [h]; norm_num) (fun h ↦ h.ge)
  refine (lowMult_boundary gen.wordLength M Z m δ hδ t k step ht hk hstep
    (hm (-(m:ℝ)-2) (3/4))).elim fun C h ↦ ?_
  refine h.elim fun d hb ↦ ⟨C,d,fun w ↦ ?_⟩
  refine (lowMult_model τ hτ w.val).elim fun H hH ↦ ?_
  refine ⟨fun z _ hz ↦ ⟨H, hH.1 z hz, hH.2 z⟩, fun R hfit ↦ ?_⟩
  refine (lowMult_rectangle τ hτ w.val R hδ hfit).elim fun U hU ↦ ?_
  let B := fun s : ℂ ↦ (C : ℝ)*((1+(gen.wordLength w:ℝ))*(1+|s.im|))^d
  exact ⟨U, hU.1, lowMult_edge R (Z w) m radius δ hr hδ hfit (M w) H U B hH.1 hH.2
    (fun x hx hd ↦ hb w x H hx hd hH.1 hH.2) _ hU.1 hU.2.1 hU.2.2, fun z _ ↦ hU.2.2 z⟩

end

section

/-- In the left chart the matching equation identifies the two expressions
for the glued datum throughout their overlap. -/
private theorem lowCluster_left_eq (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) (s : ℂ) (hs : s.re < 1) :
    Glued(w,a) s = (finiteChartDenominator τ hτ w s * ρ(w,s)) * a.2.val s := by
  by_cases h : 0 < s.re
  · rw [gluedArchData, ite_eq_left h, (mem_sLocalZetaMatching liftχ(w) a).mp ha
      (show s.re ∈ I₀ from ⟨h,hs⟩), mul_assoc]
  · exact ite_eq_right h

end

section

/-- Regularity away from a numerator candidate passes from the multiplier
to a matching datum by its positive or its reflected chart. -/
private theorem lowCluster_regular_datum (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) (z : ℂ)
    (hm : z.re < 1 → regularGerm (fun s ↦ finiteChartDenominator τ hτ w s * ρ(w,s)) z) :
    regularGerm (Glued(w,a)) z := by
  by_cases hz : 0 < z.re
  · refine ⟨_,((finiteChartDenominator_entire τ hτ w).analyticAt z).mul
      (a.1.property.2.1.analyticOnNhd (isOpen_Ioi.preimage Complex.continuous_re) z hz),?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hz)] with s hs
    exact ite_eq_left hs
  · have hz' := (le_of_not_gt hz).trans_lt zero_lt_one
    obtain ⟨u,hu,he⟩ := hm hz'
    refine ⟨fun s ↦ u s * a.2.val s,hu.mul
      (a.2.property.2.1.analyticOnNhd (isOpen_Iio.preimage Complex.continuous_re) z hz'),?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage Complex.continuous_re).mem_nhds hz'),he] with s hs he'
    exact (lowCluster_left_eq τ hτ w a ha s hs).trans (congrArg (· * a.2.val s) he')

end

section

/-- Multiply the cleared numerator by the analytic left coordinate. Its strip
weights absorb the multiplier's growth in both the height and word length. -/
private theorem lowCluster_chart_product {ι : Type*} (R : lowCluster_Box ι) (Z : ι → ℕ → ℂ)
    (m k d : ℕ) (radius δ W C P : ℝ) (hr : radius ≤ 1) (hw : 1 ≤ W) (hC : 0 ≤ C)
    (hfit : lowCluster_Fits R Z m radius δ) (f M v U : ℂ → ℂ) (Q : Polynomial ℂ)
    (hleft : ∀ s : ℂ, s.re < 1 → f s = M s * v s)
    (hhol : ∀ s : ℂ, s.re < 1 → AnalyticAt ℂ v s)
    (hp : ∀ s : ℂ, s.re ∈ Icc (-(m:ℝ)-1) (1/2) → W^(k+d)*(1+|s.im|)^d*‖v s‖ ≤ P)
    (hU : AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b))
    (hb : ∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖U z / Q.eval z‖ ≤ C*(W*(1+|(R.center+z).im|))^d)
    (he : ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
      (fun s ↦ M (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ U s / Q.eval s)) :
    ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
      (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖T z / Q.eval z‖ ≤ C*P/W^k) ∧
      ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
        (fun s ↦ f (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ T s / Q.eval s) := by
  have hs (z : ℂ) (hz : z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) :
      (R.center+z).re ∈ Icc (-(m:ℝ)-1) (1/2) := by
    change _ ≤ R.center.re + z.re ∧ R.center.re + z.re ≤ _
    constructor <;> linarith only [hfit.level.1,hfit.level.2,hfit.a_le,hr,hz.1.1,hz.1.2]
  have hzlt (z) (hz : z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) :
      (R.center+z).re < 1 := (hs z hz).2.trans_lt (by norm_num)
  refine ⟨fun s ↦ U s * v (R.center+s), fun z hz ↦ (hU z hz).mul
    ((hhol _ (hzlt z hz)).comp (f := fun s ↦ R.center+s) (analyticAt_const.add analyticAt_id)), ?_, ?_⟩
  · intro z hz
    have hP := hp _ (hs z (rect_boundary_mem_closed (neg_le_self hfit.a_pos.le) (neg_le_self hfit.b_pos.le) hz))
    have h := lowCluster_weighted_multiplier (a := v (R.center+z)) (Q := P) (j := k) (N := 0) hw
      (le_add_of_nonneg_right (abs_nonneg (R.center+z).im)) hC (hb z hz)
      (by simpa only [Nat.zero_add] using hP)
    simpa only [div_mul_eq_mul_div, pow_zero, one_mul] using h
  · intro z hz
    have hz' := hzlt z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    have hev : ∀ᶠ s : ℂ in 𝓝[≠] z, (R.center+s).re < 1 :=
      nhdsWithin_le_nhds ((isOpen_Iio.preimage
        (Complex.continuous_re.comp (continuous_const.add continuous_id))).mem_nhds hz')
    filter_upwards [hev,he z hz] with s hs he'
    rw [hleft _ hs, he', div_mul_eq_mul_div]


end

section

/-- Pull a scaled seminorm back along the second projection. -/
private theorem lowCluster_scaled_snd {X Y : Type*} [AddGroup X] [SMul ℂ X] [TopologicalSpace X]
    [AddGroup Y] [SMul ℂ Y] [TopologicalSpace Y] (P : Seminorm ℂ Y) (hp : Continuous P)
    (c : ℝ≥0) : ∃ L : Seminorm ℂ (X × Y), Continuous L ∧ ∀ x, L x = c * P x.2 := by
  let snd : Seminorm ℂ (X × Y) :=
    { toFun := fun x ↦ P x.2
      map_zero' := map_zero P
      add_le' := fun x y ↦ map_add_le_add P x.2 y.2
      neg' := fun x ↦ map_neg_eq_map P x.2
      smul' := fun t x ↦ map_smul_eq_mul P t x.2 }
  have hs : Continuous snd := hp.comp continuous_snd
  exact ⟨c • snd,hs.const_smul c,fun _ ↦ rfl⟩

end

section

/-- Lift a scaled left-chart estimate to the common level. -/
private theorem lowCluster_left_seminorm (V : OpenSubgroup finiteUnits)
    (P : Seminorm ℂ (sLocalRelativeChartLevel (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio))
    (hP : Continuous P) (C : ℝ≥0) :
    ∃ L : Seminorm ℂ (stage(V)), Continuous L ∧ ∀ x, L x = C * P x.2 :=
  lowCluster_scaled_snd (X := sLocalRelativeChartLevel (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi) P hP C

end

section

/-- At one character the holomorphic representative of the matching datum
is the cleared multiplier times the analytic left coordinate. -/
private theorem lowCluster_datum_at (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) (m k d : ℕ) (radius δ W C P B : ℝ)
    (hr : radius ≤ 1) (hw : 1 ≤ W) (hc : 0 ≤ C) (hB : C*P = B)
    (hp : ∀ z : ℂ, z.re ∈ Icc (-(m:ℝ)-1) (1/2) → W^(k+d)*(1+|z.im|)^d*‖a.2.val z‖ ≤ P)
    (hm :
      let Z := lowCluster_node τ hτ w
      let M := fun z ↦ finiteChartDenominator τ hτ w z * ρ(w,z)
      (∀ z : ℂ, z.re < 1 → (∀ v j, Z v j ≠ z) → regularGerm M z) ∧
      ∀ R : lowCluster_Box (InfinitePlace F), lowCluster_Fits R Z m radius δ →
        let Q := lowCluster_polynomial R Z
        ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖U z / Q.eval z‖ ≤
            C * (W * (1 + |(R.center+z).im|))^d) ∧
          ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
            (fun s ↦ M (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ U s / Q.eval s)) :
      let Z := lowCluster_node τ hτ w
      let H := Glued(w,a)
      (∀ z : ℂ, (∀ v j, Z v j ≠ z) → regularGerm H z) ∧
      ∀ R : lowCluster_Box (InfinitePlace F), lowCluster_Fits R Z m radius δ →
        let Q := lowCluster_polynomial R Z
        ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖T z / Q.eval z‖ ≤ B / W^k) ∧
          ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
            (fun s ↦ H (R.center + s)) =ᶠ[𝓝[≠] z] (fun s ↦ T s / Q.eval s) := by
  refine ⟨fun z hn ↦ lowCluster_regular_datum τ hτ w a ha z (fun hz ↦ hm.1 z hz hn),fun R hfit ↦ ?_⟩
  refine (hm.2 R hfit).elim fun U hU ↦ ?_
  refine (lowCluster_chart_product R (lowCluster_node τ hτ w) m k d radius δ W C P
    hr hw hc hfit (Glued(w,a)) _ a.2.val U _ (lowCluster_left_eq τ hτ w a ha)
    (fun z hz ↦ a.2.property.2.1.analyticOnNhd (isOpen_Iio.preimage Complex.continuous_re) z hz)
    hp hU.1 hU.2.1 hU.2.2).elim fun T hT ↦ ?_
  exact ⟨T,hT.1,fun z hz ↦ (hT.2.1 z hz).trans_eq (congrArg (· / W^k) hB),hT.2.2⟩


end

section

/-- Paper: Theorem 6.1.1.1, pp. 293–294. The matching datum is regular away
from numerator candidates. On a cluster, clearing the place-labelled factors
gives a holomorphic representative. On the boundary the left chart and
the off-pole multiplier estimate give arbitrary word decay. -/
private theorem lowCluster_cleared_datum (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (m k : ℕ) (radius δ : ℝ)
    (hr : radius ≤ 1) (hδ : 0 < δ) :
    ∃ L : Seminorm ℂ (stage(V)), Continuous L ∧ ∀ (x : stage(V)),
      (x.1.val,x.2.val) ∈ sLocalRelativeZetaMatching τ hτ → ∀ w : Λ(V),
      let Z := lowCluster_node τ hτ w.val
      let H := Glued(w.val,dataAt(x,w.val))
      (∀ z : ℂ, (∀ v j, Z v j ≠ z) → regularGerm H z) ∧
      ∀ R : lowCluster_Box (InfinitePlace F), lowCluster_Fits R Z m radius δ →
        let Q := lowCluster_polynomial R Z
        ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖T z / Q.eval z‖ ≤ L x / wt(gen,w,k)) ∧
          ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
            (fun s ↦ H (R.center + s)) =ᶠ[𝓝[≠] z] (fun s ↦ T s / Q.eval s) := by
  refine (lowCluster_cleared_multiplier τ hτ V gen m radius δ hr hδ).elim fun C hC ↦ ?_
  refine hC.elim fun d hM ↦ ?_
  let l : ℝ := -(m:ℝ)-1
  have hl : l ≤ 1/2 := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have sub : Icc l (1/2 : ℝ) ⊆ I₋ := fun _ hz ↦ hz.2.trans_lt (by norm_num)
  refine (lowCluster_strip_seminorm (F := F) (S := S) V gen I₋ isOpen_Iio ordConnected_Iio nonempty_Iio
    l (1/2) hl sub (k+d) d).elim fun P hP ↦ ?_
  refine (lowCluster_left_seminorm (F := F) (S := S) V P hP.1 C).elim fun L hL ↦ ?_
  refine ⟨L,hL.1,fun x hx w ↦ ?_⟩
  exact lowCluster_datum_at τ hτ w.val (dataAt(x,w.val)) ((Submodule.mem_iInf _).mp hx w.val)
    m k d radius δ (1+(gen.wordLength w:ℝ)) C (P x.2) (L x) hr
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) C.2 (hL.2 x).symm (hP.2 x.2 w) (hM w)

end
section

/-- Coefficient growth for a monic product with labelled roots in the unit disk. -/
private theorem lowCluster_coeff {ι : Type*} (s : Finset ι) (r : ι → ℂ)
    (hr : ∀ i ∈ s, ‖r i‖ ≤ 1) (j : ℕ) :
    ‖(∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff j‖ ≤ (2 : ℝ)^s.card := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]; split <;> simp
  | @insert i s hi ih =>
    let Q := ∏ v ∈ s, (Polynomial.X - Polynomial.C (r v))
    have hQ (l : ℕ) : ‖Q.coeff l‖ ≤ (2:ℝ)^s.card :=
      ih (fun v hv ↦ hr v (Finset.mem_insert_of_mem hv)) l
    have hi' := hr i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    change ‖((Polynomial.X - Polynomial.C (r i)) * Q).coeff j‖ ≤ _
    cases j with
    | zero =>
      simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, norm_mul, norm_neg]
      nlinarith only [mul_le_mul hi' (hQ 0) (norm_nonneg _) zero_le_one, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) s.card]
    | succ j =>
      rw [Polynomial.coeff_X_sub_C_mul]
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul]
      linarith only [hQ j, mul_le_mul hi' (hQ (j+1)) (norm_nonneg _) zero_le_one]

end

section

/-- Away from a rectangle's labelled poles, polynomials in the Euler operator
preserve regularity. Regular germs form a vector subspace of the functions. -/
private def lowCluster_regularSpace (z : ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | regularGerm f z}
  zero_mem' := ⟨0, analyticAt_const, EventuallyEq.rfl⟩
  add_mem' := by
    rintro f g ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u + v, hu.add hv, eu.add ev⟩
  smul_mem' := by
    rintro c f ⟨u, hu, eu⟩
    exact ⟨fun s ↦ c * u s, analyticAt_const.mul hu, EventuallyEq.rfl.mul eu⟩

end

section

/-- Translate a punctured germ from the coordinates used in the contour integral. -/
private theorem lowCluster_translate_regular (f : ℂ → ℂ) (c z : ℂ)
    (h : regularGerm (fun s ↦ f (c+s)) (z-c)) : regularGerm f z := by
  obtain ⟨u, hu, he⟩ := h
  have ht : Tendsto (fun s : ℂ ↦ s-c) (𝓝[≠] z) (𝓝[≠] (z-c)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousAt.continuousWithinAt,
      (show ∀ᶠ s in 𝓝[≠] z, s ≠ z from self_mem_nhdsWithin).mono fun _ hs e ↦ hs (sub_left_inj.mp e)⟩
  refine ⟨fun s ↦ u (s-c), hu.comp (f := fun s : ℂ ↦ s-c) (analyticAt_id.sub analyticAt_const), ?_⟩
  filter_upwards [ht.eventually he] with s hs
  simpa only [add_sub_cancel] using hs

end

section

/-- Evaluate the contour polynomial on the Euler derivatives of a single model.
The number of terms is at most the number of Archimedean places. -/
private theorem lowCluster_apply_polynomial {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : E →ₗ[ℂ] (ℂ → ℂ)) (p : Seminorm ℂ E) (m N d : ℕ) (g : ℕ → E)
    (P : Polynomial ℂ) (hP : P.degree < (d : WithBot ℕ)) (c : ℂ) (nodes : Finset ℂ)
    (U : ℂ → ℂ) (Q : Polynomial ℂ) (A B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ l, ‖P.coeff l‖ ≤ B)
    (hg : ∀ l < d, p (g l) ≤ A ∧ boundaryBound m N (H (g l)) A ∧
      (∀ z ∉ nodes, regularGerm (H (g l)) z) ∧ ∀ z ∈ nodes,
      (fun s ↦ H (g l) (c+s)) =ᶠ[𝓝[≠] (z-c)] (fun s ↦ s^l * U s / Q.eval s)) :
    ∃ t : E, p t ≤ d*B*A ∧ boundaryBound m N (H t) (d*B*A) ∧
      (∀ z ∉ nodes, regularGerm (H t) z) ∧ ∀ z ∈ nodes,
      (fun s ↦ H t (c+s)) =ᶠ[𝓝[≠] (z-c)] (fun s ↦ P.eval s * U s / Q.eval s) := by
  classical
  let I := Finset.range d
  let t := ∑ l ∈ I, P.coeff l • g l
  have hdeg (l) (hl : l ∈ I) := hg l (Finset.mem_range.mp hl)
  have hs : (∑ _l ∈ I, B*A) = d*B*A := by simp [I, nsmul_eq_mul, mul_assoc]
  have hlin : H t = ∑ l ∈ I, P.coeff l • H (g l) := by simp only [t, map_sum, map_smul]
  refine ⟨t, (Finset.le_sum_of_subadditive p (map_zero _).le (map_add_le_add p) I _).trans
    ((Finset.sum_le_sum fun l hl ↦ ?_).trans_eq hs), ?_, ?_, ?_⟩
  · rw [map_smul_eq_mul]
    exact mul_le_mul (hp l) (hdeg l hl).1 (apply_nonneg _ _) hB
  · intro z hz
    rw [hlin, Finset.sum_apply, ← hs]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    change _ * ‖P.coeff l * H (g l) z‖ ≤ B*A
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul (hp l) ((hdeg l hl).2.1 z hz) (by positivity) hB
  · intro z hz
    rw [hlin]
    exact (lowCluster_regularSpace z).sum_mem fun l hl ↦
      (lowCluster_regularSpace z).smul_mem _ ((hdeg l hl).2.2.1 z hz)
  · intro z hz
    have he := (Filter.eventually_all_finset I).mpr (fun l hl ↦ (hdeg l hl).2.2.2 z hz)
    filter_upwards [he] with s hs'
    simp only [hlin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ev : P.eval s = ∑ l ∈ I, P.coeff l * s^l := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply Finset.sum_subset_zero_on_sdiff
      · intro l hl
        exact Finset.mem_range.mpr (WithBot.coe_lt_coe.mp
          ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hl)).trans_lt hP))
      · intro l hl
        rw [Polynomial.notMem_support_iff.mp (Finset.mem_sdiff.mp hl).2, zero_mul]
      · intro l _; rfl
    rw [ev, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hs' l hl]; ring

end

section

/-- Paper: Theorem 6.1.1.1, p. 294. Interpolate the cleared datum on one
rectangle and apply its polynomial to the Euler derivatives of the model.
The contour constant is chosen before the rectangle or its roots. -/
private theorem lowCluster_interpolate {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    (radius c : ℝ) (hr : radius ≤ 1) (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ (H : E →ₗ[ℂ] (ℂ → ℂ)) (p : Seminorm ℂ E) (m N : ℕ)
      (Z : ι → ℕ → ℂ) (R : lowCluster_Box ι) (δ : ℝ),
      0 < δ → lowCluster_Fits R Z m radius δ →
      let Q := lowCluster_polynomial R Z
      let nodes := R.places.image fun v ↦ Z v (R.index v)
      ∀ (f U T : ℂ → ℂ) (g : ℕ → E) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) →
      AnalyticOnNhd ℂ T (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) →
      (∀ z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b, c ≤ ‖U z‖) →
      (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖T z / Q.eval z‖ ≤ B) →
      (∀ z ∈ nodes, (fun s ↦ f (R.center+s)) =ᶠ[𝓝[≠] (z-R.center)] (fun s ↦ T s / Q.eval s)) →
      (∀ l < R.places.card, p (g l) ≤ A ∧ boundaryBound m N (H (g l)) A ∧
        (∀ z ∉ nodes, regularGerm (H (g l)) z) ∧ ∀ z ∈ nodes,
          (fun s ↦ H (g l) (R.center+s)) =ᶠ[𝓝[≠] (z-R.center)] (fun s ↦ s^l * U s / Q.eval s)) →
      ∃ t : E, p t ≤ C*B*A ∧ boundaryBound m N (H t) (C*B*A) ∧
        (∀ z ∉ nodes, regularGerm (H t) z) ∧ ∀ z ∈ nodes, regularGerm (f-H t) z := by
  classical
  let d := Fintype.card ι
  obtain ⟨K,hK,interp⟩ := rectangle_principal_parts d 1 (2^d) c hc
  refine ⟨d*K, by positivity, ?_⟩
  intro H p m N Z R δ hδ hfit Q nodes f U T g A B hA hB hU hT hu hb hf hg
  have hi (z) (hz : z ∈ nodes) : z-R.center ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact hfit.interior v hv
  have hdegree : Q.natDegree = R.places.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card ..
  have hd : R.places.card ≤ d := Finset.card_le_univ _
  have hn (v) (hv : v ∈ R.places) : ‖Z v (R.index v) - R.center‖ ≤ 1 := by
    have ht := hfit.interior v hv
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hx : |(Z v (R.index v)-R.center).re| < R.a := abs_lt.mpr ht.1
    have hy : |(Z v (R.index v)-R.center).im| < R.b := abs_lt.mpr ht.2
    linarith [hfit.a_le, hfit.b_le]
  have hq (z) (hz : z ∈ rectBoundary (-R.a) R.a (-R.b) R.b) : Q.eval z ≠ 0 := by
    simp only [Q, lowCluster_polynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv he
    have he' : R.center+z-Z v (R.index v) = 0 := by linear_combination he
    have hh := hfit.distance z hz v (R.index v)
    rw [he', norm_zero] at hh
    exact hδ.not_ge hh
  have hbd (z) (hz : z ∈ rectBoundary (-R.a) R.a (-R.b) R.b) :=
    rect_boundary_mem_closed (by linarith [hfit.a_pos]) (by linarith [hfit.b_pos]) hz
  obtain ⟨P,hdeg,_,hreg,hcoeff⟩ := interp R.a R.b Q U T B hfit.a_pos hfit.b_pos
    (by linarith [hfit.a_le]) (by linarith [hfit.b_le]) (hdegree ▸ hfit.nonempty.card_pos)
    (hdegree ▸ hd) (fun j ↦ (lowCluster_coeff _ _ hn j).trans
      (pow_le_pow_right₀ (by norm_num) hd)) hU hT
    (fun z hz he ↦ by have h := hu z hz; rw [he, norm_zero] at h; exact hc.not_ge h)
    (fun z hz ↦ ⟨hq z hz, hu z (hbd z hz), hb z hz⟩)
  obtain ⟨t,hp,hl,ho,he⟩ := lowCluster_apply_polynomial H p m N R.places.card g P
    (hdegree ▸ hdeg) R.center nodes U Q A (K*B) (mul_nonneg hK hB) hcoeff hg
  have hcost : (R.places.card : ℝ)*(K*B)*A ≤ d*K*B*A := by
    rw [← mul_assoc]
    gcongr
  refine ⟨t,hp.trans hcost, fun z hz ↦ (hl z hz).trans hcost, ho, fun z hz ↦ ?_⟩
  apply lowCluster_translate_regular _ R.center
  obtain ⟨v,hv,ev⟩ := hreg _ (hi z hz).1 (hi z hz).2
  refine ⟨v,hv,?_⟩
  filter_upwards [hf z hz, he z hz, ev] with s hs ht heq
  change f (R.center+s) - H t (R.center+s) = _
  rw [hs, ht, ← sub_div]
  exact heq

end

section

/-- Add the principal parts of the disjoint clusters. At a node there is
exactly one possibly singular model, and at every other point all are regular. -/
private theorem lowCluster_regular_sum {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : E →ₗ[ℂ] (ℂ → ℂ)) (f : ℂ → ℂ) (s : Finset ℕ) (g : ℕ → E)
    (nodes : ℕ → Finset ℂ) (z : ℂ)
    (hf : (∀ i ∈ s, z ∉ nodes i) → regularGerm f z)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (nodes i) (nodes j))
    (hg : ∀ i ∈ s, (z ∉ nodes i → regularGerm (H (g i)) z) ∧
      (z ∈ nodes i → regularGerm (f - H (g i)) z)) :
    regularGerm (f - H (∑ i ∈ s, g i)) z := by
  classical
  let L := lowCluster_regularSpace z
  change f - H (∑ i ∈ s, g i) ∈ L
  rw [map_sum]
  by_cases h : ∃ i ∈ s, z ∈ nodes i
  · obtain ⟨i,hi,hz⟩ := h
    rw [← Finset.add_sum_erase s _ hi, ← sub_sub]
    apply L.sub_mem ((hg i hi).2 hz)
    refine L.sum_mem fun j hj ↦ ?_
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact (hg j hj).1 fun hz' ↦ Finset.disjoint_left.mp (hd j hj i hi hne) hz' hz
  · push Not at h
    exact L.sub_mem (hf h) (L.sum_mem fun i hi ↦ (hg i hi).1 (h i hi))

end


section

private theorem lowCluster_absorb_loss (C A : ℝ≥0) (L W : ℝ) (hW : 0 < W) (k D : ℕ) :
    C * (L / W^(k+D)) * (A * W^D) = C*A*(L / W^k) := by
  rw [pow_add]
  field_simp

end

section

private theorem lowCluster_sum_budget (J : ℕ) (C A : ℝ≥0) (L B : ℝ) (hB : 0 ≤ B)
    (W : ℝ) (hW : 0 < W) (k : ℕ) :
    (J : ℝ)*(C*A*(L/W^k)) ≤ (B + (J*C*A : ℝ≥0)*L)/W^k := by
  rw [add_div]
  refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg hB (pow_nonneg hW.le _)))
  push_cast
  exact le_of_eq (by ring)

end


section

/-- Sum the interpolating tests over a disjoint cover, with one uniform
coefficient bound for every rectangle and every datum. -/
private theorem lowCluster_family {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    (radius c : ℝ) (hr : radius ≤ 1) (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ (H : E →ₗ[ℂ] (ℂ → ℂ)) (p : Seminorm ℂ E) (m N : ℕ)
      (Z : ι → ℕ → ℂ) (u : Finset ℕ) (rect : ℕ → lowCluster_Box ι) (δ : ℝ) (J : ℕ)
      (f : ℂ → ℂ) (A B : ℝ), 0 < δ → 0 ≤ A → 0 ≤ B → u.card ≤ J →
      (∀ i ∈ u, lowCluster_Fits (rect i) Z m radius δ) →
      (∀ v j, -((m : ℝ) + 1/4) ≤ (Z v j).re →
        ∃ i ∈ u, v ∈ (rect i).places ∧ j = (rect i).index v) →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint
        ((rect i).places.image fun v ↦ Z v ((rect i).index v))
        ((rect j).places.image fun v ↦ Z v ((rect j).index v))) →
      (∀ z, (∀ v j, Z v j ≠ z) → regularGerm f z) →
      (∀ i ∈ u, let R := rect i
        let Q := lowCluster_polynomial R Z
        let nodes := R.places.image fun v ↦ Z v (R.index v)
        ∃ (U : ℂ → ℂ) (g : ℕ → E),
          AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b, c ≤ ‖U z‖) ∧
          ∀ l < R.places.card, p (g l) ≤ A ∧ boundaryBound m N (H (g l)) A ∧
            (∀ z ∉ nodes, regularGerm (H (g l)) z) ∧
            ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
              (fun s ↦ H (g l) (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ s^l * U s / Q.eval s)) →
      (∀ i ∈ u, let R := rect i
        let Q := lowCluster_polynomial R Z
        ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖T z / Q.eval z‖ ≤ B) ∧
          ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
            (fun s ↦ f (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ T s / Q.eval s)) →
      ∃ g : ℕ → E, (∑ _i ∈ u, C*B*A) ≤ J*(C*B*A) ∧
        (∀ i ∈ u, p (g i) ≤ C*B*A ∧ boundaryBound m N (H (g i)) (C*B*A)) ∧
        ∀ z : ℂ, -((m:ℝ)+1/4) ≤ z.re → regularGerm (f-H (∑ i ∈ u, g i)) z := by
  classical
  obtain ⟨C,hC,hinterp⟩ := lowCluster_interpolate (ι := ι) (E := E) radius c hr hc
  refine ⟨C,hC,?_⟩
  intro H p m N Z u R δ J f A B hδ hA hB hcard hfit hall hdis hout hmodel hT
  let nodes (i : ℕ) := (R i).places.image fun v ↦ Z v ((R i).index v)
  have localTest (i : ℕ) (hi : i ∈ u) :
      ∃ t : E, p t ≤ C*B*A ∧
        boundaryBound m N (H t) (C*B*A) ∧
        (∀ z ∉ nodes i, regularGerm (H t) z) ∧
        ∀ z ∈ nodes i, regularGerm (f - H t) z := by
    obtain ⟨U,g,hU,hu,hg⟩ := hmodel i hi
    obtain ⟨T,ht,hb,he⟩ := hT i hi
    have hnode (z) (hz : z ∈ nodes i) :
        z - (R i).center ∈ Ioo (-(R i).a) (R i).a ×ℂ Ioo (-(R i).b) (R i).b := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      exact (hfit i hi).interior v hv
    exact hinterp H p m N
      Z (R i) δ hδ (hfit i hi) f U T g A B
      hA hB hU ht hu hb (fun z hz ↦ he _ (hnode z hz))
      (fun l h ↦ ⟨(hg l h).1, (hg l h).2.1, (hg l h).2.2.1, fun z hz ↦ (hg l h).2.2.2 _ (hnode z hz)⟩)
  choose! g hg using localTest
  refine ⟨g,?_,fun i hi ↦ ⟨(hg i hi).1,(hg i hi).2.1⟩,?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (mul_nonneg hC hB) hA)
  · intro z hz
    have hf (hn : ∀ i ∈ u, z ∉ nodes i) : regularGerm f z := by
      apply hout
      intro v j he
      obtain ⟨i,hi,hv,ej⟩ := hall v j (he ▸ hz)
      exact hn i hi (Finset.mem_image.mpr ⟨v,hv, ej ▸ he⟩)
    exact lowCluster_regular_sum H f u g nodes z hf hdis
      (fun i hi ↦ ⟨fun hn ↦ (hg i hi).2.2.1 z hn, fun hn ↦ (hg i hi).2.2.2 z hn⟩)

end

section

/-- Specialize contour interpolation to the Mellin transform of the tests.
The linearity of evaluation identifies the sum with subtraction in the charts. -/
private theorem lowCluster_character_family (radius c : ℝ) (hr : radius ≤ 1) (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ (w : Ω) (a : ScalarPair) (p : Seminorm ℂ ArchTest) (m N : ℕ)
      (u : Finset ℕ) (rect : ℕ → lowCluster_Box (InfinitePlace F)) (δ : ℝ) (J : ℕ)
      (A₀ A B : ℝ), let Z := lowCluster_node τ hτ w
      let f := Glued(w,a)
      0 < δ → 0 ≤ A → 0 ≤ B → u.card ≤ J →
      (∀ i ∈ u, lowCluster_Fits (rect i) Z m radius δ) →
      (∀ v j, -((m : ℝ) + 1/4) ≤ (Z v j).re →
        ∃ i ∈ u, v ∈ (rect i).places ∧ j = (rect i).index v) →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint
        ((rect i).places.image fun v ↦ Z v ((rect i).index v))
        ((rect j).places.image fun v ↦ Z v ((rect j).index v))) →
      (∀ z, (∀ v j, Z v j ≠ z) → regularGerm f z) →
      (∀ i ∈ u, let R := rect i
        let Q := lowCluster_polynomial R Z
        let nodes := R.places.image fun v ↦ Z v (R.index v)
        ∃ (U : ℂ → ℂ) (g : ℕ → ArchTest),
          AnalyticOnNhd ℂ U (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b, c ≤ ‖U z‖ ∧ ‖U z‖ ≤ A₀) ∧
          ∀ l < R.places.card, p (g l) ≤ A ∧ boundaryBound m N (Glued(w,Mpair(w) (g l))) A ∧
            (∀ z ∉ nodes, regularGerm (Glued(w,Mpair(w) (g l))) z) ∧
            ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
              (fun s ↦ Glued(w,Mpair(w) (g l)) (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ s^l * U s / Q.eval s)) →
      (∀ i ∈ u, let R := rect i
        let Q := lowCluster_polynomial R Z
        ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T (Icc (-R.a) R.a ×ℂ Icc (-R.b) R.b) ∧
          (∀ z ∈ rectBoundary (-R.a) R.a (-R.b) R.b, ‖T z / Q.eval z‖ ≤ B) ∧
          ∀ z ∈ Ioo (-R.a) R.a ×ℂ Ioo (-R.b) R.b,
            (fun s ↦ f (R.center+s)) =ᶠ[𝓝[≠] z] (fun s ↦ T s / Q.eval s)) →
      ∃ g : ℕ → ArchTest, (∑ _i ∈ u, C*B*A) ≤ J*(C*B*A) ∧
        (∀ i ∈ u, p (g i) ≤ C*B*A ∧ boundaryBound m N (Glued(w,Mpair(w) (g i))) (C*B*A)) ∧
        ∀ z : ℂ, -((m:ℝ)+1/4) ≤ z.re → regularGerm (Glued(w,a - Mpair(w) (∑ i ∈ u, g i))) z := by
  refine (lowCluster_family (ι := InfinitePlace F) (E := ArchTest) radius c hr hc).elim fun C hC ↦ ?_
  refine ⟨C,hC.1,?_⟩
  intro w a p m N u R δ J A₀ A B Z f hδ hA hB hj hfit hall hd ho hm ht
  let H : ArchTest →ₗ[ℂ] (ℂ → ℂ) :=
    LinearMap.pi fun z ↦ (gluedValue τ hτ w z).toLinearMap.comp (Mpair(w))
  refine (hC.2 H p m N Z u R δ J f A B hδ hA hB hj hfit hall hd ho
    (fun i hi ↦ (hm i hi).elim fun U hu ↦ hu.elim fun g hg ↦
      ⟨U,g,hg.1,fun z hz ↦ (hg.2.1 z hz).1,hg.2.2⟩) ht).elim fun g hg ↦ ?_
  refine ⟨g,hg.1,hg.2.1,fun z hz ↦ ?_⟩
  have e : Glued(w,a - Mpair(w) (∑ i ∈ u, g i)) = f - H (∑ i ∈ u, g i) :=
    funext fun s ↦ (gluedValue τ hτ w s).map_sub _ _
  exact (congrArg (fun f ↦ regularGerm f z) e).mpr (hg.2.2 z hz)

end

section

/-- Combine the budget of the original datum with the budget for all the boxes. -/
private theorem lowCluster_total_seminorm (V : OpenSubgroup finiteUnits)
    (B L : Seminorm ℂ (stage(V))) (hb : Continuous B) (hl : Continuous L) (M : ℝ≥0) :
    ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧ ∀ x, Q x = B x + M * L x :=
  ⟨B + M • L,hb.add (hl.const_smul M),fun _ ↦ rfl⟩

end

section

/-- Apply the cluster interpolation estimates on a fixed strip and finite level.
The common budget absorbs the loss in the word weight before evaluating a datum. -/
private theorem lowCluster_level_tests (p : Seminorm ℂ ArchTest) (r : ℕ) (D₀ : ℝ≥0)
    (hr₀ : ∀ g, p g ≤ D₀ * lowCluster_schwartzSeminorm r g) (m : ℕ) (hm : 2*r+4 ≤ m)
    (V : OpenSubgroup finiteUnits) {n : ℕ} (gen : Group.Generators Λ(V) (Fin n)) (N k : ℕ) :
    ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧ ∀ x : stage(V),
      (x.1.val,x.2.val) ∈ sLocalRelativeZetaMatching τ hτ → ∀ w : Λ(V),
      boundaryBound m N (Glued(w.val,dataAt(x,w.val))) (Q x / wt(gen,w,k)) ∧
      ∃ (u : Finset ℕ) (g : ℕ → ArchTest) (b : ℕ → ℝ),
        (∑ i ∈ u, b i) ≤ Q x / wt(gen,w,k) ∧
        (∀ i ∈ u, p (g i) ≤ b i ∧ boundaryBound m N (Glued(w.val,Mpair(w.val) (g i))) (b i)) ∧
        ∀ z : ℂ, -((m:ℝ)+1/4) ≤ z.re →
          regularGerm (Glued(w.val,dataAt(x,w.val) - Mpair(w.val) (∑ i ∈ u, g i))) z := by
  classical
  refine (lowCluster_cutoff_derivatives τ hτ p r D₀ hr₀ m hm V gen N).elim fun radius hs ↦ ?_
  refine hs.2.2.elim fun c hc ↦ ?_
  refine hc.2.elim fun A ha ↦ ?_
  refine ha.elim fun D hmodel ↦ ?_
  refine (lowCluster_cover τ hτ separated_height_clusters m radius hs.1 hs.2.1).elim fun δ hd ↦ ?_
  refine hd.2.elim fun J hcover ↦ ?_
  refine (lowCluster_character_family τ hτ radius c hs.2.1 hc.1).elim fun C₀ hC ↦ ?_
  refine (lowCluster_cleared_datum τ hτ V gen m (k+D) radius δ hs.2.1 hd.1).elim fun L hL ↦ ?_
  refine (lowCluster_glued_boundary_seminorm τ hτ V gen
    (relative_multiplier_estimate τ hτ V gen) m k N).elim fun B hB ↦ ?_
  let C : ℝ≥0 := ⟨C₀,hC.1⟩
  let M : ℝ≥0 := J*C*A
  refine (lowCluster_total_seminorm (F := F) (S := S) V B L hB.1 hL.1 M).elim fun Q hQ ↦ ?_
  refine ⟨Q,hQ.1,fun x hx w ↦ ?_⟩
  let W : ℝ := 1 + (gen.wordLength w : ℝ)
  have hW : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  have eQ := congrArg (· / W^k) (hQ.2 x)
  have hbudget := (lowCluster_sum_budget J C A (L x) (B x) (apply_nonneg _ _) W hW k).trans_eq eQ.symm
  have hbnd := (div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg M.2 (apply_nonneg L x : 0 ≤ L x)) : B x ≤ _) (pow_nonneg hW.le k)).trans_eq eQ.symm
  refine ⟨fun z hz ↦ (hB.2 x w z hz).trans hbnd,?_⟩
  refine (hcover w.val).elim fun u hu ↦ ?_
  refine hu.elim fun R hR ↦ ?_
  have hdata := hL.2 x hx w
  have h := hC.2 w.val (dataAt(x,w.val)) p m N u R δ J A (A*W^D) (L x/W^(k+D)) hd.1
    (mul_nonneg A.2 (pow_nonneg hW.le D)) (div_nonneg (apply_nonneg _ _) (pow_nonneg hW.le _))
    hR.1 hR.2.1 hR.2.2.1 hR.2.2.2 hdata.1
    (fun i hi ↦ hmodel w δ (R i) (hR.2.1 i hi))
    (fun i hi ↦ hdata.2 (R i) (hR.2.1 i hi))
  refine h.elim fun g hg ↦ ⟨u, g, fun _ ↦ C₀*(L x/W^(k+D))*(A*W^D),
    hg.1.trans ?_, hg.2.1, hg.2.2⟩
  exact (congrArg (fun t : ℝ ↦ (J:ℝ)*t) (lowCluster_absorb_loss C A (L x) W hW k D)).le.trans hbudget

end

/-- Paper: Theorem 6.1.1.1, p. 294. For each group use its product of
normalized cutoff monomials and annular tests, and apply its contour polynomial
by Euler differentiation. Their principal parts remove the low poles. The
original boundary values and the sum of the individual test and boundary estimates have arbitrary word decay. -/
private theorem arch_low_cluster_tests (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (V : OpenSubgroup finiteUnits) {n : ℕ}
      (gen : Group.Generators Λ(V) (Fin n)) (N k : ℕ), ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧ ∀ x : stage(V),
      (x.1.val,x.2.val) ∈ sLocalRelativeZetaMatching τ hτ → ∀ w : Λ(V),
      boundaryBound m N (Glued(w.val,dataAt(x,w.val))) (Q x / wt(gen,w,k)) ∧
      ∃ (u : Finset ℕ) (g : ℕ → ArchTest) (b : ℕ → ℝ),
        (∑ i ∈ u, b i) ≤ Q x / wt(gen,w,k) ∧
        (∀ i ∈ u, p (g i) ≤ b i ∧ boundaryBound m N (Glued(w.val,Mpair(w.val) (g i))) (b i)) ∧
        ∀ z : ℂ, -((m:ℝ)+1/4) ≤ z.re →
          regularGerm (Glued(w.val,dataAt(x,w.val) - Mpair(w.val) (∑ i ∈ u, g i))) z := by
  refine (lowCluster_order p hp).elim fun r hr ↦ ?_
  refine hr.elim fun D hD ↦ ⟨2*r+4,fun m hm V n gen N k ↦ ?_⟩
  exact lowCluster_level_tests τ hτ p r D hD m hm V gen N k

private theorem boundaryBound_sum (m N : ℕ) (w : Ω) (u : Finset ℕ) (g : ℕ → ArchTest) (b : ℕ → ℝ)
    (h : ∀ i ∈ u, boundaryBound m N (Glued(w,Mpair(w) (g i))) (b i)) :
    boundaryBound m N (Glued(w,Mpair(w) (∑ i ∈ u, g i))) (∑ i ∈ u, b i) := by
  intro z hz
  let L := (gluedValue τ hτ w z).toLinearMap.comp (Mpair(w))
  change (1+|z.im|)^N * ‖L (∑ i ∈ u, g i)‖ ≤ ∑ i ∈ u, b i
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ h i hi z hz

/-- Paper: Theorem 6.1.1.1, p. 294. Group the low candidates into disjoint
rectangles and apply the contour polynomial by the local Euler operator.
This removes their principal parts and bounds the test and the remaining
two boundary values by joint seminorms with arbitrary character decay. -/
private theorem arch_low_interpolant (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (V : OpenSubgroup finiteUnits) {n : ℕ}
      (gen : Group.Generators Λ(V) (Fin n)) (N k : ℕ),
    ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧ ∀ x : stage(V),
      (x.1.val,x.2.val) ∈ sLocalRelativeZetaMatching τ hτ → ∀ w : Λ(V),
      ∃ g : ArchTest, p g ≤ Q x / wt(gen,w,k) ∧
        let f := Glued(w.val,dataAt(x,w.val) - Mpair(w.val) g)
        (∀ z : ℂ, -((m : ℝ) + 1/4) ≤ z.re → regularGerm f z) ∧
        boundaryBound m N f (Q x / wt(gen,w,k)) := by
  refine (arch_low_cluster_tests τ hτ p hp).elim fun m₀ hm₀ ↦ ⟨m₀, fun m hm V n gen N k ↦ ?_⟩
  refine (hm₀ m hm V gen N k).elim fun Q hQ ↦ ?_
  refine ⟨Q+Q,hQ.1.add hQ.1,fun x hx w ↦ ?_⟩
  refine (hQ.2 x hx w).2.elim fun u hu ↦ ?_
  refine hu.elim fun g hg ↦ ?_
  refine hg.elim fun b hb ↦ ?_
  have hW : 0 ≤ wt(gen,w,k) := by positivity
  have hs := (Finset.le_sum_of_subadditive p (map_zero _).le (map_add_le_add p) u g).trans
    ((Finset.sum_le_sum fun i hi ↦ (hb.2.1 i hi).1).trans hb.1)
  refine ⟨∑ i ∈ u, g i,hs.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (apply_nonneg Q x)) hW),
    hb.2.2,fun z hz ↦ ?_⟩
  have ht := boundaryBound_sum τ hτ m N w.val u g b (fun i hi ↦ (hb.2.1 i hi).2)
  have hsub := boundaryBound_sub_data τ hτ w.val (hQ.2 x hx w).1 ht z hz
  exact hsub.trans ((add_le_add_right hb.1 _).trans_eq (add_div _ _ _).symm)

private theorem templatePair_matching (w : Ω) (g : ArchTest) :
    Mpair(w) g ∈ sLocalZetaMatching liftχ(w) := by
  apply (Submodule.mem_iInf _).mp (relativeZetaRange_le_matching τ hτ
    (LinearMap.mem_range_self (Trel).toLinearMap (Submodule.Quotient.mk (finiteTemplateTest τ hτ w g)))) w

/-- At a fixed pole, removal after multiplication is the vanishing of finitely
many jets of the holomorphic factor. -/
private theorem regular_product_iff_jets (C : ℂ → ℂ) (z : ℂ) (hc : MeromorphicAt C z) :
    ∃ n : ℕ, ∀ g : ℂ → ℂ, AnalyticAt ℂ g z →
      (regularGerm (C*g) z ↔ ∀ j < n, iteratedDeriv j g z = 0) := by
  have arith (a : WithTop ℤ) : ∃ n : ℕ, ∀ b : ℕ∞, 0 ≤ a + b.map (Nat.cast : ℕ → ℤ) ↔ (n : ℕ∞) ≤ b := by
    cases a with
    | top => exact ⟨0,fun b ↦ by simp⟩
    | coe k =>
      refine ⟨(-k).toNat,fun b ↦ ?_⟩
      cases b with
      | top => simp
      | coe n =>
        simp only [ENat.map_natCast,← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_le_coe]
        change 0 ≤ k + (n:ℤ) ↔ ((-k).toNat : ℕ∞) ≤ (n : ℕ∞)
        rw [ENat.coe_le_coe,Int.toNat_le]
        omega
  obtain ⟨n,hn⟩ := arith (meromorphicOrderAt C z)
  refine ⟨n,fun g hg ↦ ?_⟩
  change (∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ C*g =ᶠ[𝓝[≠] z] h) ↔ _
  rw [← (hc.mul hg.meromorphicAt).meromorphicOrderAt_nonneg_iff,meromorphicOrderAt_mul hc hg.meromorphicAt,
    hg.meromorphicOrderAt_eq,hn]
  exact natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg

private theorem regularGerm_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝[≠] z] g) :
    regularGerm f z ↔ regularGerm g z :=
  ⟨fun ⟨b,hb,he⟩ ↦ ⟨b,hb,h.symm.trans he⟩,fun ⟨b,hb,he⟩ ↦ ⟨b,hb,h.trans he⟩⟩

private theorem left_chart_jet (z : ℂ) (hz : z.re < 1) (j : ℕ) :
    ∃ L : SchwartzBergman I₋ →L[ℂ] ℂ, ∀ f, L f = iteratedDeriv j f.val z := by
  let E := SchwartzBergman I₋
  have h := schwartzBergman_frechet I₋ isOpen_Iio ordConnected_Iio nonempty_Iio
  let : TopologicalSpace.MetrizableSpace E := h.2.2.1
  let : CompleteSpace E := h.2.2.2
  let : (uniformity E).IsCountablyGenerated := by rw [uniformity_eq_comap_nhds_zero]; infer_instance
  have eval (u : ℂ) (hu : u.re < 1) : ∃ L : E →L[ℂ] ℂ, ∀ f : E, L f = f.val u := by
    let L : E →L[ℂ] ℂ :=
      { toFun := fun f ↦ f.val u
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := bergman_eval_continuous isOpen_Iio ordConnected_Iio nonempty_Iio u hu }
    exact ⟨L,fun _ ↦ rfl⟩
  exact exists_continuousLinearMap_iteratedDeriv_of_analytic (fun f : E ↦ f.val)
    (isOpen_Iio.preimage Complex.continuous_re)
    (fun f ↦ f.property.2.1.analyticOnNhd (isOpen_Iio.preimage Complex.continuous_re)) eval j z hz

private theorem regular_glued_iff_left (w : Ω) (a : ScalarPair) (ha : a ∈ sLocalZetaMatching liftχ(w))
    (z : ℂ) (hz : z.re < 1) :
    regularGerm (Glued(w,a)) z ↔
      regularGerm ((fun s ↦ finiteChartDenominator τ hτ w s * ρ(w,s)) * a.2.val) z := by
  apply regularGerm_congr
  filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage Complex.continuous_re).mem_nhds hz)] with s hs
  change (if 0 < s.re then finiteChartDenominator τ hτ w s * a.1.val s else
    finiteChartDenominator τ hτ w s * ρ(w,s) * a.2.val s) = (finiteChartDenominator τ hτ w s * ρ(w,s)) * a.2.val s
  by_cases h : 0 < s.re
  · rw [ite_eq_left h,(mem_sLocalZetaMatching liftχ(w) a).mp ha (show s.re ∈ I₀ from ⟨h,hs⟩),mul_assoc]
  · exact ite_eq_right h

/-- Paper: Theorem 6.1.1.1, p. 294. The finite principal parts at a candidate
are continuous functionals of the matching datum. An eventually regular
sequence of residual germs therefore has a regular limit. -/
private theorem regular_glued_of_tendsto (w : Ω) (a : ScalarPair) (f : ℕ → ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) (hf : ∀ i, f i ∈ sLocalZetaMatching liftχ(w))
    (ht : Tendsto f atTop (𝓝 a)) (z : ℂ) (he : ∀ᶠ i in atTop, regularGerm (Glued(w,f i)) z) :
    regularGerm (Glued(w,a)) z := by
  by_cases hp : 0 < z.re
  · have ha' := a.1.property.2.1.analyticOnNhd (isOpen_Ioi.preimage Complex.continuous_re) z hp
    refine ⟨_,((finiteChartDenominator_entire τ hτ w).analyticAt z).mul ha',?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hp)] with s hs
    exact ite_eq_left hs
  have hl : z.re < 1 := (le_of_not_gt hp).trans_lt zero_lt_one
  let C := fun s ↦ finiteChartDenominator τ hτ w s * ρ(w,s)
  have hC : MeromorphicAt C z := ((finiteChartDenominator_entire τ hτ w).analyticAt z).meromorphicAt.mul
    (sLocalRhoFactor_meromorphic liftχ(w) z)
  obtain ⟨n,hn⟩ := regular_product_iff_jets C z hC
  have hjet (b : ScalarPair) (hb : b ∈ sLocalZetaMatching liftχ(w)) :
      regularGerm (Glued(w,b)) z ↔ ∀ j < n, iteratedDeriv j b.2.val z = 0 :=
    (regular_glued_iff_left τ hτ w b hb z hl).trans
      (hn _ (b.2.property.2.1.analyticOnNhd (isOpen_Iio.preimage Complex.continuous_re) z hl))
  apply (hjet a ha).mpr
  intro j hj
  obtain ⟨L,hL⟩ := left_chart_jet z hl j
  rw [← hL]
  apply tendsto_nhds_unique_of_eventuallyEq (((L.continuous.comp continuous_snd).tendsto a).comp ht) tendsto_const_nhds
  filter_upwards [he] with i hi
  exact (hL _).trans ((hjet _ (hf i)).mp hi j hj)

section

private theorem highCorr_meromorphic (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) : Meromorphic (Glued(w,a)) := by
  intro z
  by_cases hz : 0 < z.re
  · refine (((finiteChartDenominator_entire τ hτ w).analyticAt z).mul
      (a.1.property.2.1.analyticOnNhd (isOpen_Ioi.preimage Complex.continuous_re) z hz)).meromorphicAt.congr ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hz)] with s hs
    exact (ite_eq_left hs).symm
  · have hl : z.re < 1 := (le_of_not_gt hz).trans_lt zero_lt_one
    refine ((((finiteChartDenominator_entire τ hτ w).analyticAt z).meromorphicAt.mul
      (sLocalRhoFactor_meromorphic liftχ(w) z)).mul
      (a.2.property.2.1.analyticOnNhd (isOpen_Iio.preimage Complex.continuous_re) z hl).meromorphicAt).congr ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage Complex.continuous_re).mem_nhds hl)] with s hs
    by_cases hp : 0 < s.re
    · rw [gluedArchData,ite_eq_left hp,(mem_sLocalZetaMatching liftχ(w) a).mp ha
        (show s.re ∈ I₀ from ⟨hp,hs⟩)]
      exact mul_assoc ..
    · exact (ite_eq_right hp).symm

end

section

/-- A meromorphic function bounded at large heights on a slightly larger strip
has only finitely many poles on the given strip. -/
private theorem highCorr_finite_poles {f : ℂ → ℂ} (hf : Meromorphic f) (l r : ℝ)
    (T C : ℝ) (hb : ∀ z : ℂ, z.re ∈ Icc (l-1) (r+1) → T ≤ |z.im| → ‖f z‖ ≤ C) :
    {z : ℂ | z.re ∈ Icc l r ∧ ¬regularGerm f z}.Finite := by
  let K := Metric.closedBall (0 : ℂ) (|l|+|r|+|T|)
  refine ((isCompact_closedBall (0 : ℂ) _).finite_sdiff_of_mem_codiscreteWithin
    ((show MeromorphicOn f K from fun z _ ↦ hf z).analyticAt_mem_codiscreteWithin)).subset ?_
  rintro z ⟨hz,hn⟩
  have him : |z.im| ≤ T := by
    by_contra! h
    have hu : ∀ᶠ s in 𝓝[≠] z, ‖f s‖ ≤ C := by
      have hr' : z.re ∈ Ioo (l-1) (r+1) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hr'),
        nhdsWithin_le_nhds ((isOpen_Ioi.preimage (continuous_abs.comp Complex.continuous_im)).mem_nhds h)]
        with s hs ht using hb s (Ioo_subset_Icc_self hs) ht.le
    have ho : meromorphicOrderAt f z < 0 := lt_of_not_ge fun h ↦
      hn ((hf z).meromorphicOrderAt_nonneg_iff.mp h)
    have ht := (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg ho)).eventually_gt_atTop C
    obtain ⟨s,hs,ht'⟩ := (hu.and ht).exists
    exact ht'.not_ge hs
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
      have hre : |z.re| ≤ |l|+|r| := abs_le.mpr
        ⟨by linarith [hz.1,neg_abs_le l,abs_nonneg r],by linarith [hz.2,le_abs_self r,abs_nonneg l]⟩
      linarith [le_abs_self T])
  · exact fun h ↦ hn ⟨f,h,EventuallyEq.rfl⟩

end

section

/-- Lift a scalar matching pair by the scalar range theorem of §4.4. -/
private theorem highCorr_scalar_test (χ : PontryaginDual Jₛ) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching (F := F) (S := S) χ) :
    ∃ f : tests, sLocalZetaPair χ (Submodule.Quotient.mk f) = a := by
  have h : a ∈ (sLocalZetaPair (F := F) (S := S) χ).range :=
    (sLocalZetaPair_range (F := F) (S := S) χ).ge ha
  refine h.elim fun y hy ↦ ?_
  let ω := χ.comp (⟨(sIdeleQuotientNorm F S).ker.subtype,continuous_subtype_val⟩ :
    (sIdeleQuotientNorm F S).ker →ₜ* Jₛ)
  refine (Submodule.Quotient.mk_surjective (p := (sLocalHomogeneousAdelicTheta F S ω).ker) y).elim fun f hf ↦ ?_
  exact ⟨f,(congrArg (sLocalZetaPair χ) hf).trans hy⟩

end

section

/-- The relative transform of a scalar representative agrees with the
prescribed pair at the chosen character. This puts that pair within the
scope of the finite-strip interpolation theorem. -/
private theorem highCorr_matching_coordinate (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) :
    ∃ b : pairs, b ∈ sLocalRelativeZetaMatching τ hτ ∧ pairAtCharacter w b = a := by
  refine (highCorr_scalar_test (F := F) (S := S) liftχ(w) a ha).elim fun f hf ↦ ?_
  let x : Θₛ := Submodule.Quotient.mk f
  exact ⟨Trel x,relativeZetaRange_le_matching τ hτ ⟨x,rfl⟩,
    ((existsUnique_sLocalRelativeZetaPair τ hτ).exists.choose_spec f w).trans hf⟩

end

section

/-- At a fixed character, the finite-strip construction supplies an interpolant
on any larger strip and a finite weighted bound on each chosen pair of lines. -/
private theorem highCorr_strip_model (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) (m N : ℕ) :
    (∃ C : ℝ, boundaryBound m N (Glued(w,a)) C) ∧
      ∃ g : ArchTest, ∀ z : ℂ, -((m : ℝ)+1/4) ≤ z.re →
        regularGerm (Glued(w,a - Mpair(w) g)) z := by
  classical
  refine (highCorr_matching_coordinate τ hτ w a ha).elim fun b hb ↦ ?_
  refine (relativePair_common_level b).elim fun V hx ↦ ?_
  refine hx.elim fun x he ↦ ?_
  have hcoord : dataAt(x,w) = a := (congrArg (pairAtCharacter w) he).trans hb.2
  let claim (c : ScalarPair) := (∃ C : ℝ, boundaryBound m N (Glued(w,c)) C) ∧
    ∃ g : ArchTest, ∀ z : ℂ, -((m:ℝ)+1/4) ≤ z.re → regularGerm (Glued(w,c - Mpair(w) g)) z
  change claim a
  apply Eq.mp (congrArg claim hcoord)
  by_cases hw : w ∈ Λ(V)
  · have hfg := (Group.fg_iff_subgroup_fg Λ(V)).mpr (sLocalRelativeCharacterLevel_fg V)
    refine (Group.fg_iff_nonempty_finite_generators.mp hfg).elim fun n hg ↦ ?_
    refine hg.elim fun gen ↦ ?_
    have hM := relative_multiplier_estimate τ hτ V gen
    refine (lowCluster_glued_boundary_seminorm τ hτ V gen hM m 0 N).elim fun B hB ↦ ?_
    refine (arch_low_cluster_tests τ hτ 0 continuous_const).elim fun m₀ hlow ↦ ?_
    let M := max m m₀
    refine (hlow M (le_max_right ..) V gen N 0).elim fun Q hQ ↦ ?_
    have hmatch : (x.1.val, x.2.val) ∈ sLocalRelativeZetaMatching τ hτ :=
      (congrArg (fun c : pairs ↦ c ∈ sLocalRelativeZetaMatching τ hτ) he).mpr hb.1
    have h := hQ.2 x hmatch ⟨w,hw⟩
    refine ⟨⟨_,hB.2 x ⟨w,hw⟩⟩,?_⟩
    refine h.2.elim fun u hg ↦ hg.elim fun g hd ↦ hd.elim fun d h ↦ ?_
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast (le_max_left m m₀)
    have hline : -((M : ℝ)+1/4) ≤ -((m : ℝ)+1/4) :=
      neg_le_neg (add_le_add hmM le_rfl)
    exact ⟨∑ i ∈ u, g i, fun z hz ↦ h.2.2 z (hline.trans hz)⟩
  · have hzero : dataAt(x,w) = 0 := Prod.ext
      (((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I₊
        isOpen_Ioi ordConnected_Ioi nonempty_Ioi x.1.val).mp x.1.property) w hw)
      (((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I₋
        isOpen_Iio ordConnected_Iio nonempty_Iio x.2.val).mp x.2.property) w hw)
    apply Eq.mpr (congrArg claim hzero)
    have he (z : ℂ) : Glued(w,(0 : ScalarPair)) z = 0 := (gluedValue τ hτ w z).map_zero
    refine ⟨⟨0,fun z _ ↦ by rw [he,norm_zero,mul_zero]⟩,0,?_⟩
    rw [map_zero,sub_zero]
    exact fun z _ ↦ ⟨0,analyticAt_const,Eventually.of_forall he⟩


end

section

private theorem highCorr_strip_finite (w : Ω) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w)) (l r : ℝ) (hl : l ≤ r) :
    {z : ℂ | z.re ∈ Icc l r ∧ ¬regularGerm (Glued(w,a)) z}.Finite := by
  let L := Subgroup.closure ({w} : Set Ω)
  have hfg : L.FG := L.fg_iff.mpr ⟨{w},rfl,finite_singleton _⟩
  obtain ⟨V,hV⟩ := sLocalRelativeCharacterLevel_cofinal L hfg
  let v : Λ(V) := ⟨w,hV (Subgroup.subset_closure (mem_singleton w))⟩
  have hΛ := (Group.fg_iff_subgroup_fg Λ(V)).mpr (sLocalRelativeCharacterLevel_fg V)
  refine (Group.fg_iff_nonempty_finite_generators.mp hΛ).elim fun n hg ↦ ?_
  refine hg.elim fun gen ↦ ?_
  obtain ⟨T,C,h⟩ := high_glued_decay τ hτ V gen (relative_multiplier_estimate τ hτ V gen) v a ha
    (l-1) (r+1) (by linarith) 0
  exact highCorr_finite_poles (highCorr_meromorphic τ hτ w a ha) l r T C
    (fun z hz ht ↦ by simpa only [pow_zero,one_mul] using h z hz ht)

end

section

private theorem highCorr_reg_mul {f h : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hf : regularGerm f z) : regularGerm (h*f) z := by
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨h*g,hh.mul hg,EventuallyEq.rfl.mul he⟩

end

section

private theorem highCorr_reg_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : regularGerm f z) (hg : regularGerm g z) : regularGerm (f+g) z := by
  obtain ⟨u,hu,heu⟩ := hf
  obtain ⟨v,hv,hev⟩ := hg
  exact ⟨u+v,hu.add hv,heu.add hev⟩

end

section

/-- List the finitely many poles with sufficiently many copies of each to
clear its entire principal part. -/
private theorem highCorr_pole_list (f : ℂ → ℂ) (hf : Meromorphic f) (U : Set ℂ)
    (hfin : {z ∈ U | ¬regularGerm f z}.Finite) :
    ∃ l : List ℂ, (∀ z ∈ l, z ∈ U ∧ ¬regularGerm f z) ∧
      ∀ z ∈ U, regularGerm (fun s ↦ (l.map (fun y ↦ s-y)).prod * f s) z := by
  classical
  let P := hfin.toFinset
  choose n hn using hf
  let l := P.toList.flatMap (fun z ↦ List.replicate (n z) z)
  refine ⟨l,?_,fun z hz ↦ ?_⟩
  · intro z h
    obtain ⟨y,hy,hz⟩ := List.mem_flatMap.mp h
    have he := (List.eq_of_mem_replicate hz)
    exact he.symm ▸ (hfin.mem_toFinset.mp (Finset.mem_toList.mp hy))
  have hol (l' : List ℂ) : Differentiable ℂ (fun s ↦ (l'.map (fun y ↦ s-y)).prod) := by
    induction l' with
    | nil => exact differentiable_const _
    | cons x xs ih => exact (differentiable_id.sub_const x).mul ih
  by_cases hr : regularGerm f z
  · exact highCorr_reg_mul ((hol l).analyticAt z) hr
  have hm : z ∈ P.toList := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr ⟨hz,hr⟩)
  obtain ⟨u,v,he⟩ := List.append_of_mem hm
  let rest := (u++v).flatMap (fun y ↦ List.replicate (n y) y)
  have heq (s : ℂ) : (l.map (fun y ↦ s-y)).prod * f s =
      (rest.map (fun y ↦ s-y)).prod * ((s-z)^(n z) • f s) := by
    dsimp only [l,rest]
    rw [he]
    simp only [List.flatMap_append,List.flatMap_cons,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate,smul_eq_mul]
    ring
  exact ⟨_,((hol rest).analyticAt z).mul (hn z),Eventually.of_forall heq⟩

end

section

/-- Subtracting a sufficiently small normalized dilate introduces one linear
factor in the residual transform. Repeat at the same point for a multiple
pole and divide the error budget between the successive subtractions. -/
private theorem highCorr_clear_list {E : Type*} [AddCommGroup E] (H : E → ℂ → ℂ)
    (small : E → ℝ → Prop) (hzero : ∀ e > (0:ℝ), small 0 e)
    (hadd : ∀ {u v e d}, small u e → small v d → small (u+v) (e+d))
    (sites : Set ℂ)
    (step : ∀ z ∈ sites, ∀ g : E, ∀ e > (0:ℝ), ∃ u : E, small u e ∧
      ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ∀ s, H (g-u) s = k s * (s-z) * H g s)
    (l : List ℂ) (hs : ∀ z ∈ l, z ∈ sites) (g : E) (e : ℝ) (he : 0 < e) :
    ∃ u : E, small u e ∧ ∃ k : ℂ → ℂ, Differentiable ℂ k ∧
      ∀ s, H (g-u) s = k s * ((l.map (fun z ↦ s-z)).prod * H g s) := by
  induction l generalizing g e with
  | nil => exact ⟨0,hzero e he,1,differentiable_const _,by simp⟩
  | cons z l ih =>
    obtain ⟨u,hu,k,hk,hstep⟩ := step z (hs z (List.mem_cons_self ..)) g (e/2) (half_pos he)
    obtain ⟨v,hv,k',hk',hlist⟩ := ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
      (g-u) (e/2) (half_pos he)
    have huv : small (u+v) e := by simpa only [add_halves] using hadd hu hv
    refine ⟨u+v,huv,k'*k,hk'.mul hk,fun s ↦ ?_⟩
    rw [← sub_sub,hlist,hstep]
    simp only [List.map_cons,List.prod_cons,Pi.mul_apply]
    ring

end

section

/-- Dilation by two on Euclidean space increases the order-n Schwartz seminorm
by at most the n-th power of the operator norm. -/
private theorem highCorr_seminorm_double {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : SchwartzMap E ℂ) (he : ∀ x, h x = g (x+x)) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n h ≤ 2^n * SchwartzMap.seminorm ℂ k n g := by
  let D : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E
  have hD : ‖D‖ ≤ 2 := (D.opNorm_le_bound (by norm_num) fun x ↦
    (norm_add_le x x).trans_eq (two_mul ‖x‖).symm)
  have hDx (x : E) : ‖x‖ ≤ ‖D x‖ := by
    change ‖x‖ ≤ ‖x+x‖
    rw [← two_smul ℝ x,norm_smul]
    norm_num
    linarith [norm_nonneg x]
  have hh : (h : E → ℂ) = (g : E → ℂ) ∘ D := funext he
  apply SchwartzMap.seminorm_le_bound ℂ k n h (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro x
  rw [hh,D.iteratedFDeriv_comp_right (g.smooth n) x le_rfl]
  have hd := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ n g (D x)) (fun _ ↦ D))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
  calc
    _ ≤ ‖D x‖^k * (‖iteratedFDeriv ℝ n g (D x)‖ * 2^n) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDx x) k)
        (hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD n) (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    _ = 2^n * (‖D x‖^k * ‖iteratedFDeriv ℝ n g (D x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k n g _) (by positivity)

end

section

/-- The idele which doubles every Euclidean coordinate and fixes the finite
coordinates has S-norm strictly greater than one. -/
private theorem highCorr_doubling_idele :
    ∃ u : (SAdeleRing F S)ˣ, u.val.1 = 2 ∧ u.val.2 = 1 ∧
      1 < (((sIdeleNorm F S u).val : ℝ≥0) : ℝ) := by
  classical
  have ht' (v : InfinitePlace F) : ‖(2 : v.Completion)‖ = 2 := by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _,
      map_ofNat]
    norm_num
  let t (v : InfinitePlace F) : v.Completionˣ := Units.mk0 2 (norm_ne_zero_iff.mp ((ht' v).trans_ne (by norm_num)))
  let u : (SAdeleRing F S)ˣ := (ContinuousMulEquiv.prodUnits _ _).symm
    ((ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))).symm t,1)
  refine ⟨u,rfl,rfl,?_⟩
  have ht (v : InfinitePlace F) : ‖u.val.1 v‖ = 2 := ht' v
  have he : (((sIdeleNorm F S u).val : ℝ≥0) : ℝ) =
      (∏ v : InfinitePlace F, ‖u.val.1 v‖ ^ v.mult) * ∏ v : S, ‖u.val.2 v‖ := by
    simp [sIdeleNorm,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,MonoidHom.pow_apply,
      Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_map,NNReal.coe_mul,NNReal.coe_prod,NNReal.coe_pow]
  rw [he]
  simp only [ht,show ∀ v : S, u.val.2 v = 1 from fun _ ↦ rfl,norm_one,Finset.prod_const_one,mul_one]
  rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  exact one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'

end

section

private theorem highCorr_tensor_value (w : Ω) (g : ArchTest) (x : SAdeleRing F S) :
    finiteTemplateTest τ hτ w g (Multiplicative.ofAdd x) =
      g (Multiplicative.ofAdd x.1) * ∏ v : S, finiteStandardGaussian v.val
        (sLocalFiniteRestriction v (twist(liftχ(w),0))) (Multiplicative.ofAdd (x.2 v)) :=
  (sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec g _ x

end

section

private theorem highCorr_translate (w : Ω) (u : (SAdeleRing F S)ˣ) (g h : ArchTest)
    (he : finiteTemplateTest τ hτ w h = schwartzBruhatUnitTranslate u (finiteTemplateTest τ hτ w g)) (s : ℂ) :
    Glued(w,Mpair(w) h) s = twist(liftχ(w),s) (QuotientGroup.mk u) * Glued(w,Mpair(w) g) s := by
  let b (g : ArchTest) := sLocalZetaPair liftχ(w) (Submodule.Quotient.mk (finiteTemplateTest τ hτ w g))
  have hb (g : ArchTest) : Mpair(w) g = b g :=
    (existsUnique_sLocalRelativeZetaPair τ hτ).exists.choose_spec _ w
  let pair (f : tests) := sLocalZetaPair liftχ(w) (Submodule.Quotient.mk f)
  have hpair : b h = pair (schwartzBruhatUnitTranslate u (finiteTemplateTest τ hτ w g)) := congrArg pair he
  have H := sLocalZetaPair_translate liftχ(w) u (finiteTemplateTest τ hτ w g)
  rw [hb,hb]
  by_cases hpos : 0 < s.re
  · simp only [gluedArchData,ite_eq_left hpos]
    have heq : (b h).1.val s = twist(liftχ(w),s) (QuotientGroup.mk u) * (b g).1.val s := by
      rw [hpair]
      exact H.1 hpos
    rw [heq,mul_left_comm]
  · simp only [gluedArchData,ite_eq_right hpos]
    have heq : (b h).2.val s = twist(liftχ(w),s) (QuotientGroup.mk u) * (b g).2.val s := by
      rw [hpair]
      exact H.2 ((le_of_not_gt hpos).trans_lt zero_lt_one)
    rw [heq,mul_left_comm]

end

section

/-- Doubling all archimedean coordinates multiplies the glued Mellin
transform by an entire function of modulus T to the power −Re(s).
The base T is independent of the character. -/
private theorem highCorr_dilation :
    ∃ (D : ArchTest → ArchTest) (T : ℝ), 1 < T ∧
      (∀ (g : ArchTest) (x : InfiniteAdeleRing F), D g (Multiplicative.ofAdd x) =
        g (Multiplicative.ofAdd (x+x))) ∧
      ∀ w : Ω, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, ‖L s‖ = T ^ (-s.re)) ∧
        ∀ g s, Glued(w,Mpair(w) (D g)) s = L s * Glued(w,Mpair(w) g) s := by
  obtain ⟨u,hu,hf,hT⟩ := highCorr_doubling_idele (F := F) (S := S)
  let v := Units.map (RingHom.fst (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)).toMonoidHom u
  let D (g : ArchTest) := schwartzBruhatUnitTranslate v⁻¹ g
  have hD (g : ArchTest) (x : InfiniteAdeleRing F) :
      D g (Multiplicative.ofAdd x) = g (Multiplicative.ofAdd (x+x)) := by
    apply (schwartzBruhatUnitTranslate_apply v⁻¹ g x).trans
    exact congrArg (fun y ↦ g (Multiplicative.ofAdd y)) (by rw [inv_inv, show v.val = 2 from hu, two_mul])
  let T : ℝ := (sIdeleNorm F S u).val
  let U := (QuotientGroup.mk u⁻¹ : Jₛ)
  have hbase : (((mₛ U).val : ℝ≥0) : ℝ) = T⁻¹ := by
    change ((((sIdeleQuotientNorm F S) (QuotientGroup.mk u⁻¹)).val : ℝ≥0) : ℝ) = _
    rw [sIdeleQuotientNorm_mk,map_inv]
    rw [Units.val_inv_eq_inv_val,NNReal.coe_inv]
  have hpos : 0 < T⁻¹ := inv_pos.mpr (zero_lt_one.trans hT)
  refine ⟨D,T,hT,hD,fun w ↦ ⟨fun s ↦ twist(liftχ(w),s) U,?_,?_,fun g s ↦ ?_⟩⟩
  · change Differentiable ℂ (fun s : ℂ ↦ (liftχ(w) U : ℂ) * ((((mₛ U).val : ℝ≥0) : ℝ) : ℂ)^s)
    rw [hbase]
    exact (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).const_mul _
  · intro s
    change ‖(liftχ(w) U : ℂ) * ((((mₛ U).val : ℝ≥0) : ℝ) : ℂ)^s‖ = _
    rw [hbase,norm_mul,Circle.norm_coe,one_mul,Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Real.inv_rpow (zero_lt_one.trans hT).le,Real.rpow_neg (zero_lt_one.trans hT).le]
  · apply highCorr_translate
    apply Subtype.ext
    funext x
    change finiteTemplateTest τ hτ w (D g) (Multiplicative.ofAdd x.toAdd) =
      schwartzBruhatUnitTranslate u⁻¹ (finiteTemplateTest τ hτ w g) (Multiplicative.ofAdd x.toAdd)
    rw [schwartzBruhatUnitTranslate_apply,inv_inv,highCorr_tensor_value,highCorr_tensor_value,hD]
    have heq : (u.val*x.toAdd).1 = x.toAdd.1+x.toAdd.1 := by rw [Prod.fst_mul,hu,two_mul]
    have hfin : (u.val*x.toAdd).2 = x.toAdd.2 := by rw [Prod.snd_mul,hf,one_mul]
    rw [heq,hfin]

end

section

/-- Finite squares of the ordinary mixed-coordinate Schwartz seminorms
exhaust the defining family. They also give explicit bounds for iteration
of the Euclidean dilation. -/
private theorem highCorr_seminorm_family (D : ArchTest → ArchTest)
    (hD : ∀ (g : ArchTest) (x : InfiniteAdeleRing F), D g (Multiplicative.ofAdd x) =
      g (Multiplicative.ofAdd (x+x))) :
    ∃ P : ℕ → Seminorm ℂ ArchTest, Monotone P ∧
      (∀ i, Continuous (P i)) ∧
      (∀ q : Seminorm ℂ ArchTest, Continuous q →
        ∃ i : ℕ, ∃ C : ℝ≥0, ∀ g, q g ≤ C * P i g) ∧
      ∀ i k g, P i (D^[k] g) ≤ (2^i)^k * P i g := by
  classical
  let E := mixedEmbedding.mixedSpace F
  obtain ⟨J,hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let s := schwartzSeminormFamily ℂ E ℂ
  let B (i : ℕ) : Finset (ℕ × ℕ) := Finset.Iic (i,i)
  let P (i : ℕ) := ((B i).sup s).comp J.symm.toLinearMap
  have hmono : Monotone P := by
    intro i j hij g
    exact (Finset.sup_mono (f := s) (Finset.Iic_subset_Iic.mpr (show (i,i) ≤ (j,j) from ⟨hij,hij⟩))) (J.symm g)
  have HD (g : ArchTest) (x : E) : J.symm (D g) x = J.symm g (x+x) := by
    let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
    have he (h : ArchTest) (y : E) : J.symm h y = h (Multiplicative.ofAdd (e.symm y)) := by
      simpa only [e,J.apply_symm_apply,RingEquiv.apply_symm_apply] using (hJ (J.symm h) (e.symm y)).symm
    rw [he,he,hD,e.symm.map_add]
  have hdup (i : ℕ) (g : ArchTest) : P i (D g) ≤ 2^i * P i g := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg (by positivity) (apply_nonneg _ _))
    intro j hj
    have hji : j ≤ (i,i) := Finset.mem_Iic.mp hj
    have hd := highCorr_seminorm_double (J.symm g) (J.symm (D g)) (HD g) j.1 j.2
    exact hd.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hji.2)
      (Seminorm.le_finset_sup_apply (p := s) (x := J.symm g) hj) (apply_nonneg _ _) (by positivity))
  refine ⟨P,hmono,fun i ↦ ((schwartz_withSeminorms ℂ E ℂ).continuous_finsetSup_seminorm (B i)).comp
    J.symm.continuous,?_,?_⟩
  · intro q hq
    obtain ⟨u,C,_,hu⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
      (q.comp J.toLinearMap) (hq.comp J.continuous)
    let i := u.sup fun j ↦ max j.1 j.2
    have hsub : u ⊆ B i := fun j hj ↦ Finset.mem_Iic.mpr
      (show j ≤ (i,i) from ⟨(le_max_left j.1 j.2).trans (Finset.le_sup (f := fun j ↦ max j.1 j.2) hj),
        (le_max_right j.1 j.2).trans (Finset.le_sup (f := fun j ↦ max j.1 j.2) hj)⟩)
    refine ⟨i,C,fun g ↦ ?_⟩
    have h : q (J (J.symm g)) ≤ C * u.sup s (J.symm g) := hu (J.symm g)
    rw [J.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((Finset.sup_mono (f := s) hsub) (J.symm g)) C.2)
  · intro i k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      exact (hdup i _).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (mul_assoc ..).symm)

end

section

/-- Normalize the k-fold dilation by its Mellin multiplier at z. Its size in
the chosen Schwartz seminorm and on both outer lines tends to zero. The
difference from the original test has an extra factor s-z in its transform. -/
private theorem highCorr_shrink {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : E →ₗ[ℂ] (ℂ → ℂ)) (D : E → E) (T : ℝ) (hT : 1 < T)
    (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hnorm : ∀ s : ℂ, ‖L s‖ = T^(-s.re))
    (hD : ∀ g s, H (D g) s = L s * H g s)
    (p : Seminorm ℂ E) (d m N : ℕ)
    (hp : ∀ g, ∃ C ≥ (0:ℝ), ∀ k, p (D^[k] g) ≤ C * (T^d)^k)
    (hlines : ∀ g, ∃ B : ℝ, boundaryBound m N (H g) B)
    (z : ℂ) (hz : z.re < -((m:ℝ)+1/4)) (hd : z.re < -(d:ℝ))
    (g : E) (e : ℝ) (he : 0 < e) :
    ∃ u : E, (p u ≤ e ∧ boundaryBound m N (H u) e) ∧
      ∃ K : ℂ → ℂ, Differentiable ℂ K ∧ ∀ s, H (g-u) s = K s * (s-z) * H g s := by
  obtain ⟨C,hC,hp'⟩ := hp g
  obtain ⟨B,hB⟩ := hlines g
  have ht : 0 < T := zero_lt_one.trans hT
  let A := T ^ ((m:ℝ)+1/4)
  have hA : 0 < A := Real.rpow_pos_of_pos ht _
  have hz' : 0 < ‖L z‖ := (hnorm z) ▸ Real.rpow_pos_of_pos ht _
  have hs (R B : ℝ) (hR : 0 ≤ R) (hr : R < ‖L z‖) :
      ∀ᶠ k : ℕ in atTop, (R/‖L z‖)^k * B ≤ e := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR hz'.le) ((div_lt_one hz').mpr hr)).mul_const B
    rw [zero_mul] at h
    exact (h.eventually_lt_const he).mono fun _ hk ↦ hk.le
  have hsmall := hs (T^d) C (pow_nonneg ht.le _) (by
    rw [hnorm,← Real.rpow_natCast]
    exact (Real.rpow_lt_rpow_left_iff hT).mpr (by linarith))
  have hline := hs A B hA.le (by rw [hnorm]; exact (Real.rpow_lt_rpow_left_iff hT).mpr (by linarith))
  obtain ⟨k,hk₁,hk₂⟩ := (hsmall.and hline).exists
  let c : ℂ := (L z ^ k)⁻¹
  let u := c • D^[k] g
  have hc : ‖c‖ = (‖L z‖^k)⁻¹ := by rw [norm_inv,norm_pow]
  have hu (s : ℂ) : H u s = (c * (L s)^k) * H g s := by
    have hi (i : ℕ) : H (D^[i] g) s = (L s)^i * H g s := by
      induction i with
      | zero => simp
      | succ i ih => rw [Function.iterate_succ_apply',hD,ih,pow_succ',mul_assoc]
    rw [show H u s = c * H (D^[k] g) s from congrFun (H.map_smul c _) s,hi,mul_assoc]
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · change p (c • D^[k] g) ≤ e
    rw [map_smul_eq_mul,hc]
    refine (mul_le_mul_of_nonneg_left (hp' k) (by positivity)).trans (le_trans (le_of_eq ?_) hk₁)
    rw [div_pow,div_eq_mul_inv]
    ring
  · intro s hσ
    have hls : ‖L s‖ ≤ A := by
      rw [hnorm]
      apply (Real.rpow_le_rpow_left_iff hT).mpr
      rcases hσ with h | h <;> rw [h] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hu,norm_mul,norm_mul,norm_pow,hc]
    calc
      _ = (‖L s‖/‖L z‖)^k * ((1+|s.im|)^N * ‖H g s‖) := by rw [div_pow,div_eq_mul_inv]; ring
      _ ≤ (A/‖L z‖)^k * B := mul_le_mul
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hls hz'.le) _)
        (hB s hσ) (by positivity) (by positivity)
      _ ≤ e := hk₂
  · let M (s : ℂ) := 1 - c*(L s)^k
    have hM : Differentiable ℂ M := (differentiable_const 1).sub ((hL.pow k).const_mul c)
    have hMz : M z = 0 := sub_eq_zero.mpr (inv_mul_cancel₀ (pow_ne_zero _ (norm_pos_iff.mp hz'))).symm
    refine ⟨dslope M z,fun s ↦ ((hM.analyticAt s).dslope z).differentiableAt,fun s ↦ ?_⟩
    have heq := sub_smul_dslope_of_zero hMz s
    change (s-z)*dslope M z s = M s at heq
    rw [mul_comm (dslope M z s),heq,map_sub,Pi.sub_apply,hu]
    dsimp only [M]
    ring

end

section

private theorem highCorr_reg_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : regularGerm f z) (hg : regularGerm g z) : regularGerm (f-g) z := by
  obtain ⟨u,hu,heu⟩ := hf
  obtain ⟨v,hv,hev⟩ := hg
  exact ⟨u-v,hu.sub hv,heu.sub hev⟩

end

section

/-- A finite-strip model and sufficiently small normalized dilates of it
give the same principal parts throughout the strip. -/
private theorem highCorr_small_model {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : E →ₗ[ℂ] (ℂ → ℂ)) (f : ℂ → ℂ) (g : E) (hg : Meromorphic (H g))
    (l r : ℝ) (hf : ∀ z : ℂ, r ≤ z.re → regularGerm f z)
    (hmodel : ∀ z : ℂ, l ≤ z.re → regularGerm (f-H g) z)
    (hfin : {z : ℂ | z.re ∈ Icc l r ∧ ¬regularGerm (H g) z}.Finite)
    (small : E → ℝ → Prop) (hzero : ∀ e > (0:ℝ), small 0 e)
    (hadd : ∀ {u v e d}, small u e → small v d → small (u+v) (e+d))
    (step : ∀ z : ℂ, z.re < r → ∀ v : E, ∀ e > (0:ℝ), ∃ u : E, small u e ∧
      ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ∀ s, H (v-u) s = k s * (s-z) * H v s)
    (e : ℝ) (he : 0 < e) :
    ∃ u : E, small u e ∧ ∀ z : ℂ, l ≤ z.re → regularGerm (f-H u) z := by
  let U := {z : ℂ | l ≤ z.re}
  have hleft (z : ℂ) (hz : z ∈ U) (hn : ¬ regularGerm (H g) z) : z.re < r := by
    by_contra! hr
    exact hn (sub_sub_cancel f (H g) ▸ highCorr_reg_sub (hf z hr) (hmodel z hz))
  have hfinite : {z ∈ U | ¬regularGerm (H g) z}.Finite :=
    hfin.subset fun z h ↦ ⟨⟨h.1,(hleft z h.1 h.2).le⟩,h.2⟩
  obtain ⟨roots,hroots,hregular⟩ := highCorr_pole_list (H g) hg U hfinite
  obtain ⟨u,hu,k,hk,htransform⟩ := highCorr_clear_list H small hzero @hadd
    {z : ℂ | z.re < r} step roots (fun z hz ↦ hleft z (hroots z hz).1 (hroots z hz).2) g e he
  refine ⟨u,hu,fun z hz ↦ ?_⟩
  have hr : regularGerm (H (g-u)) z := by
    rw [show H (g-u) = k * (fun s ↦ (roots.map (fun y ↦ s-y)).prod * H g s) from funext htransform]
    exact highCorr_reg_mul (hk.analyticAt z) (hregular z hz)
  have h := highCorr_reg_add (hmodel z hz) hr
  rwa [map_sub,sub_add_sub_cancel] at h

end

section

/-- Move the line of regularity to the left from r to M. Only poles of the
finite-strip interpolant to the left of the old line require correction. -/
private theorem highCorr_extend (D : ArchTest → ArchTest) (T : ℝ) (hT : 1 < T)
    (w : Ω) (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hnorm : ∀ s : ℂ, ‖L s‖ = T^(-s.re))
    (hD : ∀ g s, Glued(w,Mpair(w) (D g)) s = L s * Glued(w,Mpair(w) g) s)
    (p : Seminorm ℂ ArchTest) (d m N : ℕ)
    (hp : ∀ g, ∃ C ≥ (0:ℝ), ∀ k, p (D^[k] g) ≤ C * (T^d)^k)
    (r M : ℕ) (hm : m ≤ r) (hd : d ≤ r) (hM : r ≤ M)
    (a : ScalarPair) (ha : a ∈ sLocalZetaMatching liftχ(w))
    (hr : ∀ z : ℂ, -((r:ℝ)+1/4) ≤ z.re → regularGerm (Glued(w,a)) z)
    (e : ℝ) (he : 0 < e) :
    ∃ u : ArchTest, (p u ≤ e ∧ boundaryBound m N (Glued(w,Mpair(w) u)) e) ∧
      ∀ z : ℂ, -((M:ℝ)+1/4) ≤ z.re → regularGerm (Glued(w,a-Mpair(w) u)) z := by
  let A : ScalarPair →ₗ[ℂ] (ℂ → ℂ) := LinearMap.pi fun z ↦ (gluedValue τ hτ w z).toLinearMap
  let H := A.comp (Mpair(w))
  let small (g : ArchTest) (b : ℝ) := p g ≤ b ∧ boundaryBound m N (H g) b
  have hzero (b : ℝ) (hb : 0 < b) : small 0 b := by
    refine ⟨(map_zero p).trans_le hb.le,fun z _ ↦ ?_⟩
    rw [map_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact hb.le
  have hadd {u v : ArchTest} {b c : ℝ} (hu : small u b) (hv : small v c) : small (u+v) (b+c) := by
    refine ⟨(map_add_le_add p _ _).trans (add_le_add hu.1 hv.1),fun s h ↦ ?_⟩
    rw [map_add,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hu.2 s h) (hv.2 s h)
  have sub (g : ArchTest) : A (a-Mpair(w) g) = A a-H g := A.map_sub ..
  have hmatch (g : ArchTest) := templatePair_matching τ hτ w g
  have lines (g : ArchTest) : ∃ B, boundaryBound m N (H g) B :=
    (highCorr_strip_model τ hτ w _ (hmatch g) m N).1
  obtain ⟨g,hg⟩ := (highCorr_strip_model τ hτ w a ha M N).2
  have hmodel (z : ℂ) (hz : -((M:ℝ)+1/4) ≤ z.re) : regularGerm (A a-H g) z := sub g ▸ hg z hz
  have leMR : -((M:ℝ)+1/4) ≤ -((r:ℝ)+1/4) := by linarith [show (r:ℝ) ≤ M from by exact_mod_cast hM]
  have step (z : ℂ) (hz : z.re < -((r:ℝ)+1/4)) :=
    highCorr_shrink H D T hT L hL hnorm hD p d m N hp lines z
      (by linarith [show (m:ℝ) ≤ r from by exact_mod_cast hm])
      (by linarith [show (d:ℝ) ≤ r from by exact_mod_cast hd])
  obtain ⟨u,hu,hreg⟩ := highCorr_small_model H (A a) g (highCorr_meromorphic τ hτ w _ (hmatch g))
    _ _ hr hmodel (highCorr_strip_finite τ hτ w _ (hmatch g) _ _ leMR)
    small hzero @hadd step e he
  exact ⟨u,hu,fun z hz ↦ (congrArg (fun f ↦ regularGerm f z) (sub u)).mpr (hreg z hz)⟩

end

section

/-- Choose each correction for the current residual. The half-planes of
regularity exhaust the plane, so every finite principal part stabilizes. -/
private theorem highCorr_partial_sums {E A : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup A] [Module ℂ A] (M : E →ₗ[ℂ] A) (W : Submodule ℂ A)
    (hM : ∀ g, M g ∈ W) (good : ℕ → A → Prop) (small : ℕ → E → Prop)
    (step : ∀ i a, a ∈ W → good i a → ∃ u, small i u ∧ good (i+1) (a-M u))
    (a : A) (ha : a ∈ W) (hg : good 0 a) :
    ∃ t : ℕ → E, (∀ i, small i (t i)) ∧ ∀ i, good i (a-M (∑ j ∈ Finset.range i, t j)) := by
  let B (i : ℕ) := {x : A // x ∈ W ∧ good i x}
  let term (i : ℕ) (x : B i) := (step i x.val x.property.1 x.property.2).choose
  have ht (i : ℕ) (x : B i) := (step i x.val x.property.1 x.property.2).choose_spec
  let advance (i : ℕ) (x : B i) : B (i+1) := ⟨x.val-M (term i x),
    W.sub_mem x.property.1 (hM _),(ht i x).2⟩
  let x (i : ℕ) : B i := Nat.rec (motive := B) ⟨a,ha,hg⟩ advance i
  let t (i : ℕ) := term i (x i)
  have hx (i : ℕ) : (x i).val = a - M (∑ j ∈ Finset.range i, t j) := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      change (x i).val-M (t i) = _
      rw [ih,Finset.sum_range_succ,map_add,sub_sub]
  exact ⟨t,fun i ↦ (ht i (x i)).1,fun i ↦ hx i ▸ (x i).property.2⟩

end

/-- Paper: Theorem 6.1.1.1, p. 294. Shrink the one-point cutoff
monomials in decreasing order of principal-part order. The prescribed
seminorm and two line bounds have summable budgets. At every candidate the finite partial sums eventually have all the
prescribed coefficients. -/
private theorem arch_high_corrections (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (N : ℕ) (w : Ω) (a : ScalarPair),
      a ∈ sLocalZetaMatching liftχ(w) →
      (∀ z : ℂ, -((m : ℝ) + 1/4) ≤ z.re → regularGerm (Glued(w,a)) z) →
      ∀ ε > (0 : ℝ), ∃ (t : ℕ → ArchTest) (b : ℕ → ℝ), Summable b ∧
        ∑' j, b j ≤ ε ∧ (∀ j, p (t j) ≤ b j ∧ boundaryBound m N (Glued(w,Mpair(w) (t j))) (b j)) ∧
        (∀ q : Seminorm ℂ ArchTest, Continuous q → ∃ C : ℝ, ∀ᶠ j in atTop, q (t j) ≤ C*b j) ∧
        ∀ z : ℂ, ∀ᶠ n in atTop,
          regularGerm (Glued(w,a - Mpair(w) (∑ i ∈ Finset.range n, t i))) z := by
  classical
  obtain ⟨D,T,hT,hD,htransform⟩ := highCorr_dilation τ hτ
  obtain ⟨P,hmono,_,hdom,hiter⟩ := highCorr_seminorm_family D hD
  obtain ⟨i₀,C,hpC⟩ := hdom p hp
  let Q (i : ℕ) := (C+1) • P (i₀+i)
  have hQ (i : ℕ) (g : ArchTest) : p g ≤ Q i g := by
    refine (hpC g).trans ?_
    change (C:ℝ) * P i₀ g ≤ ((C:ℝ)+1) * P (i₀+i) g
    exact mul_le_mul (by linarith) (hmono (Nat.le_add_right ..) g) (apply_nonneg _ _) (by positivity)
  choose d hd using fun i : ℕ ↦ pow_unbounded_of_one_lt ((2:ℝ)^(i₀+i)) hT
  have hbound (i : ℕ) (g : ArchTest) : ∃ c ≥ (0:ℝ), ∀ k, Q i (D^[k] g) ≤ c*(T^(d i))^k := by
    refine ⟨Q i g,apply_nonneg _ _,fun k ↦ ?_⟩
    change ((C:ℝ)+1) * P (i₀+i) (D^[k] g) ≤ _
    calc
      _ ≤ ((C:ℝ)+1)*((2^(i₀+i))^k * P (i₀+i) g) := mul_le_mul_of_nonneg_left (hiter _ k g) (by positivity)
      _ = Q i g * (2^(i₀+i))^k := by change _ = (((C:ℝ)+1)*P (i₀+i) g)*_; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hd i).le k) (apply_nonneg _ _)
  refine ⟨d 0,fun m hm N w a ha hr ε hε ↦ ?_⟩
  obtain ⟨L,hL,hnorm,hscale⟩ := htransform w
  -- At stage i the old line already allows the next Schwartz seminorm.
  let r (i : ℕ) := max m ((Finset.range (i+1)).sup d) + i
  have hdi (i : ℕ) : d i ≤ r i :=
    (Finset.le_sup (f := d) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
      ((le_max_right ..).trans (Nat.le_add_right ..))
  have hmi (i : ℕ) : m+i ≤ r i := Nat.add_le_add_right (le_max_left ..) i
  have hnext (i : ℕ) : r i ≤ r (i+1) := Nat.add_le_add
    (max_le_max_left _ (Finset.sup_mono (f := d) (Finset.range_mono (Nat.le_succ (i+1))))) (Nat.le_succ _)
  have hr0 : r 0 = m := by simp [r,Finset.range_one,max_eq_left hm]
  let good (i : ℕ) (x : ScalarPair) := ∀ z : ℂ, -((r i:ℝ)+1/4) ≤ z.re → regularGerm (Glued(w,x)) z
  let b (i : ℕ) := ε/2/2^i
  let small (i : ℕ) (g : ArchTest) := Q i g ≤ b i ∧ boundaryBound m N (Glued(w,Mpair(w) g)) (b i)
  have step (i : ℕ) (x : ScalarPair) (hx : x ∈ sLocalZetaMatching liftχ(w)) (h : good i x) :
      ∃ g : ArchTest, small i g ∧ good (i+1) (x-Mpair(w) g) :=
    highCorr_extend τ hτ D T hT w L hL hnorm hscale (Q i) (d i) m N (hbound i)
      (r i) (r (i+1)) ((Nat.le_add_right m i).trans (hmi i)) (hdi i) (hnext i) x hx h (b i)
      (by dsimp [b]; positivity)
  have hg0 : good 0 a := by simpa only [good,hr0] using hr
  obtain ⟨t,ht,hg⟩ := highCorr_partial_sums (Mpair(w)) _ (templatePair_matching τ hτ w)
    good small step a ha hg0
  refine ⟨t,b,summable_geometric_two' ε,(tsum_geometric_two' ε).le,
    fun i ↦ ⟨(hQ i _).trans (ht i).1,(ht i).2⟩,?_,?_⟩
  · intro q hq
    obtain ⟨j,c,hc⟩ := hdom q hq
    refine ⟨c,?_⟩
    filter_upwards [eventually_ge_atTop j] with i hi
    apply (hc _).trans
    apply mul_le_mul_of_nonneg_left _ c.2
    refine ((hmono (hi.trans (Nat.le_add_left i i₀))) _).trans (le_trans ?_ (ht i).1)
    change P (i₀+i) (t i) ≤ ((C:ℝ)+1) * P (i₀+i) (t i)
    exact le_mul_of_one_le_left (apply_nonneg _ _) (le_add_of_nonneg_left C.2)
  · intro z
    obtain ⟨j,hj⟩ := exists_nat_gt (-z.re)
    filter_upwards [eventually_ge_atTop j] with i hi
    apply hg i z
    have hji : (j : ℝ) ≤ r i := by exact_mod_cast hi.trans ((Nat.le_add_left i m).trans (hmi i))
    linarith

/-- Paper: Theorem 6.1.1.1, p. 294. At the remaining points shrink one
cutoff after fixing the leading coefficient, then correct the lower orders.
Summable budgets give a Schwartz sum small in p and on the two lines.
The residual germ is regular at every candidate. -/
private theorem arch_high_interpolant (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (N : ℕ) (w : Ω) (a : ScalarPair),
      a ∈ sLocalZetaMatching liftχ(w) →
      (∀ z : ℂ, -((m : ℝ) + 1/4) ≤ z.re → regularGerm (Glued(w,a)) z) →
      ∀ ε > (0 : ℝ), ∃ g : ArchTest, p g ≤ ε ∧
        boundaryBound m N (Glued(w,Mpair(w) g)) ε ∧
        (∀ z, regularGerm (Glued(w,a - Mpair(w) g)) z) ∧
        ∃ (terms : ℕ → ArchTest) (b : ℕ → ℝ), HasSum terms g ∧ Summable b ∧
          ∑' j, b j ≤ ε ∧ ∀ j, p (terms j) ≤ b j ∧
            boundaryBound m N (Glued(w,Mpair(w) (terms j))) (b j) := by
  obtain ⟨m₀,hm⟩ := arch_high_corrections τ hτ p hp
  refine ⟨m₀,fun m h N w a ha hr ε he ↦ ?_⟩
  obtain ⟨t,b,hb,hε,hterm,hseminorm,hjet⟩ := hm m h N w a ha hr ε he
  let : T2Space (Multiplicative (InfiniteAdeleRing F)) := inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  let : LocallyCompactSpace (Multiplicative (InfiniteAdeleRing F)) := InfiniteAdeleRing.locallyCompactSpace F
  let : CompleteSpace ArchTest := schwartzBruhat_complete
  have hs := (summable_with_budgets hb hseminorm).hasSum
  refine ⟨_,(seminorm_sum_le_budget p hp hs hb (fun i ↦ (hterm i).1)).trans hε,?_,?_,t,b,hs,hb,hε,hterm⟩
  · intro z hz
    exact (boundaryBound_series τ hτ m N w hs hb (fun i ↦ (hterm i).2) z hz).trans hε
  · intro z
    let W := sLocalZetaMatching liftχ(w)
    have hmatch (g : ArchTest) : a - Mpair(w) g ∈ W := W.sub_mem ha (templatePair_matching τ hτ w g)
    have hM : Continuous (Mpair(w)) := (pairAtCharacter w).continuous.comp ((Trel).continuous.comp
      ((sLocalAdelicTheta F S).ker.continuous_mkQ.comp (finiteTemplate_continuous τ hτ w)))
    exact regular_glued_of_tendsto τ hτ w _ _ (hmatch _) (fun i ↦ hmatch _)
      (tendsto_const_nhds.sub (hM.continuousAt.tendsto.comp hs.tendsto_sum_nat)) z (hjet z)

/-- After all principal parts have been removed, the regular germs have a
single entire representative. Normalization fills their removable values. -/
private theorem entire_of_regular_germs (f : ℂ → ℂ) (hf : ∀ z, regularGerm f z) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ z, R =ᶠ[𝓝[≠] z] f := by
  have hm : MeromorphicOn f univ := by
    intro z _
    obtain ⟨h,hh,he⟩ := hf z
    exact (MeromorphicAt.meromorphicAt_congr he).mpr hh.meromorphicAt
  let R := toMeromorphicNFOn f univ
  have hn (z : ℂ) : MeromorphicNFAt R z := meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
  have he (z : ℂ) : R =ᶠ[𝓝[≠] z] f := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  refine ⟨R,fun z ↦ ?_,he⟩
  obtain ⟨h,hh,hfh⟩ := hf z
  have heq := ((hn z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hh.meromorphicNFAt).mp ((he z).trans hfh)
  exact (hh.congr heq.symm).differentiableAt

private theorem regular_glued_right (w : Ω) (a : ScalarPair) (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (he : ∀ z, R =ᶠ[𝓝[≠] z] Glued(w,a)) (z : ℂ) (hz : 0 < z.re) : R z = Glued(w,a) z := by
  have hpos : ∀ᶠ u : ℂ in 𝓝 z, 0 < u.re := (isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hz
  have heq : Glued(w,a) =ᶠ[𝓝 z] fun u ↦ finiteChartDenominator τ hτ w u * a.1.val u :=
    hpos.mono fun _ h ↦ ite_eq_left h
  have ha := a.1.property.2.1.analyticOnNhd (isOpen_Ioi.preimage Complex.continuous_re) z hz
  have hc := ((finiteChartDenominator_entire τ hτ w z).continuousAt.mul ha.continuousAt).congr heq.symm
  exact (((hR z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).mp (he z)).eq_of_nhds

/-- A bound for the regular representative sufficiently high on each strip
passes through removable values by continuity. The remaining compact
rectangle supplies a bound at the low heights. -/
private theorem entire_bergman_of_high_bounds (R f : ℂ → ℂ) (hR : Differentiable ℂ R)
    (he : ∀ z, R =ᶠ[𝓝[≠] z] f)
    (hh : ∀ l r : ℝ, l ≤ r → ∀ N : ℕ, ∃ A C : ℝ, ∀ z : ℂ,
      z.re ∈ Icc l r → A ≤ |z.im| → (1+|z.im|)^N * ‖f z‖ ≤ C) :
    R ∈ schwartzBergmanSubmodule univ := by
  refine ⟨fun z hz ↦ False.elim (hz trivial),hR.differentiableOn,?_⟩
  intro l r hl _ N
  obtain ⟨A,C,hC⟩ := hh (l-1) (r+1) (by linarith) N
  let K := 1+|l|+|r|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hRe {z : ℂ} (hz : z.re ∈ Icc l r) : |z.re| ≤ |l|+|r| :=
    abs_le.mpr ⟨by linarith [hz.1,neg_abs_le l,abs_nonneg r],by linarith [hz.2,le_abs_self r,abs_nonneg l]⟩
  let S := Metric.closedBall (0 : ℂ) (K+|A|)
  have hc : Continuous (fun z : ℂ ↦ ‖z^N*R z‖) := ((continuous_id.pow N).mul hR.continuous).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) (K+|A|)).bddAbove_image hc.continuousOn
  refine ⟨max B (K^N*C),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  by_cases him : A < |z.im|
  · have hU : ∀ᶠ u : ℂ in 𝓝 z, u.re ∈ Icc (l-1) (r+1) ∧ A ≤ |u.im| := by
      have hz' : z.re ∈ Ioo (l-1) (r+1) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz',
        (isOpen_Ioi.preimage (continuous_abs.comp Complex.continuous_im)).mem_nhds him] with u hu hv
      exact ⟨Ioo_subset_Icc_self hu,hv.le⟩
    have hcont : ContinuousAt (fun u : ℂ ↦ (1+|u.im|)^N*‖R u‖) z :=
      ((continuous_const.add (continuous_abs.comp Complex.continuous_im)).pow N).continuousAt.mul (hR z).continuousAt.norm
    have hline : (1+|z.im|)^N*‖R z‖ ≤ C := by
      apply le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      filter_upwards [nhdsWithin_le_nhds hU,he z] with u hu hg
      rw [hg]; exact hC u hu.1 hu.2
    have hn : ‖z‖ ≤ K * (1+|z.im|) := (Complex.norm_le_abs_re_add_abs_im z).trans (by
      dsimp only [K]; nlinarith only [hRe hz, abs_nonneg z.im, mul_nonneg (abs_nonneg l) (abs_nonneg z.im),
        mul_nonneg (abs_nonneg r) (abs_nonneg z.im)])
    change ‖z^N * R z‖ ≤ _
    rw [norm_mul,norm_pow]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn N) (norm_nonneg _)) ?_
    rw [mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hline (pow_nonneg hK _)).trans (le_max_right ..)
  · refine (hB (mem_image_of_mem _ (show z ∈ S from ?_))).trans (le_max_left ..)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by dsimp only [K]; linarith [hRe hz,le_of_not_gt him,le_abs_self A])

/-- The entire representative satisfies the strip decay condition in the
inverse Mellin theorem of Appendix B. -/
private theorem vertical_decay_of_entire_bergman (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (h : R ∈ schwartzBergmanSubmodule univ) : SchwartzOnVerticalStrips R := by
  refine ⟨hR,fun a b hab ↦ ⟨hab,hR.differentiableOn,fun ε _ he N _ ↦ ?_⟩⟩
  obtain ⟨C,hC⟩ := bergman_abs_height_bounded (B := univ) ⟨R,h⟩ he.le (subset_univ _) N
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  have hy : ∀ᶠ y : ℝ in comap abs atTop, 0 < |y| := tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hy] with y hy σ hσ
  let z : ℂ := (σ:ℂ) + (y:ℂ)*Complex.I
  have hr : z.re = σ := by simp [z]
  have hi : z.im = y := by simp [z]
  have hb : (1+|y|)^N * ‖R z‖ ≤ C := by simpa only [hi] using hC z (hr ▸ hσ)
  apply (le_div_iff₀ (pow_pos hy N)).mpr
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le (show |y| ≤ 1+|y| by linarith) N)
    (norm_nonneg (R z))).trans (hb.trans (le_max_left ..))).trans_eq' (mul_comm _ _)

private def flatRadialInverse (R : ℂ → ℂ) (r : ℝ → ℂ) : Prop :=
  (∀ c : ℝ, EqOn r (mellinInv c R) (Ioi 0)) ∧
    (∃ g : SchwartzMap ℝ ℂ, (g : ℝ → ℂ) = r) ∧
    (∀ j, iteratedDeriv j r 0 = 0) ∧ ∀ s, HasMellin r s (R s)

private theorem flat_radial_inverse (R : ℂ → ℂ) (h : SchwartzOnVerticalStrips R) :
    ∃ r : ℝ → ℂ, flatRadialInverse R r := by
  classical
  let r := (Ioi (0 : ℝ)).indicator (mellinInv 0 R)
  have he : EqOn r (mellinInv 0 R) (Ioi 0) := fun _ hx ↦ indicator_of_mem hx _
  refine ⟨r,fun c ↦ he.trans (mellinInv_eqOn_of_schwartzOnVerticalStrips h 0 c),
    exists_schwartz_zeroExtension_mellinInv_of_schwartzOnVerticalStrips h 0,
    iteratedDeriv_zeroExtension_mellinInv_zero_of_schwartzOnVerticalStrips h 0,fun s ↦ ?_⟩
  have hm := hasMellin_mellinInv_of_schwartzOnVerticalStrips h 0 s
  have hK : EqOn (fun t : ℝ ↦ (t : ℂ)^(s-1) • r t) (fun t : ℝ ↦ (t : ℂ)^(s-1) • mellinInv 0 R t) (Ioi 0) :=
    fun t ht ↦ congrArg ((t:ℂ)^(s-1) • ·) (he ht)
  exact ⟨(integrableOn_congr_fun hK measurableSet_Ioi).mpr hm.1,(setIntegral_congr_fun measurableSet_Ioi hK).trans hm.2⟩
/-- The two exterior bounds pass to the regular representative, including
at a point filled in by meromorphic normalization. -/
private theorem boundaryBound_representative {R f : ℂ → ℂ} (hR : Differentiable ℂ R)
    (he : ∀ z, R =ᶠ[𝓝[≠] z] f) {m N : ℕ} {B : ℝ} (hb : boundaryBound m N f B) :
    boundaryBound m N R B := by
  intro z hz
  let line (t : ℝ) : ℂ := z + (t : ℂ)*Complex.I
  have hl : Continuous line := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h₀ : line 0 = z := by simp [line]
  have ht : Tendsto line (𝓝[≠] (0:ℝ)) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h₀ ▸ hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change line t ≠ z
    exact fun h ↦ ht ((Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp h)).resolve_right Complex.I_ne_zero)))
  have hc : Continuous (fun w : ℂ ↦ (1+|w.im|)^N*‖R w‖) :=
    ((continuous_const.add (continuous_abs.comp Complex.continuous_im)).pow N).mul hR.continuous.norm
  apply le_of_tendsto ((hc.tendsto z).comp (ht.mono_right nhdsWithin_le_nhds))
  filter_upwards [ht.eventually (he z)] with t heq
  change (1+|(line t).im|)^N * ‖R (line t)‖ ≤ B
  rw [heq]
  apply hb (line t)
  simpa only [line,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using hz

/-- The inverse Mellin integral with the logarithmic derivative multiplier
is controlled by the same line with two more powers of height. -/
private theorem mellinInv_moment_bound (R : ℂ → ℂ) (σ : ℝ) (N j : ℕ) (hj : j ≤ N)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ z : ℂ, z.re = σ → (1+|z.im|)^(N+2)*‖R z‖ ≤ B)
    (t : ℝ) (ht : 0 < t) :
    ‖mellinInv σ (fun z ↦ (-z)^j * R z) t‖ ≤ (1+|σ|)^j*t^(-σ)*B := by
  let K := (1+|σ|)^j*t^(-σ)*B
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let z (y : ℝ) : ℂ := (σ : ℂ) + (y : ℂ)*Complex.I
  have hr (y : ℝ) : (z y).re = σ := by simp [z]
  have hi (y : ℝ) : (z y).im = y := by simp [z]
  have hnorm (y : ℝ) : ‖z y‖ ≤ (1+|σ|)*(1+|y|) := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [hr,hi]; nlinarith [mul_nonneg (abs_nonneg σ) (abs_nonneg y)])
  have hline (y : ℝ) : (1+y^2) * ((1+|y|)^j*‖R (z y)‖) ≤ B := by
    have hy : 1+y^2 ≤ (1+|y|)^2 := by nlinarith [sq_abs y,abs_nonneg y]
    have h' := h (z y) (hr y)
    rw [hi,pow_add,mul_comm ((1+|y|)^N),mul_assoc] at h'
    exact (mul_le_mul hy (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg y]) hj)
      (norm_nonneg _)) (by positivity) (by positivity)).trans h'
  have hmajor (y : ℝ) : ‖(t:ℂ)^(-(z y)) • ((-(z y))^j * R (z y))‖ ≤ K*(1+y^2)⁻¹ := by
    rw [norm_smul,norm_mul,norm_pow,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.neg_re,hr]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ t^(-σ)*(((1+|σ|)*(1+|y|))^j*‖R (z y)‖)*(1+y^2) := by gcongr; exact hnorm y
      _ = ((1+|σ|)^j*t^(-σ))*((1+y^2)*((1+|y|)^j*‖R (z y)‖)) := by rw [mul_pow]; ring
      _ ≤ K := mul_le_mul_of_nonneg_left (hline y) (by positivity)
  have hint := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul K)
    (ae_of_all _ hmajor)
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hint
  rw [mellinInv,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans ?_
  dsimp only [K] at *
  field_simp
  linarith only [hB]

private def radialMomentBounds (m N : ℕ) (R : ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ σ : ℝ, σ = -((m : ℝ) + 1/4) ∨ σ = (m : ℝ) + 2 → ∀ j ≤ N, ∀ t > (0:ℝ),
    ‖mellinInv σ (fun z ↦ (-z)^j * R z) t‖ ≤ (1+|σ|)^j*t^(-σ)*B

private theorem radial_moment_bounds {m N : ℕ} {R : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : boundaryBound m (N+2) R B) : radialMomentBounds m N R B := by
  intro σ hσ j hj t ht
  exact mellinInv_moment_bound R σ N j hj B hB (fun z hz ↦ h z (hz ▸ hσ)) t ht

private def mellinMoment (R : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ := (-z)^j * R z

private theorem bergman_moment {R : ℂ → ℂ} (hR : R ∈ schwartzBergmanSubmodule univ)
    (hd : Differentiable ℂ R) (j : ℕ) : SchwartzOnVerticalStrips (mellinMoment R j) := by
  have hd' : Differentiable ℂ (mellinMoment R j) := (differentiable_id.neg.pow j).mul hd
  apply vertical_decay_of_entire_bergman _ hd'
  refine ⟨fun z hz ↦ (hz trivial).elim,hd'.differentiableOn,?_⟩
  intro l r hl hi k
  obtain ⟨B,hB⟩ := hR.2.2 l r hl hi (k+j)
  refine ⟨B,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hb := hB (mem_image_of_mem _ hz)
  change ‖z^(k+j)*R z‖ ≤ B at hb
  change ‖z^k*((-z)^j*R z)‖ ≤ B
  simpa only [pow_add,norm_mul,norm_pow,norm_neg,mul_assoc] using hb

/-- Logarithmic differentiation under the inverse integral on the imaginary
axis multiplies the transform by minus the Mellin variable. -/
private theorem inverse_moment_deriv {R : ℂ → ℂ} (hR : R ∈ schwartzBergmanSubmodule univ)
    (hd : Differentiable ℂ R) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ mellinInv 0 (mellinMoment R j) (Real.exp x))
      (mellinInv 0 (mellinMoment R (j+1)) (Real.exp u)) u := by
  let z (y : ℝ) : ℂ := (y:ℂ)*Complex.I
  let E (x y : ℝ) := Complex.exp (-(z y)*(x:ℂ))
  let A (j : ℕ) (x y : ℝ) := E x y * mellinMoment R j (z y)
  have hE (x y : ℝ) : ‖E x y‖ = 1 := by simp [E,z,Complex.norm_exp]
  have hI (n : ℕ) : Integrable (fun y : ℝ ↦ mellinMoment R n (z y)) := by
    have h := ((bergman_moment hR hd n).2 (-1) 1 (by norm_num)).verticalIntegrable 0 (by norm_num)
    simpa only [Complex.VerticalIntegrable,Complex.ofReal_zero,zero_add,z] using h
  have hA (n : ℕ) (x : ℝ) : Integrable (A n x) := by
    have he : Continuous (E x) := by dsimp only [E,z]; fun_prop
    exact (hI n).bdd_mul he.aestronglyMeasurable (ae_of_all _ fun y ↦ (hE x y).le)
  have hdiff (x y : ℝ) : HasDerivAt (fun t ↦ A j t y) (A (j+1) x y) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(z y)*(t:ℂ)) (-(z y)) x := by
      simpa only [id_eq,Complex.ofReal_one,mul_one] using (hasDerivAt_id x).ofReal_comp.const_mul (-(z y))
    convert hlin.cexp.mul_const (mellinMoment R j (z y)) using 1
    dsimp [A,E,mellinMoment]
    rw [pow_succ]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := A j)
    (F' := A (j+1)) (s := univ) (univ_mem : (univ : Set ℝ) ∈ 𝓝 u)
    (Eventually.of_forall fun x ↦ (hA j x).aestronglyMeasurable) (hA j u)
    (hA (j+1) u).aestronglyMeasurable
    (ae_of_all _ fun y x _ ↦ show ‖A (j+1) x y‖ ≤ ‖mellinMoment R (j+1) (z y)‖ by
      dsimp only [A]; rw [norm_mul,hE,one_mul]) (hI (j+1)).norm (ae_of_all _ fun y x _ ↦ hdiff x y)).2
  have heq (n : ℕ) (x : ℝ) : mellinInv 0 (mellinMoment R n) (Real.exp x) =
      (1/(2*Real.pi)) • ∫ y : ℝ, A n x y := by
    apply congrArg ((1/(2*Real.pi)) • ·)
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    simp only [Complex.ofReal_zero,zero_add,smul_eq_mul,A,E,z,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp,mul_comm (x:ℂ)]
  rw [show (fun x : ℝ ↦ mellinInv 0 (mellinMoment R j) (Real.exp x)) =
      fun x ↦ (1/(2*Real.pi)) • ∫ y : ℝ, A j x y from funext (heq j), heq]
  exact h.const_smul (1/(2*Real.pi) : ℝ)

private theorem radial_inverse_jet {R : ℂ → ℂ} (hR : R ∈ schwartzBergmanSubmodule univ)
    (hd : Differentiable ℂ R) (r : ℝ → ℂ) (hr : flatRadialInverse R r) (j : ℕ) (σ x : ℝ) :
    iteratedDeriv j (fun y ↦ r (Real.exp y)) x = mellinInv σ (mellinMoment R j) (Real.exp x) := by
  have he (i : ℕ) : iteratedDeriv i (fun y ↦ r (Real.exp y)) =
      (fun y ↦ mellinInv 0 (mellinMoment R i) (Real.exp y)) := by
    induction i with
    | zero =>
      funext y
      rw [iteratedDeriv_zero,show mellinMoment R 0 = R from funext fun z ↦ by simp [mellinMoment]]
      exact hr.1 0 (Real.exp_pos y)
    | succ i ih =>
      funext y
      rw [iteratedDeriv_succ,ih]
      exact (inverse_moment_deriv hR hd i y).deriv
  exact (congrFun (he j) x).trans (mellinInv_eqOn_of_schwartzOnVerticalStrips (bergman_moment hR hd j) 0 σ (Real.exp_pos x))


private def radialProfileBounds (m N : ℕ) (r : ℝ → ℂ) (B : ℝ) : Prop :=
  ∀ σ : ℝ, σ = -((m : ℝ)+1/4) ∨ σ = (m : ℝ)+2 → ∀ j ≤ N, ∀ x : ℝ,
    ‖iteratedDeriv j (fun y ↦ r (Real.exp y)) x‖ ≤ (1+|σ|)^j*(Real.exp x)^(-σ)*B

private theorem radial_profile_bounds {R : ℂ → ℂ} (hR : R ∈ schwartzBergmanSubmodule univ)
    (hd : Differentiable ℂ R) (r : ℝ → ℂ) (hr : flatRadialInverse R r) {m N : ℕ} {B : ℝ}
    (hb : radialMomentBounds m N R B) : radialProfileBounds m N r B := by
  intro σ hσ j hj x
  rw [radial_inverse_jet hR hd r hr j σ x]
  exact hb σ hσ j hj (Real.exp x) (Real.exp_pos x)

section FlatBumpLift

local notation (name := flatLift_unitsNotation) "U∞" => ((v : InfinitePlace F) → v.Completionˣ)
local notation (name := flatLift_logSpaceNotation) "Plog" => PositiveRealExponentialDecay univ

/- In log radius the radial profile belongs to every exponential twist of Schwartz space.
In the angular variable, Fourier transform sends a point mass on the character level to the
inverse character. Multiplying these two inputs by one normalized shape gives a bilinear
map to flat Schwartz tests. Continuity lets us estimate the two inputs separately. -/

section

/-- All vertical lines give a Schwartz exponential twist for every real log weight. -/
private theorem flatLift_logProfile (R : ℂ → ℂ) (r : ℝ → ℂ) (hR : SchwartzOnVerticalStrips R)
    (hr : flatRadialInverse R r) :
    ∃ f : PositiveRealExponentialDecay univ, f.val = fun x ↦ r (Real.exp x) := by
  refine ⟨⟨_, (Submodule.mem_iInf _).mpr fun a ↦ ?_⟩, rfl⟩
  obtain ⟨g, hg⟩ := exists_schwartz_weighted_mellinInv_of_schwartzOnVerticalStrips hR a 0
  exact ⟨g, funext fun x ↦ ((hg x).1.trans (congrArg (_ * ·) (hr.1 0 (Real.exp_pos x)).symm))⟩

/-- Use the left line for negative log radius and the right line for positive log radius. A unit
of exponential margin absorbs every prescribed polynomial weight. -/
private theorem flatLift_weightedJet {m N j : ℕ} {r : ℝ → ℂ} {B a : ℝ}
    (hb : radialProfileBounds m N r B) (hB : 0 ≤ B) (hj : j ≤ N)
    (ha : |a| + 1 ≤ (m : ℝ)) (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (a * x) * ‖iteratedDeriv j (fun y ↦ r (Real.exp y)) x‖ ≤
      k.factorial * (1 + ((m : ℝ) + 2)) ^ j * B := by
  obtain ⟨σ, hσ, hx, hs⟩ : ∃ σ : ℝ, (σ = -((m : ℝ) + 1 / 4) ∨ σ = (m : ℝ) + 2) ∧
      |x| + a * x + x * (-σ) ≤ 0 ∧ |σ| ≤ (m : ℝ) + 2 := by
    rcases le_total 0 x with hx | hx
    · refine ⟨_, Or.inr rfl, ?_, (abs_of_nonneg (by positivity)).le⟩
      rw [abs_of_nonneg hx]
      nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ) + 2 - a - 1 by linarith [le_abs_self a]) hx]
    · refine ⟨_, Or.inl rfl, ?_, ?_⟩
      · rw [abs_of_nonpos hx]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a + (m : ℝ) + 1 / 4 - 1 by
          linarith [neg_abs_le a]) hx]
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith
  have h := hb σ hσ j hj x
  rw [← Real.exp_mul] at h
  have hpow := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp |x| (abs_nonneg _) k)
  calc
    _ ≤ (Real.exp |x| * k.factorial) * Real.exp (a * x) *
        ((1 + |σ|) ^ j * Real.exp (x * (-σ)) * B) := by gcongr
    _ = Real.exp (|x| + a * x + x * (-σ)) * (k.factorial * (1 + |σ|) ^ j * B) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 1 * (k.factorial * (1 + ((m : ℝ) + 2)) ^ j * B) := by
      gcongr
      exact Real.exp_le_one_iff.mpr hx
    _ = _ := one_mul _

/-- Leibniz's formula for an exponential twist, with a polynomial weight outside the norm. -/
private theorem flatLift_twistJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t x : ℝ) (k n : ℕ) (f : ℝ → E) (hf : ContDiff ℝ n f) :
    |x| ^ k * ‖iteratedDeriv n ((fun y ↦ Real.exp (t * y)) • f) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * |t| ^ i) *
        (|x| ^ k * Real.exp (t * x) * ‖iteratedDeriv (n - i) f x‖) := by
  have he : ContDiff ℝ n (fun y : ℝ ↦ Real.exp (t * y)) := by fun_prop
  have hd := iteratedDerivWithin_smul (mem_univ x) uniqueDiffOn_univ
    he.contDiffAt.contDiffWithinAt hf.contDiffAt.contDiffWithinAt
  simp only [iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul] at hd
  rw [hd]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (abs_nonneg x) k)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul, norm_smul, norm_mul, norm_pow,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact le_of_eq (by ring)

/-- A continuous seminorm uses finitely many twists and Schwartz seminorms. Choose the two outer
lines beyond those twists, then bound the indicated derivatives by the radial hypothesis. -/
private theorem flatLift_profileSeminorm (q : Seminorm ℂ (PositiveRealExponentialDecay univ))
    (hq : Continuous q) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (r : ℝ → ℂ) (f : PositiveRealExponentialDecay univ), f.val = (fun x ↦ r (Real.exp x)) →
      ∀ B ≥ (0 : ℝ), radialProfileBounds m N r B → q f ≤ C * B := by
  classical
  let P (i : ↥(univ : Set ℝ) × ℕ × ℕ) := (SchwartzMap.seminorm ℂ i.2.1 i.2.2).comp
    (logExponentialDecayTwist univ i.1)
  obtain ⟨s, D, _, hD⟩ := Seminorm.bound_of_continuous
    (withGeneratingSeminorms_spec (logExponentialDecaySubmodule univ) P) q hq
  let M := s.sup (fun i ↦ ⌈|i.1.val| + 1⌉₊)
  let N := s.sup (fun i ↦ i.2.2)
  refine ⟨M, fun m hm ↦ ?_⟩
  let c (i : ↥(univ : Set ℝ) × ℕ × ℕ) := ∑ j ∈ Finset.range (i.2.2 + 1),
    ((i.2.2.choose j : ℝ) * |i.1.val| ^ j) * (i.2.1.factorial * (1 + ((m : ℝ) + 2)) ^ (i.2.2 - j))
  have hc (i) : 0 ≤ c i := by dsimp [c]; positivity
  refine ⟨N, D * ∑ i ∈ s, c i, by positivity, fun r f hf B hB hb ↦ ?_⟩
  have hi (i) (his : i ∈ s) : P i f ≤ c i * B := by
    obtain ⟨a, k, n⟩ := i
    have ha : |a.val| + 1 ≤ (m : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((Finset.le_sup (f := fun i : ↥(univ : Set ℝ) × ℕ × ℕ ↦ ⌈|i.1.val| + 1⌉₊) his).trans hm))
    have hn : n ≤ N := Finset.le_sup (f := fun i : ↥(univ : Set ℝ) × ℕ × ℕ ↦ i.2.2) his
    let g := logExponentialDecayTwist univ a f
    have he : (g : ℝ → ℂ) = (fun y ↦ Real.exp (a.val * y)) • f.val := funext fun x ↦
      (logExponentialDecayTwist_apply univ a f x).trans Complex.real_smul.symm
    have hzero : ⇑(logExponentialDecayTwist univ ⟨0, trivial⟩ f) = f.val := by
      funext x
      simpa only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
        logExponentialDecayTwist_apply univ ⟨0, trivial⟩ f x
    have hdiff : ContDiff ℝ n f.val := hzero ▸ (logExponentialDecayTwist univ ⟨0, trivial⟩ f).smooth n
    apply SchwartzMap.seminorm_le_bound' ℂ k n g (mul_nonneg (hc _) hB)
    intro x
    rw [he]
    apply (flatLift_twistJet a.val x k n f.val hdiff).trans
    dsimp only [c, Prod.fst, Prod.snd]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc _ _ B]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hf]
    exact flatLift_weightedJet hb hB ((Nat.sub_le ..).trans hn) ha k x
  have hsup : (s.sup P) f ≤ (∑ i ∈ s, c i) * B := by
    apply Seminorm.finset_sup_apply_le (by positivity)
    intro i his
    exact (hi i his).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hc j) his) hB)
  exact (hD f).trans ((mul_le_mul_of_nonneg_left hsup D.2).trans_eq (mul_assoc _ _ _).symm)

end

section

/-- Point evaluation on a Schwartz–Bruhat test space. -/
private def flatLift_eval {A : Type*} [CommGroup A] [TopologicalSpace A] (a : A) :
    SchwartzBruhat A →L[ℂ] ℂ :=
  ⟨(LinearMap.proj a).comp (schwartzBruhatSubmodule A).subtype, continuous_schwartzBruhat_eval a⟩

/-- Evaluation at the identity on the first factor restricts a Schwartz kernel to the second. -/
private theorem flatLift_slice {H G : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (f : SchwartzBruhat (H × G)) :
    ∃ g : SchwartzBruhat G, ∀ x, g x = f (1, x) := by
  let : T2Space (SchwartzBruhat H) := schwartzBruhat_eval_t2
  let : T2Space (SchwartzBruhat G) := schwartzBruhat_eval_t2
  let : CompleteSpace (SchwartzBruhat G) := schwartzBruhat_complete
  obtain ⟨e, he⟩ := schwartzBruhat_kernel_equiv (G := H) (H := G)
  obtain ⟨D, hD⟩ := exists_tensor_restriction (flatLift_eval (1 : H)) (fun x : G ↦ flatLift_eval x)
    (fun x : G ↦ flatLift_eval ((1 : H), x)) e (fun a b x ↦ he a b 1 x)
  exact ⟨D f, hD f⟩

/-- Pull a product test back by the shear sending (a, x) to (aπ(x), x), then
restrict to (1, x). This realizes multiplication by a test pulled back along π. -/
private theorem flatLift_graphProduct {H G : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (π : G →ₜ* H)
    (h : SchwartzBruhat H) (g : SchwartzBruhat G) :
    (fun x ↦ h (π x) * g x) ∈ schwartzBruhatSubmodule G := by
  let d : H × G ≃ₜ* H × G :=
    { toFun := fun p ↦ (p.1 * π p.2, p.2)
      invFun := fun p ↦ (p.1 * (π p.2)⁻¹, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_mul' := fun p q ↦ Prod.ext (by simp [mul_mul_mul_comm]) rfl
      continuous_toFun := (continuous_fst.mul (π.continuous.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun := (continuous_fst.mul (π.continuous.comp continuous_snd).inv).prodMk continuous_snd }
  obtain ⟨e, he⟩ := schwartzBruhat_kernel_equiv (G := H) (H := G)
  let T := InductiveTensor (SchwartzBruhat H) (SchwartzBruhat G)
  let hg := e (Completion.coe' (α := T) (h ⊗ₜ[ℂ] g))
  let f : SchwartzBruhat (H × G) := ⟨_, schwartzBruhat_mem_comp_equiv d hg.property⟩
  obtain ⟨k, hk⟩ := flatLift_slice f
  have hval (x : G) : k x = h (π x) * g x := by
    have h := hk x
    change k x = hg (1 * π x, x) at h
    exact (h.trans (congrArg (fun a ↦ hg (a, x)) (one_mul _))).trans (he _ _ _ _)
  exact (funext hval : k.val = _) ▸ k.property

end

section

open scoped ContDiff
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]

/-- Decompose the log of a second positive character on a norm section. -/
private theorem flatLift_sectionWeight (w : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) :
    ∃ a : ℝ, ∀ t : ℝ≥0ˣ, ((w (τ t)).val : ℝ) = Real.exp (a * Real.log (t.val : ℝ)) := by
  let inclusion : ℝ≥0ˣ →ₜ* ℂ :=
    ⟨Complex.ofRealHom.toMonoidHom.comp
      (NNReal.toRealHom.toMonoidHom.comp (Units.coeHom ℝ≥0)),
      Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp Units.continuous_val)⟩
  let c := inclusion.comp (w.comp τ)
  obtain ⟨a, ha, _⟩ := existsUnique_complexPower c
  refine ⟨a.re, fun t ↦ ?_⟩
  have ht : 0 < (t.val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  have hwt : 0 < ((w (τ t)).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have h := congrArg norm (ha t)
  change ‖(((w (τ t)).val : ℝ) : ℂ)‖ = ‖((t.val : ℝ) : ℂ) ^ a‖ at h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwt,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.rpow_def_of_pos ht] at h
  simpa only [mul_comm] using h

/-- On a compactly supported shape, a positive weight is implemented by a
compact smooth multiplier in logarithmic coordinates. -/
private theorem flatLift_weightShape (w : G →ₜ* ℝ≥0ˣ) (q : SchwartzBruhat G)
    (hq : HasCompactSupport q.val) :
    ∃ Q : SchwartzBruhat G, ∀ x, Q x = (((w x).val : ℝ) : ℂ) * q x := by
  let L (x : G) := Real.log ((w x).val : ℝ)
  have hp (x : G) : 0 < ((w x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hL : Continuous L :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp w.continuous)).log fun x ↦ (hp x).ne'
  obtain ⟨R, hR, hbound⟩ := (hq.image hL).isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, lt_add_one R⟩
  let θ (t : ℝ) : ℂ := (b t * Real.exp t : ℝ)
  have hS : HasCompactSupport (fun t : ℝ ↦ b t * Real.exp t) := b.hasCompactSupport.mul_right
  have hs : HasCompactSupport θ := hS.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ (∞ : ℕ∞ω) θ :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.mul Real.contDiff_exp)
  have hb (j : ℕ) : ∃ D, ∀ t, ‖iteratedFDeriv ℝ j θ t‖ ≤ D :=
    (hc.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hs.iteratedFDeriv j)
  let Q : SchwartzBruhat G := ⟨_, logModulation_mul_mem_schwartzBruhat w hc hb q.property⟩
  refine ⟨Q, fun x ↦ ?_⟩
  change θ (L x) * q x = _
  by_cases hx : x ∈ tsupport q.val
  · have hbx : b (L x) = 1 := b.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbound (L x) ⟨x, hx, rfl⟩)
    simp only [θ, hbx, one_mul, L, Real.exp_log (hp x)]
  · simp only [show q x = 0 from image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Each positive weight factors in split coordinates into a compact shape multiplier
and an exponential twist of the logarithmic profile. -/
private theorem flatLift_weightedProduct {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [SecondCountableTopology K] [T2Space K]
    (d : K × ℝ≥0ˣ ≃ₜ* G) (w : G →ₜ* ℝ≥0ˣ) (q : SchwartzBruhat K)
    (hq : HasCompactSupport q.val) (f : PositiveRealExponentialDecay univ) :
    ∃ g : SchwartzBruhat G, ∀ u t, g (d (u, t)) = (((w (d (u, t))).val : ℝ) : ℂ) *
      (q u * f.val (Real.log (t.val : ℝ))) := by
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let v := w.comp ⟨d.toMonoidHom, d.continuous⟩
  let i : K →ₜ* K × ℝ≥0ˣ := ⟨MonoidHom.inl _ _, continuous_id.prodMk continuous_const⟩
  let j : ℝ≥0ˣ →ₜ* K × ℝ≥0ˣ := ⟨MonoidHom.inr _ _, continuous_const.prodMk continuous_id⟩
  obtain ⟨Q, hQ⟩ := flatLift_weightShape (v.comp i) q hq
  obtain ⟨a, ha⟩ := flatLift_sectionWeight v j
  obtain ⟨M, hM⟩ := split_schwartz_product d
  let f' := logExponentialDecayTwist univ ⟨a, trivial⟩ f
  refine ⟨M (Q ⊗ₜ[ℂ] f'), fun u t ↦ ?_⟩
  rw [hM, hQ]
  have hf : f' (Real.log (t.val : ℝ)) =
      (((v (j t)).val : ℝ) : ℂ) * f.val (Real.log (t.val : ℝ)) := by
    rw [ha]; exact logExponentialDecayTwist_apply univ ⟨a, trivial⟩ f _
  have hv : w (d (u, t)) = (v.comp i) u * v (j t) := by
    change v (u, t) = v (u, 1) * v (1, t)
    rw [← map_mul]; simp
  rw [hf, hv, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  ring

end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation (name := flatLift_weightedUnitsNotation) "ArchU" => ((ι → ℝˣ) × (κ → ℂˣ))

/-- The positive character obtained by raising the local absolute value to a real power, with the
place multiplicity included. -/
private def flatLift_normWeight {R : Type*} [NormedField R] (d : ℕ) (a : ℝ) :
    Rˣ →ₜ* ℝ≥0ˣ :=
  let N : Rˣ →* ℝ≥0ˣ := Units.map nnNormHom.toMonoidHom
  { toMonoidHom := (Units.map (NNReal.rpowMonoidHom a)).comp (N ^ d)
    continuous_toFun := by
      apply Units.isEmbedding_val₀.continuous_iff.mpr
      change Continuous (fun x : Rˣ ↦ (‖x.val‖₊ ^ d) ^ a)
      have hc : Continuous (fun u : Rˣ ↦ ‖u.val‖₊ ^ d) :=
        (continuous_nnNorm.comp Units.continuous_val).pow d
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hpow : ContinuousAt (fun x : ℝ≥0 ↦ x ^ a) (‖x.val‖₊ ^ d) :=
        NNReal.continuousAt_rpow_const (Or.inl (pow_ne_zero d (nnNorm_ne_zero_iff.mpr x.ne_zero)))
      exact hpow.comp (f := fun u : Rˣ ↦ ‖u.val‖₊ ^ d) (hc.continuousAt (x := x)) }

/-- The real value of the local weight character. -/
private theorem flatLift_normWeight_apply {R : Type*} [NormedField R]
    (d : ℕ) (a : ℝ) (u : Rˣ) :
    ((flatLift_normWeight d a u).val : ℝ) = (‖u.val‖ ^ d) ^ a := by
  change (((‖u.val‖₊ ^ d) ^ a : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_rpow, NNReal.coe_pow]
  rfl

/-- The product of independent real and complex place weights. -/
private def flatLift_archWeight (a : (ι → ℝ) × (κ → ℝ)) : ArchU →ₜ* ℝ≥0ˣ :=
  { toFun := fun u ↦ (∏ i, flatLift_normWeight 1 (a.1 i) (u.1 i)) *
      ∏ j, flatLift_normWeight 2 (a.2 j) (u.2 j)
    map_one' := by simp
    map_mul' := fun x y ↦ by
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
      ac_rfl
    continuous_toFun :=
      (continuous_finsetProd _ fun i _ ↦
        (flatLift_normWeight 1 (a.1 i)).continuous.comp ((continuous_apply i).comp continuous_fst)).mul
        (continuous_finsetProd _ fun j _ ↦
          (flatLift_normWeight 2 (a.2 j)).continuous.comp ((continuous_apply j).comp continuous_snd)) }

/-- The mixed weight has multiplicity two at a complex place. -/
private theorem flatLift_archWeight_apply (a : (ι → ℝ) × (κ → ℝ)) (u : ArchU) :
    ((flatLift_archWeight a u).val : ℝ) =
      (∏ i, ‖(u.1 i).val‖ ^ a.1 i) * ∏ j, (‖(u.2 j).val‖ ^ (2 : ℕ)) ^ a.2 j := by
  change (((∏ i, flatLift_normWeight 1 (a.1 i) (u.1 i)) *
    ∏ j, flatLift_normWeight 2 (a.2 j) (u.2 j)).val : ℝ) = _
  simp only [Units.val_mul, NNReal.coe_mul, Units.coe_prod, NNReal.coe_prod,
    flatLift_normWeight_apply, pow_one]

/-- The restriction criterion for flat Schwartz functions extends the compact
shape times the profile and the pulled-back angular multiplier across every wall. -/
private theorem flatLift_mixedExtension {H K : Type*}
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [SecondCountableTopology K]
    (d : K × ℝ≥0ˣ ≃ₜ* ArchU) (π : ArchU →ₜ* H)
    (q : SchwartzBruhat K) (hq : HasCompactSupport q.val)
    (h : SchwartzBruhat H) (f : PositiveRealExponentialDecay univ) :
    ∃ g : SchwartzMap ((ι → ℝ) × (κ → ℂ)) ℂ, ∀ x : ArchU,
      g (fun i ↦ (x.1 i).val, fun j ↦ (x.2 j).val) =
        h (π x) * (q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ))) := by
  let : LocallyCompactSpace ℝˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : LocallyCompactSpace ℂˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  let H₀ (x : ArchU) := h (π x) * (q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ)))
  have hmem : H₀ ∈ archimedeanWeightedSchwartzSubmodule univ := by
    apply (Submodule.mem_iInf _).mpr
    intro a
    let w := flatLift_archWeight (fun i ↦ (a.1 i : ℝ), fun j ↦ (a.2 j : ℝ))
    obtain ⟨k, hk⟩ := flatLift_weightedProduct d w q hq f
    apply Submodule.mem_comap.mpr
    convert flatLift_graphProduct π h k using 1
    funext x
    obtain ⟨⟨u, t⟩, rfl⟩ := d.surjective x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, H₀, d.symm_apply_apply, hk,
      show (((w (d (u, t))).val : ℝ) : ℂ) = _ from
        congrArg Complex.ofReal (flatLift_archWeight_apply _ _), Complex.ofReal_mul]
    ring
  obtain ⟨E, hE⟩ := archimedeanFlatSchwartz_restrict_equiv (ι := ι) (κ := κ)
  let a : ArchimedeanWeightedSchwartz (ι := ι) (κ := κ) univ := ⟨H₀, hmem⟩
  exact ⟨(E.symm a).val, fun x ↦ ((hE (E.symm a) x).symm.trans
    (congrArg (fun g : ArchimedeanWeightedSchwartz univ ↦ g.val x) (E.apply_symm_apply a)))⟩

end

section

open scoped ContDiff ENNReal

/-- For a group with zero and continuous inversion away from zero, the measurable space
induced by the units projection is the Borel space of the units topology. -/
private theorem flatLift_borelUnits (M : Type*) [GroupWithZero M] [TopologicalSpace M]
    [ContinuousInv₀ M] [MeasurableSpace M] [BorelSpace M] : BorelSpace Mˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace M› = _
  rw [Units.isEmbedding_val₀.eq_induced, borel_comap, BorelSpace.measurable_eq (α := M)]

/-- The squared modulus of a compactly supported local unit has positive Haar integral.
Normalizing it gives a compactly supported Schwartz–Bruhat function of mass one. -/
private theorem flatLift_unitMass {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ q : SchwartzBruhat G, HasCompactSupport q.val ∧ (∫ u, q u ∂μ) = 1 := by
  obtain ⟨b, hb, _, h1⟩ := schwartzBruhat_exists_local_unit (x := (1 : G)) isOpen_univ trivial
  have hs : ContDiff ℝ (∞ : ℕ∞ω) (fun z : ℂ ↦ Complex.normSq z) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  obtain ⟨f, hf⟩ := compact_schwartzBruhat_comp hb (Complex.ofRealCLM.contDiff.comp hs) (by simp)
  have hx (x : G) : f x = (Complex.normSq (b x) : ℂ) := congrFun hf x
  have hfc : HasCompactSupport f.val := hf ▸ hb.comp_left (by simp)
  have hc := continuous_schwartzBruhat_apply f
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) hfc
  have hp : 0 < (∫ x, f x ∂μ).re := by
    have h₁ : (f 1).re ≠ 0 := by simp [hx, show b 1 = 1 from h1.self_of_nhds]
    exact ((Complex.continuous_re.comp hc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := μ) (hfc.comp_left (by simp)) (fun x ↦ by simp [hx, Complex.normSq_nonneg]) h₁).trans_eq
        (integral_re hi)
  let A := ∫ x, f x ∂μ
  have hA : A ≠ 0 := fun h ↦ (ne_of_gt hp) (congrArg Complex.re h)
  refine ⟨A⁻¹ • f, hfc.smul_left, ?_⟩
  change (∫ x, A⁻¹ * f x ∂μ) = 1
  rw [integral_const_mul, inv_mul_cancel₀ hA]

/-- In a splitting of the units the given Haar measure fixes the normalization
of the compact shape. Integrating against that shape leaves exactly dt/t. -/
private theorem flatLift_splitMeasure {G K : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace G] [BorelSpace G]
    (d : K × ℝ≥0ˣ ≃ₜ* G) (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ q : SchwartzBruhat K, HasCompactSupport q.val ∧ ∀ P : ℝ≥0ˣ → ℂ,
      (∫ x, q (d.symm x).1 * P (d.symm x).2 ∂μ) = ∫ t, P t ∂positiveRealHaar := by
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : BorelSpace ℝ≥0ˣ  := flatLift_borelUnits _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure_of_lebesgue
  let ν : Measure K := Measure.haar
  let ρ := ν.prod positiveRealHaar
  let μ' := μ.map d.symm
  let : μ'.IsHaarMeasure := d.symm.isHaarMeasure_map μ
  let c := μ'.haarScalarFactor ρ
  have hpos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have he : μ' = (c : ℝ≥0∞) • ρ := Measure.isMulLeftInvariant_eq_smul _ _
  obtain ⟨q, hq, h₁⟩ := flatLift_unitMass ν
  let q' := ((c : ℂ)⁻¹) • q
  refine ⟨q', hq.smul_left, fun P ↦ ?_⟩
  have hmap := d.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map (μ := μ)
    (fun y : K × ℝ≥0ˣ ↦ q' y.1 * P y.2)
  refine hmap.symm.trans ?_
  change (∫ y, q' y.1 * P y.2 ∂μ') = _
  rw [he, integral_smul_measure, integral_prod_mul]
  change (c : ℝ≥0∞).toReal • ((∫ x, (c : ℂ)⁻¹ * q x ∂ν) * _) = _
  rw [integral_const_mul, h₁, mul_one, ENNReal.coe_toReal, Complex.real_smul, ← mul_assoc]
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  change (c : ℂ) * (c : ℂ)⁻¹ * _ = _
  rw [mul_inv_cancel₀ hcn, one_mul]

/-- Under the exponential parametrization, the radial Haar integral is the classical Mellin
integral. -/
private theorem flatLift_radialIntegral (r : ℝ → ℂ) (z : ℂ) :
    (∫ t : ℝ≥0ˣ, r (t.val : ℝ) * ((t.val : ℝ) : ℂ) ^ z ∂positiveRealHaar) = mellin r z := by
  let : BorelSpace ℝ≥0ˣ  := flatLift_borelUnits _
  let e : ℝ → ℝ≥0ˣ := fun x ↦ Units.mk0 (Real.exp x).toNNReal (by positivity)
  have he : e = fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x) := by
    funext x
    apply positiveRealLogEquiv.injective
    rw [positiveRealLogEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [positiveRealLogEquiv_apply]
    change Real.log ((Real.exp x).toNNReal : ℝ) = x
    rw [Real.coe_toNNReal _ (Real.exp_pos x).le, Real.log_exp]
  have hh : Topology.IsClosedEmbedding e := by
    rw [he]
    exact positiveRealLogEquiv.symm.toHomeomorph.isClosedEmbedding
  change (∫ t : ℝ≥0ˣ, _ ∂volume.map e) = _
  rw [hh.integral_map, mellin, ← integral_comp_exp]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change r ((Real.exp x).toNNReal : ℝ) * (((Real.exp x).toNNReal : ℝ) : ℂ) ^ z = _
  rw [Real.coe_toNNReal _ (Real.exp_pos x).le]
  simp only [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  have ht : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
  have hpow := Complex.cpow_add (1 : ℂ) (z - 1) ht
  rw [Complex.cpow_one, show 1 + (z - 1) = z by ring] at hpow
  rw [← hpow, mul_comm]

end

section

/-- For a closed graph between Fréchet spaces, the first projection is open by
the open mapping theorem. -/
private theorem flatLift_closedGraph {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y]
    (hX : IsFrechetTVS X) (hY : IsFrechetTVS Y) (L : X →ₗ[ℂ] Y)
    (hL : IsClosed (L.graph : Set (X × Y))) : Continuous L := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace X := hX.2.2.2
  have : CompleteSpace Y := hY.2.2.2
  have : TopologicalSpace.MetrizableSpace X := hX.2.2.1
  have : TopologicalSpace.MetrizableSpace Y := hY.2.2.1
  let : PolynormableSpace ℂ X := hX.2.1
  let : PolynormableSpace ℂ Y := hY.2.1
  let Γ := L.graph
  have : CompleteSpace Γ := completeSpace_coe_iff_isComplete.mpr hL.isComplete
  have : IsUniformAddGroup Γ := Γ.toAddSubgroup.isUniformAddGroup
  have : TopologicalSpace.MetrizableSpace Γ := inferInstanceAs (TopologicalSpace.MetrizableSpace (Γ : Set (X × Y)))
  let fst : Γ →L[ℂ] X := (ContinuousLinearMap.fst ℂ X Y).comp Γ.subtypeL
  have hw (x : Γ) : x.val.2 = L x.val.1 := (LinearMap.mem_graph_iff _ _).mp x.property
  have hinj : Injective fst := fun x y h ↦
    have h' : x.val.1 = y.val.1 := h
    Subtype.ext (Prod.ext h' ((hw x).trans ((congrArg L h').trans (hw y).symm)))
  have hsurj : Surjective fst := fun x ↦ ⟨⟨(x, L x), (LinearMap.mem_graph_iff _ _).mpr rfl⟩, rfl⟩
  have hΓ : IsFrechetTVS Γ := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have hopen : IsOpenMap fst := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS hX)
    (X := fun _ ↦ Γ) (fun _ ↦ hΓ) (fun _ ↦ ContinuousLinearMap.id ℂ Γ) (fun _ ↦ Subset.rfl)
    (fun x ↦ ⟨0, x, rfl⟩) fst hsurj
  let e : Γ ≃ₜ X := (Equiv.ofBijective fst ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen fst.continuous hopen
  refine (continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)).congr fun x ↦ ?_
  have hx : (e.symm x).val.1 = x := e.apply_symm_apply x
  exact (hw _).trans (congrArg L hx)

/-- Continuous point evaluations determining an element also determine the closed
graph of a linear map between Fréchet spaces. -/
private theorem flatLift_continuousOfEval {X Z I : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℂ Z]
    (hX : IsFrechetTVS X) (hZ : IsFrechetTVS Z) (ev : I → Z →L[ℂ] ℂ)
    (sep : ∀ z z', (∀ i, ev i z = ev i z') → z = z') (L : X →ₗ[ℂ] Z)
    (h : ∀ i, Continuous (fun x ↦ ev i (L x))) : Continuous L := by
  apply flatLift_closedGraph hX hZ L
  have he : (L.graph : Set (X × Z)) = ⋂ i, {u | ev i u.2 = ev i (L u.1)} := by
    ext u
    simp only [mem_iInter, mem_ofPred_eq]
    change u.2 = L u.1 ↔ _
    exact ⟨fun e i ↦ congrArg (ev i) e, sep _ _⟩
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_eq ((ev i).continuous.comp continuous_snd)
    ((h i).comp continuous_fst)

/-- The unique extension of pointwise products is jointly continuous when the
three spaces are Fréchet and the indicated evaluations are continuous. -/
private theorem flatLift_productMap {X Y Z I : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℂ Z]
    (hX : IsFrechetTVS X) (hY : IsFrechetTVS Y) (hZ : IsFrechetTVS Z)
    (a : I → X →L[ℂ] ℂ) (b : I → Y →L[ℂ] ℂ) (e : I → Z →L[ℂ] ℂ)
    (sep : ∀ z z', (∀ i, e i z = e i z') → z = z')
    (hex : ∀ x y, ∃ z, ∀ i, e i z = a i x * b i y) :
    ∃ L : X →ₗ[ℂ] Y →ₗ[ℂ] Z, Continuous (fun u : X × Y ↦ L u.1 u.2) ∧
      ∀ x y i, e i (L x y) = a i x * b i y := by
  choose M hM using hex
  let L := LinearMap.mk₂ ℂ M
    (fun x y z ↦ sep _ _ fun i ↦ by simp only [map_add, hM, add_mul])
    (fun c x y ↦ sep _ _ fun i ↦ by simp only [map_smul, hM, smul_eq_mul, mul_assoc])
    (fun x y z ↦ sep _ _ fun i ↦ by simp only [map_add, hM, mul_add])
    (fun c x y ↦ sep _ _ fun i ↦ by simp only [map_smul, hM, smul_eq_mul]; ring)
  have hL (x y i) : e i (L x y) = a i x * b i y := hM x y i
  have h₁ (y : Y) : Continuous (L.flip y) := flatLift_continuousOfEval hX hZ e sep _ fun i ↦
    ((a i).continuous.mul continuous_const).congr fun x ↦ (hL x y i).symm
  have h₂ (x : X) : Continuous (L x) := flatLift_continuousOfEval hY hZ e sep _ fun i ↦
    (continuous_const.mul (b i).continuous).congr fun y ↦ (hL x y i).symm
  let : TopologicalSpace.MetrizableSpace X := hX.2.2.1
  let : TopologicalSpace.MetrizableSpace Y := hY.2.2.1
  let : TopologicalSpace.MetrizableSpace Z := hZ.2.2.1
  let : PolynormableSpace ℂ Y := hY.2.1
  let : PolynormableSpace ℂ Z := hZ.2.1
  exact ⟨L, (seqContinuous_bilinear_of_frechet hX L
    (fun y ↦ (h₁ y).seqContinuous) (fun x ↦ (h₂ x).seqContinuous)).continuous, hL⟩

/-- Dividing by a real scalar larger than the seminorm of a vector puts it in the open unit ball. -/
private theorem flatLift_invSmul {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : Seminorm ℂ X) (x : X) {a : ℝ} (ha : p x < a) : (a : ℂ)⁻¹ • x ∈ p.ball 0 1 := by
  have hap := (apply_nonneg p x).trans_lt ha
  apply p.mem_ball_zero.mpr
  rwa [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hap.le, inv_mul_eq_div, div_lt_one hap]

/-- A continuous seminorm of a bilinear map is bounded by the product of
continuous seminorms of its two inputs. -/
private theorem flatLift_productBound
    {E F Z : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F]
    [AddCommGroup Z] [Module ℂ Z] (L : E →ₗ[ℂ] F →ₗ[ℂ] Z) (r : Seminorm ℂ Z)
    (hr : ContinuousAt (fun v : E × F ↦ r (L v.1 v.2)) 0) :
    ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F), Continuous p ∧ Continuous q ∧
      ∀ x y, r (L x y) ≤ p x * q y := by
  have ht : Tendsto (fun v : E × F ↦ r (L v.1 v.2)) (𝓝 0) (𝓝 0) :=
    by simpa only [Prod.fst_zero, map_zero, LinearMap.zero_apply] using hr.tendsto
  have hnear := ht.eventually_lt_const one_pos
  rw [show (0 : E × F) = (0, 0) from rfl, nhds_prod_eq] at hnear
  obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hnear
  obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hU
  obtain ⟨q, hq, hqV⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ F).mem_iff.mp hV
  refine ⟨p, q, hp, hq, fun x y ↦ ?_⟩
  let S := {ab : ℝ × ℝ | r (L x y) ≤ ab.1 * ab.2}
  have hS : IsClosed S := isClosed_le continuous_const (continuous_fst.mul continuous_snd)
  have hrect : Ioi (p x) ×ˢ Ioi (q y) ⊆ S := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hap := (apply_nonneg p x).trans_lt ha
    have hbp := (apply_nonneg q y).trans_lt hb
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast hap.ne'
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hbp.ne'
    let u : E := (a : ℂ)⁻¹ • x
    let v : F := (b : ℂ)⁻¹ • y
    have huv : r (L u v) < 1 :=
      hsub (a := (u, v))
        ⟨hpU (flatLift_invSmul p x ha), hqV (flatLift_invSmul q y hb)⟩
    change r (L x y) ≤ a * b
    calc
      r (L x y) = ‖(a : ℂ) * (b : ℂ)‖ * r (L u v) := by
        rw [← map_smul_eq_mul, mul_smul, ← map_smul, ← LinearMap.smul_apply, ← map_smul]
        rw [show (a : ℂ) • u = x from smul_inv_smul₀ haC x,
          show (b : ℂ) • v = y from smul_inv_smul₀ hbC y]
      _ ≤ a * b := by
        rw [norm_mul, Complex.norm_of_nonneg hap.le, Complex.norm_of_nonneg hbp.le]
        exact mul_le_of_le_one_right (mul_nonneg hap.le hbp.le) huv.le
  change (p x, q y) ∈ S
  apply closure_minimal hrect hS
  rw [closure_prod_eq, closure_Ioi, closure_Ioi]
  exact ⟨le_rfl, le_rfl⟩

end

section

/-- The Fourier transforms of singleton tests on the discrete character level
are the inverse characters. Every fixed seminorm of the singleton tests grows
at most polynomially in the word length. -/
private theorem flatLift_fourierDeltas {A : Type*} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] {n : ℕ} (gen : Group.Generators A (Fin n)) :
    ∃ (T : SchwartzBruhat A →L[ℂ] SchwartzBruhat (PontryaginDual A)) (δ : A → SchwartzBruhat A),
      (∀ w χ, T (δ w) χ = star (χ w : ℂ)) ∧
        ∀ p : Seminorm ℂ (SchwartzBruhat A), Continuous p →
          ∃ (d : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ w, p (δ w) ≤ D * wt(gen, w, d) := by
  classical
  let : MeasurableSpace A := borel _
  let : BorelSpace A := ⟨rfl⟩
  let : (Measure.count : Measure A).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hs ↦ Measure.count_apply_lt_top.mpr hs.finite_of_discrete
      open_pos := fun _ _ hs ↦ Measure.count_ne_zero hs }
  obtain ⟨T, hT⟩ := schwartzBruhat_fourier_continuousLinear (Measure.count : Measure A)
  choose δ _ hδ h1 using fun w : A ↦
    schwartzBruhat_exists_local_unit (x := w) (isOpen_discrete ({w} : Set A)) (mem_singleton w)
  have hδ' (w x : A) : δ w x = if x = w then 1 else 0 := by
    split_ifs with h
    · exact h ▸ (h1 w).self_of_nhds
    · exact image_eq_zero_of_notMem_tsupport fun hx ↦ h (hδ w hx)
  refine ⟨T, δ, fun w χ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hT, lcaFourier]
    have he : (fun x ↦ δ w x * star (χ x : ℂ)) = ({w} : Set A).indicator
        (fun x ↦ star (χ x : ℂ)) := by
      funext x
      by_cases h : x = w <;> simp [hδ', Set.indicator, h]
    rw [he, integral_indicator (measurableSet_singleton _), integral_singleton]
    simp [measureReal_def]
  · obtain ⟨q, hq, hval⟩ := exists_characterStage_wordLength_seminorms gen
    obtain ⟨s, D, _, hD⟩ := Seminorm.bound_of_continuous hq p hp
    let d := s.sup id
    refine ⟨d, D, D.2, fun w ↦ (hD _).trans (mul_le_mul_of_nonneg_left
      (Seminorm.finset_sup_apply_le (by positivity : 0 ≤ wt(gen, w, d)) ?_) D.2)⟩
    intro j hj
    apply (hval j (δ w)).2
    rintro _ ⟨x, rfl⟩
    by_cases h : x = w
    · subst x
      have hbase : (1 : ℝ) ≤ 1 + (gen.wordLength w : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
      simpa [hδ'] using (pow_le_pow_right₀ hbase (show j ≤ d from Finset.le_sup (f := id) hj))
    · simp only [hδ', ite_eq_right h, norm_zero, mul_zero]
      positivity

end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation (name := flatLift_mixedUnitsNotation) "U" => ((ι → ℝˣ) × (κ → ℂˣ))
local notation (name := flatLift_mixedSpaceNotation) "W" => ((ι → ℝ) × (κ → ℂ))

/-- Point evaluation of the untwisted logarithmic profile is continuous. -/
private def flatLift_profileEval (x : ℝ) : Plog →L[ℂ] ℂ := by
  let a : ↥(univ : Set ℝ) := ⟨0, trivial⟩
  let T : Plog →L[ℂ] SchwartzMap ℝ ℂ := ⟨logExponentialDecayTwist univ a,
    (continuous_apply a).comp (positiveRealExponentialDecay_isEmbedding univ univ_nonempty).continuous⟩
  exact ((BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)).comp T

/-- The exponential twist at weight zero evaluates to the original profile. -/
private theorem flatLift_profileEval_apply (x : ℝ) (f : Plog) :
    flatLift_profileEval x f = f.val x := by
  change (logExponentialDecayTwist univ ⟨0, trivial⟩ f) x = _
  simpa using logExponentialDecayTwist_apply univ ⟨0, trivial⟩ f x

/-- The pointwise flat extension is a continuous bilinear operation on the
Fourier and radial inputs. Thus any one output seminorm costs one continuous
seminorm of each input, independently of the chosen character. -/
private theorem flatLift_mixedBound {X H K : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    (hX : IsFrechetTVS X)
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [SecondCountableTopology K]
    (T : X →L[ℂ] SchwartzBruhat H) (d : K × ℝ≥0ˣ ≃ₜ* U) (π : U →ₜ* H)
    (q : SchwartzBruhat K) (hq : HasCompactSupport q.val)
    (p : Seminorm ℂ (SchwartzMap W ℂ)) (hp : Continuous p) :
    ∃ (A : Seminorm ℂ X) (B : Seminorm ℂ Plog), Continuous A ∧ Continuous B ∧
      ∀ a f, ∃ g : SchwartzMap W ℂ, p g ≤ A a * B f ∧ ∀ x : U,
        g (fun i ↦ (x.1 i).val, fun j ↦ (x.2 j).val) =
          T a (π x) * (q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ))) := by
  let Y := SchwartzMap W ℂ
  let val (x : U) : W := (fun i ↦ (x.1 i).val, fun j ↦ (x.2 j).val)
  have hd (L : Type) [NontriviallyNormedField L] : DenseRange (Units.val : Lˣ → L) :=
    (dense_compl_singleton (0 : L)).mono fun x hx ↦ ⟨Units.mk0 x hx, rfl⟩
  have dense : DenseRange val :=
    (DenseRange.piMap fun _ : ι ↦ hd ℝ).prodMap (DenseRange.piMap fun _ : κ ↦ hd ℂ)
  let A (x : U) := (flatLift_eval (π x)).comp T
  let B (x : U) := q (d.symm x).1 • flatLift_profileEval (Real.log ((d.symm x).2.val : ℝ))
  let e (x : U) := (BoundedContinuousFunction.evalCLM ℂ (val x)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ W ℂ)
  have sep (g g' : Y) (he : ∀ x, e x g = e x g') : g = g' :=
    SchwartzMap.ext (congrFun (dense.equalizer g.continuous g'.continuous (funext he)))
  have hY : IsFrechetTVS Y := by
    have : (uniformity Y).IsCountablyGenerated := by
      rw [uniformity_eq_comap_nhds_zero]
      infer_instance
    refine ⟨inferInstance, (schwartz_withSeminorms ℂ _ _).toPolynormableSpace,
      UniformSpace.metrizableSpace, ?_⟩
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    exact completeSpace_schwartzMap
  have hP := positiveRealExponentialDecay_frechet univ ordConnected_univ univ_nonempty
  have hB (x : U) (f : Plog) : B x f = q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ)) :=
    congrArg (_ * ·) (flatLift_profileEval_apply _ f)
  obtain ⟨L, hL, he⟩ := flatLift_productMap hX hP hY A B e sep (fun a f ↦ by
    obtain ⟨g, hg⟩ := flatLift_mixedExtension d π q hq (T a) f
    exact ⟨g, fun x ↦ (hg x).trans (congrArg (_ * ·) (hB x f).symm)⟩)
  let : PolynormableSpace ℂ X := hX.2.1
  obtain ⟨A', B', hA', hB', hbound⟩ := flatLift_productBound L p (hp.comp hL).continuousAt
  refine ⟨A', B', hA', hB', fun a f ↦ ⟨L a f, hbound a f, fun x ↦ ?_⟩⟩
  exact (he a f x).trans (congrArg (_ * ·) (hB x f))

end

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous section identifies the group with norm-one elements times positive reals. -/
private def flatLift_logSplit (m : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m) :
    m.toMonoidHom.ker × ℝ≥0ˣ ≃ₜ* G where
  toFun p := p.1.val * τ p.2
  invFun x := (⟨x / τ (m x), by
    change m (x / τ (m x)) = 1
    rw [map_div, hτ, div_self']⟩, m x)
  left_inv p := by
    have hk : m p.1.val = 1 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      change p.1.val * τ p.2 / τ (m (p.1.val * τ p.2)) = p.1.val
      rw [map_mul, hk, one_mul, hτ, mul_div_cancel_right]
    · change m (p.1.val * τ p.2) = p.2
      rw [map_mul, hk, one_mul, hτ]
  right_inv x := by
    change x / τ (m x) * τ (m x) = x
    simp [div_eq_mul_inv, mul_assoc]
  map_mul' p q := by
    change (p.1.val * q.1.val) * τ (p.2 * q.2) = _
    rw [map_mul]
    ac_rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul (τ.continuous.comp continuous_snd)
  continuous_invFun := by
    simp only [div_eq_mul_inv]
    exact Continuous.prodMk
      ((continuous_id.mul (continuous_inv.comp (τ.continuous.comp m.continuous))).subtype_mk _) m.continuous

end

section

local notation (name := flatLift_realPlacesNotation) "rPl" => {w : InfinitePlace F // w.IsReal}
local notation (name := flatLift_complexPlacesNotation) "cPl" => {w : InfinitePlace F // w.IsComplex}
local notation (name := flatLift_mixedPlaceUnitsNotation) "Urc" => ((rPl → ℝˣ) × (cPl → ℂˣ))
local notation (name := flatLift_mixedRingNotation) "mixed" => InfiniteAdeleRing.ringEquiv_mixedSpace F
local notation (name := flatLift_piUnitsNotation) "piU" =>
  ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
local notation (name := flatLift_prodUnitsNotation) "prodU" =>
  ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)

/-- Insert the infinite units into the S-idèle group with every finite component equal to one and
take the quotient class. -/
private def flatLift_insertion : U∞ →ₜ* Jₛ :=
  ⟨(QuotientGroup.mk' _).comp ((prodU).symm.toMonoidHom.comp
    ((MonoidHom.inl _ _).comp (piU).symm.toMonoidHom)),
    QuotientGroup.continuous_mk.comp ((prodU).symm.continuous.comp
      ((piU).symm.continuous.prodMk continuous_const))⟩

/-- The positive archimedean components of the canonical idèle section split
the norm after insertion into the S-idèle classes. -/
private theorem flatLift_archSection :
    ∃ s : ℝ≥0ˣ →ₜ* U∞, RightInverse s ((mₛ).comp (flatLift_insertion (F := F) (S := S))) := by
  let p := Units.map (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom
  let s : ℝ≥0ˣ →ₜ* U∞ :=
    ⟨(piU).toMonoidHom.comp (p.comp (canonicalIdeleNormSection F)),
      (piU).continuous.comp ((continuous_fst.units_map _).comp (canonicalIdeleNormSection_continuous F))⟩
  refine ⟨s, fun t ↦ Eq.trans ?_ (sIdeleQuotientNormSection_rightInverse F S t)⟩
  change sIdeleQuotientNorm F S (flatLift_insertion (S := S) (s t)) = _
  apply congrArg (sIdeleQuotientNorm F S)
  rw [sIdeleQuotientNormSection_apply]
  apply congrArg QuotientGroup.mk
  apply Units.ext
  apply Prod.ext
  · rfl
  · funext v
    change 1 = (canonicalIdeleNormSection F t).val.2 v.val
    rw [canonicalIdeleNormSection_finite]
    rfl

/-- The coordinatewise units of the completions are the real and complex unit factors. -/
private def flatLift_mixedUnits : U∞ ≃ₜ* Urc := by
  classical
  let e := (Homeomorph.piEquivPiSubtypeProd InfinitePlace.IsReal (fun v : InfinitePlace F ↦ v.Completion)).trans
    ((Homeomorph.piCongrRight fun v ↦
      (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph).prodCongr
      ((Homeomorph.piCongrRight fun v ↦
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph).trans
        (Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ)
          (Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex))))
  let u : (InfiniteAdeleRing F)ˣ ≃ₜ* (mixedEmbedding.mixedSpace F)ˣ :=
    ⟨Units.mapEquiv (mixed).toMulEquiv,
      (continuous_ringEquiv_mixedSpace (F := F)).units_map _,
      (show Continuous (mixed).symm from e.symm.continuous).units_map _⟩
  let v := (ContinuousMulEquiv.prodUnits _ _).trans
    (ContinuousMulEquiv.mk'
      ((ContinuousMulEquiv.piUnits (M := fun _ : rPl ↦ ℝ)).toHomeomorph.prodCongr
        (ContinuousMulEquiv.piUnits (M := fun _ : cPl ↦ ℂ)).toHomeomorph)
      (fun x y ↦ Prod.ext rfl rfl))
  exact ((piU).symm.trans u).trans v

/-- Taking underlying additive coordinates commutes with the mixed unit isomorphism. -/
private theorem flatLift_mixedUnits_val (x : U∞) :
    (fun i ↦ ((flatLift_mixedUnits x).1 i).val, fun j ↦ ((flatLift_mixedUnits x).2 j).val) =
      mixed (fun v ↦ (x v).val) := rfl

/-- Restricting the section-normalized characters to the archimedean units and
evaluating there gives the homomorphism to the dual of the fixed level. -/
private theorem flatLift_angularMap (V : OpenSubgroup finiteUnits) [DiscreteTopology Λ(V)] :
    ∃ π : U∞ →ₜ* PontryaginDual Λ(V), ∀ u w, π u w =
      liftχ(w.val) (flatLift_insertion (S := S) u) := by
  refine (normalized_character_hom τ hτ).elim fun χ hχ ↦ ?_
  let j : Λ(V) →ₜ* PontryaginDual Jₛ := ⟨χ.comp (Λ(V)).subtype, continuous_of_discreteTopology⟩
  let π := (PontryaginDual.map j).comp (pontryaginDual_eval.comp (flatLift_insertion (F := F) (S := S)))
  refine ⟨π, fun u w ↦ ?_⟩
  change χ w.val _ = _
  exact congrArg (fun φ : PontryaginDual Jₛ ↦ φ (flatLift_insertion (S := S) u)) (hχ w.val)

end

section

local notation (name := flatLift_insertionNotation) "ι∞" => flatLift_insertion (F := F) (S := S)
local notation (name := flatLift_normNotation) "n∞" => (mₛ).comp (ι∞)
local notation (name := flatLift_kernelNotation) "K∞" => (n∞).toMonoidHom.ker
local notation (name := flatLift_haarNotation) "μ∞" =>
  Measure.pi (infiniteLocalMultiplicativeTamagawaMeasure F)

/-- Evaluate the Mellin integral in norm and shape coordinates. The angular
character cancels its inverse, leaving Haar integration in the radial variable. -/
private theorem flatLift_mellin {w : Ω} (g : ArchTest) (f : Plog) (r : ℝ → ℂ)
    (hf : f.val = fun x ↦ r (Real.exp x)) (d : K∞ × ℝ≥0ˣ ≃ₜ* U∞)
    (hn : ∀ x, (d.symm x).2 = n∞ x) (q : SchwartzBruhat K∞)
    (hμ : ∀ P : ℝ≥0ˣ → ℂ, (∫ x, q (d.symm x).1 * P (d.symm x).2 ∂μ∞) =
      ∫ t, P t ∂positiveRealHaar)
    (hg : ∀ x : U∞, g (Multiplicative.ofAdd (fun v ↦ (x v).val)) =
      star (liftχ(w) (ι∞ x) : ℂ) * (q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ)))) :
    ∀ z : ℂ, archMellinIntegral τ hτ w g z = mellin r z := by
  intro z
  let P (t : ℝ≥0ˣ) := r (t.val : ℝ) * ((t.val : ℝ) : ℂ) ^ z
  refine Eq.trans ?_ ((hμ P).trans (flatLift_radialIntegral r z))
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change g (Multiplicative.ofAdd (fun v ↦ (x v).val)) *
    ((liftχ(w) (ι∞ x) : ℂ) * (((n∞ x).val : ℝ) : ℂ) ^ z) = _
  rw [hg, hf, ← hn x]
  dsimp only [P]
  rw [Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt (d.symm x).2))]
  let c := liftχ(w) (ι∞ x)
  have hc : star (c : ℂ) * (c : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  change star (c : ℂ) * (_ * _) * ((c : ℂ) * _) = _ * (_ * _)
  linear_combination (q (d.symm x).1 * r ((d.symm x).2.val : ℝ) *
    (((d.symm x).2.val : ℝ) : ℂ) ^ z) * hc

/-- Extend the common bump and the radial profile after multiplying by a Fourier
input on the angular group. Transport the mixed-space estimate to ArchTest. -/
private theorem flatLift_archBound {X H : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] (hX : IsFrechetTVS X)
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [LocallyCompactSpace K∞] [SecondCountableTopology K∞]
    (T : X →L[ℂ] SchwartzBruhat H) (d : K∞ × ℝ≥0ˣ ≃ₜ* U∞) (π : U∞ →ₜ* H)
    (q : SchwartzBruhat K∞) (hq : HasCompactSupport q.val) (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ (A : Seminorm ℂ X) (B : Seminorm ℂ Plog), Continuous A ∧ Continuous B ∧
      ∀ a f, ∃ g : ArchTest, p g ≤ A a * B f ∧ ∀ x : U∞,
        g (Multiplicative.ofAdd (fun v ↦ (x v).val)) =
          T a (π x) * (q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ))) := by
  classical
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let e := flatLift_mixedUnits (F := F)
  let π' := π.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  obtain ⟨A, B, hA, hB, h⟩ := flatLift_mixedBound hX T (d.trans e) π' q hq
    (p.comp J.toLinearMap) (hp.comp J.continuous)
  refine ⟨A, B, hA, hB, fun a f ↦ ?_⟩
  obtain ⟨g, hg, hval⟩ := h a f
  refine ⟨J g, hg, fun x ↦ ?_⟩
  rw [hJ, ← flatLift_mixedUnits_val, hval]
  change T a (π (e.symm (e x))) * (q (d.symm (e.symm (e x))).1 *
    f.val (Real.log ((d.symm (e.symm (e x))).2.val : ℝ))) = _
  rw [e.symm_apply_apply]

/-- Apply the Fourier estimate to singleton inputs on a fixed discrete level. -/
private theorem flatLift_levelBound {A : Type*} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] {n : ℕ} (gen : Group.Generators A (Fin n))
    [LocallyCompactSpace K∞] [SecondCountableTopology K∞]
    (d : K∞ × ℝ≥0ˣ ≃ₜ* U∞) (π : U∞ →ₜ* PontryaginDual A)
    (q : SchwartzBruhat K∞) (hq : HasCompactSupport q.val)
    (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ (B : Seminorm ℂ Plog) (k : ℕ) (D : ℝ), Continuous B ∧ 0 ≤ D ∧
      ∀ (w : A) (f : Plog), ∃ g : ArchTest, p g ≤ D * wt(gen, w, k) * B f ∧ ∀ x : U∞,
        g (Multiplicative.ofAdd (fun v ↦ (x v).val)) =
          star (π x w : ℂ) * (q (d.symm x).1 * f.val (Real.log ((d.symm x).2.val : ℝ))) := by
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology C(A, Circle) :=
    (ContinuousMap.homeoFnOfDiscrete : C(A, Circle) ≃ₜ (A → Circle)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (PontryaginDual A) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap A Circle).secondCountableTopology
  obtain ⟨T, δ, hT, hδ⟩ := flatLift_fourierDeltas gen
  obtain ⟨v, hv, _⟩ := exists_characterStage_wordLength_seminorms gen
  obtain ⟨a, B, ha, hB, h⟩ := flatLift_archBound (schwartz_word_frechet hv) T d π q hq p hp
  obtain ⟨k, D, hD, hk⟩ := hδ a ha
  refine ⟨B, k, D, hB, hD, fun w f ↦ ?_⟩
  obtain ⟨g, hg, hx⟩ := h (δ w) f
  exact ⟨g, hg.trans (mul_le_mul_of_nonneg_right (hk w) (apply_nonneg B f)),
    fun x ↦ (hx x).trans (congrArg (· * _) (hT w (π x)))⟩

/-- One normalized compact shape works for the whole character level.
Only the Fourier inputs for individual characters enter the word-length bound. -/
private theorem flatLift_synthesis (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ (B : Seminorm ℂ Plog) (d : ℕ) (D : ℝ), Continuous B ∧ 0 ≤ D ∧
      ∀ (w : Λ(V)) (f : Plog) (r : ℝ → ℂ), f.val = (fun x ↦ r (Real.exp x)) →
        ∃ g : ArchTest, p g ≤ D * wt(gen, w, d) * B f ∧
          ∀ z : ℂ, archMellinIntegral τ hτ w.val g z = mellin r z := by
  classical
  let (v : InfinitePlace F) : BorelSpace v.Completion := ⟨rfl⟩
  let (v : InfinitePlace F) : BorelSpace v.Completionˣ := flatLift_borelUnits _
  let (v : InfinitePlace F) : LocallyCompactSpace v.Completionˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let (v : InfinitePlace F) : SecondCountableTopology v.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let (v : InfinitePlace F) : SecondCountableTopology v.Completionˣ := Units.isEmbedding_val₀.secondCountableTopology
  let (v : InfinitePlace F) : (infiniteLocalMultiplicativeTamagawaMeasure F v).IsHaarMeasure :=
    infiniteLocalMultiplicativeTamagawaMeasure_haar F v
  have hk : IsClosed (K∞ : Set U∞) := isClosed_singleton.preimage (n∞).continuous
  let : SecondCountableTopology K∞ := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace K∞ := hk.locallyCompactSpace
  obtain ⟨s, hs⟩ := flatLift_archSection (F := F) (S := S)
  let d := flatLift_logSplit (n∞) s hs
  obtain ⟨q, hqc, hq⟩ := flatLift_splitMeasure d (μ∞)
  let : CompactSpace (sIdeleQuotientNorm F S).ker := isCompact_iff_compactSpace.mp (modₛ).isCompact_ker
  let : Countable Ω := normOne_dual_countable (mₛ) (modₛ)
  let : Countable Λ(V) := Subtype.val_injective.countable
  obtain ⟨π, hπ⟩ := flatLift_angularMap τ hτ V
  refine (flatLift_levelBound gen d π q hqc p hp).elim fun B hh ↦ ?_
  obtain ⟨k, D, hB, hD, h⟩ := hh
  refine ⟨B, k, D, hB, hD, fun w f r hf ↦ ?_⟩
  obtain ⟨g, hg, hx⟩ := h w f
  exact ⟨g, hg, flatLift_mellin τ hτ g f r hf d (fun _ ↦ rfl) q hq
    (fun x ↦ (hx x).trans (congrArg (fun c : Circle ↦ star (c : ℂ) * _) (hπ x w)))⟩

end

end FlatBumpLift

/-- Paper: Theorem 6.1.1.1, p. 294. Multiply the inverse radial profile by the
normalized compactly supported bump on the norm-one group and the inverse
Archimedean character. Extension across the coordinate hyperplanes gives a
Schwartz test. The Jacobian and the character derivatives cost a fixed power
of the character length in the prescribed seminorm. -/
private theorem arch_flat_bump_lift (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (N d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (w : Λ(V)) (R : ℂ → ℂ)
      (r : ℝ → ℂ), SchwartzOnVerticalStrips R → flatRadialInverse R r → ∀ B ≥ (0:ℝ),
      radialProfileBounds m N r B → ∃ g : ArchTest, p g ≤ C * wt(gen,w,d) * B ∧
        ∀ z : ℂ, 0 < z.re → archMellinIntegral τ hτ w.val g z = mellin r z := by
  obtain ⟨q, d, D, hq, hD, hlift⟩ := flatLift_synthesis τ hτ V gen p hp
  obtain ⟨m₀, hm₀⟩ := flatLift_profileSeminorm q hq
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨N, C, hC, hprofile⟩ := hm₀ m hm
  refine ⟨N, d, D*C, mul_nonneg hD hC, fun w R r hR hr B hB hb ↦ ?_⟩
  obtain ⟨f, hf⟩ := flatLift_logProfile R r hR hr
  obtain ⟨g, hg, hM⟩ := hlift w f r hf
  refine ⟨g, hg.trans ?_, fun z _ ↦ hM z⟩
  calc
    _ ≤ D * wt(gen, w, d) * (C * B) :=
      mul_le_mul_of_nonneg_left (hprofile r f hf B hB hb) (by positivity)
    _ = _ := by ring

/-- Paper: Theorem 6.1.1.1, p. 294. The regular remainder extends to an
entire, rapidly decreasing function on bounded strips. Its radial inverse
with the norm-one bump extends flatly and realizes the right datum. The two
outer Mellin lines bound the prescribed seminorm with a fixed polynomial loss. -/
private theorem arch_flat_remainder (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (p : Seminorm ℂ ArchTest) (hp : Continuous p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (N d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (w : Λ(V)) (a : ScalarPair),
      a ∈ sLocalZetaMatching liftχ(w.val) → ∀ R : ℂ → ℂ, Differentiable ℂ R →
      (∀ z, R =ᶠ[𝓝[≠] z] Glued(w.val,a)) →
      ∀ B ≥ (0 : ℝ), boundaryBound m N (Glued(w.val,a)) B →
      ∃ g : ArchTest, p g ≤ C * wt(gen,w,d) * B ∧
        ∀ z : ℂ, 0 < z.re → archMellinIntegral τ hτ w.val g z = R z := by
  refine (arch_flat_bump_lift τ hτ V gen p hp).elim fun m₀ h ↦ ⟨m₀,fun m hm ↦ ?_⟩
  refine (h m hm).elim fun N hn ↦ ?_
  refine hn.elim fun d hd ↦ ?_
  refine hd.elim fun C hc ↦ ⟨N+2,d,C,hc.1,fun w a ha R hR he B hB hb ↦ ?_⟩
  have hh := high_glued_decay τ hτ V gen (relative_multiplier_estimate τ hτ V gen) w a ha
  have hberg := entire_bergman_of_high_bounds R _ hR he hh
  have hS := vertical_decay_of_entire_bergman R hR hberg
  refine (flat_radial_inverse R hS).elim fun r hr ↦ ?_
  have hline := radial_moment_bounds hB (boundaryBound_representative hR he hb)
  refine (hc.2 w R r hS hr B hB (radial_profile_bounds hberg hR r hr hline)).elim fun g hg ↦ ?_
  exact ⟨g,hg.1,fun z hz ↦ (hg.2 z hz).trans (hr.2.2.2 z).2⟩

private theorem probability_projector_eval {K E : Type*} [CommGroup K] [TopologicalSpace K]
    [MeasurableSpace K] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (μ : Measure K) (ρ : K →* (E →L[ℂ] E)) (w : PontryaginDual K) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn μ univ ρ w P) (x : E) (φ : StrongDual ℂ E) :
    φ (P x) = ∫ u, star (w u : ℂ) * φ (ρ u x) ∂μ := by
  obtain ⟨_,he⟩ := hP x
  have h := congrArg (fun z : PettisWeakCompletion E ↦
    (show Module.Dual ℂ (StrongDual ℂ E) from z) φ) he
  change φ (P x) = ∫ u, φ (star (w u : ℂ) • ρ u x) ∂μ.restrict univ at h
  simpa only [Measure.restrict_univ,map_smul,smul_eq_mul] using h

private theorem projector_zero_on_other_isotype {K E : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [SeparatingDual ℂ E]
    (μ : Measure K) [μ.IsMulLeftInvariant] (ρ : K →* (E →L[ℂ] E))
    (v w : PontryaginDual K) (hv : v ≠ w) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn μ univ ρ v P) (x : E) (hx : x ∈ actionIsotype ρ w) :
    P x = 0 := by
  classical
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro φ
  rw [probability_projector_eval μ ρ v P hP]
  simp_rw [(mem_actionIsotype ρ w x).mp hx,map_smul,smul_eq_mul,← mul_assoc]
  rw [integral_mul_const,integral_character_pair,ite_eq_right hv,zero_mul]

/-- Bounds on the compact orbit of a vector bound all its probability
character averages, since the character has absolute value one. -/
private theorem seminorm_isotypic_averages {K E : Type*} [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [BarrelledSpace ℂ E]
    (μ : Measure K) [IsProbabilityMeasure μ] (ρ : K →* (E →L[ℂ] E))
    (hρ : ∀ x : E, Continuous (fun u ↦ ρ u x)) (P : PontryaginDual K → E →L[ℂ] E)
    (hP : ∀ w, IsPettisIsotypicAverageOn μ univ ρ w (P w)) (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ r : Seminorm ℂ E, Continuous r ∧ ∀ w x, q (P w x) ≤ r x := by
  let p (u : K) := q.comp (ρ u).toLinearMap
  have hb : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr (fun x ↦ (isCompact_range (hq.comp (hρ x))).bddAbove)
  let r : Seminorm ℂ E := ⨆ u, p u
  have hr : Continuous r := by
    rw [show (r : E → ℝ) = ⨆ u, (p u : E → ℝ) from Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup p (fun u ↦ hq.comp (ρ u).continuous) hb
  refine ⟨r,hr,fun w x ↦ ?_⟩
  obtain ⟨φ,hφ,he⟩ := exists_dual_norm_eq_seminorm q hq (P w x)
  rw [← he, probability_projector_eval μ ρ w (P w) (hP w)]
  apply le_trans (norm_integral_le_of_norm_le_const (C := r x) (ae_of_all μ fun u ↦ ?_)) (by simp)
  rw [norm_mul,norm_star,Circle.norm_coe,one_mul]
  exact (hφ _).trans ((le_ciSup hb u : p u ≤ r) x)

/-- Characters trivial on an open subgroup of a compact group factor
through its finite discrete quotient. -/
private theorem finite_restrictions_at_level {K A : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (V : OpenSubgroup K) (χ : A → PontryaginDual K)
    (hχ : ∀ a, V.toSubgroup ≤ (χ a).toMonoidHom.ker) : (range χ).Finite := by
  let G := K ⧸ V.toSubgroup
  let : DiscreteTopology G := QuotientGroup.discreteTopology V.isOpen
  let π : K →ₜ* G := ⟨QuotientGroup.mk' _,continuous_quotient_mk'⟩
  refine (finite_range (fun w : PontryaginDual G ↦ w.comp π)).subset ?_
  rintro _ ⟨a,rfl⟩
  let e : PontryaginDual G := ⟨QuotientGroup.lift _ (χ a).toMonoidHom (hχ a),continuous_of_discreteTopology⟩
  exact ⟨e,rfl⟩

private theorem finite_family_seminorm {E Y D : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (T : D → E →ₗ[ℂ] Y) (hT : (range T).Finite) (hc : ∀ i, Continuous (T i))
    (q : Seminorm ℂ Y) (hq : Continuous q) :
    ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ i x, q (T i x) ≤ p x := by
  classical
  let s := hT.toFinset
  let F (i : E →ₗ[ℂ] Y) := q.comp i
  refine ⟨s.sup F,Seminorm.continuous_finsetSup (fun i hi ↦ ?_),fun i x ↦ ?_⟩
  · obtain ⟨a,rfl⟩ := hT.mem_toFinset.mp hi
    exact hq.comp (hc a)
  · exact (Finset.le_sup (f := F) (hT.mem_toFinset.mpr (mem_range_self i)) : F (T i) ≤ s.sup F) x
local notation "Pω(" w ")" =>
  (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) (w)).exists.choose
local notation "actionK" =>
  (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose.comp (sIdeleQuotientNorm F S).ker.subtype

private theorem local_gaussians_of_unit_restriction (w w' : Ω)
    (h : w.comp finiteUnitToNormOne = w'.comp finiteUnitToNormOne) (v : S) :
    finiteStandardGaussian v.val (sLocalFiniteRestriction v (twist(liftχ(w),0))) =
      finiteStandardGaussian v.val (sLocalFiniteRestriction v (twist(liftχ(w'),0))) := by
  classical
  apply finite_gaussian_eq_of_units
  intro t ht
  let u : finiteUnits := @Pi.mulSingle _ _ _ (Classical.decEq _) v ⟨t,ht⟩
  let t' := @Pi.mulSingle _ (fun j : S ↦ (j.val.adicCompletion F)ˣ) _ (Classical.decEq _) v t
  let i : (SAdeleRing F S)ˣ := (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v:S) → v.val.adicCompletion F)).symm
    (1, (ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)).symm t')
  have htuple : t' = fun j ↦ (u j).val := by
    funext j
    by_cases hj : j = v
    · subst j; simp only [u,t',Pi.mulSingle_eq_same]
    · simp [u,t',Pi.mulSingle, Function.update, hj]
  have hi : i = sFiniteUnitIdele u := congrArg (fun b ↦ (MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm b) : (SAdeleRing F S)ˣ)) htuple
  have he : (w (finiteUnitToNormOne u) : ℂ) = (w' (finiteUnitToNormOne u) : ℂ) :=
    congrArg ((↑) : Circle → ℂ) (DFunLike.congr_fun h u)
  have hnorm (a : Ω) : sLocalFiniteRestriction v (twist(liftχ(a),0)) t = a (finiteUnitToNormOne u) := by
    change (liftχ(a) (QuotientGroup.mk i) : ℂ) * (((sIdeleQuotientNorm F S (QuotientGroup.mk i) : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) = _
    rw [Complex.cpow_zero,mul_one,hi]
    exact congrArg ((↑) : Circle → ℂ) (normSectionCharacter_on_ker τ hτ a (finiteUnitToNormOne u))
  exact (hnorm w).trans (he.trans (hnorm w').symm)

private theorem finite_template_family (V : OpenSubgroup finiteUnits) :
    (range (fun w : Λ(V) ↦ finiteTemplateTest τ hτ w.val)).Finite := by
  classical
  let (v : S) : CompactSpace ↥(Submonoid.ofClass (v.val.adicCompletionIntegers F)).units :=
    isCompact_iff_compactSpace.mp (Submonoid.units_isCompact
      (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)))
  let : CompactSpace finiteUnits := Pi.compactSpace
  let η (w : Λ(V)) := w.val.comp finiteUnitToNormOne
  have hf := finite_restrictions_at_level V η (fun w u hu ↦
    (normSectionCharacter_on_ker τ hτ w.val (finiteUnitToNormOne u)).symm.trans
      ((mem_sLocalRelativeCharacterLevel_iff τ hτ V w.val).mp w.property ⟨u,hu⟩))
  let T (w : Λ(V)) := finiteTemplateTest τ hτ w.val
  have hT (a b : Λ(V)) (h : η a = η b) : T a = T b := by
    have e := funext (local_gaussians_of_unit_restriction τ hτ a.val b.val h)
    exact congrArg (archFiniteTensor (F := F) (S := S)) e
  let rep (z : range η) := z.property.choose
  have hr : range T ⊆ range (fun z : range η ↦ T (rep z)) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨η a,mem_range_self a⟩,hT _ a (Exists.choose_spec (mem_range_self a : η a ∈ range η))⟩
  let : Finite (range η) := hf.to_subtype
  exact (finite_range _).subset hr

private theorem coordinates_factor_through_projection {A X Y Z : Type*}
    (π : A → X) (hπ : Surjective π) (q : A → Y) (P : X → X) (e : Y → X) (he : Injective e)
    (comm : ∀ f, e (q f) = P (π f)) (T : X → Z) (M : Y → Z) (hT : ∀ f, T (π f) = M (q f))
    (x y : X) (hxy : P x = P y) : T x = T y := by
  obtain ⟨f,rfl⟩ := hπ x
  obtain ⟨g,rfl⟩ := hπ y
  exact (hT f).trans ((congrArg M (he ((comm f).trans (hxy.trans (comm g).symm)))).trans (hT g).symm)

private theorem equal_coordinate_of_equal_projection (v : Ω) (x y : Θₛ)
    (hxy : Pω(v) x = Pω(v) y) :
    pairAtCharacter v (Trel x) = pairAtCharacter v (Trel y) := by
  let χ := liftχ(v)
  let v' : Ω := χ.comp ⟨(sIdeleQuotientNorm F S).ker.subtype,continuous_subtype_val⟩
  have he : v' = v := (existsUnique_sLocalNormSectionCharacter τ hτ v).exists.choose_spec.1
  let e := (sLocalThetaIsotypicAverage_equiv (F := F) (S := S) v').2.choose
  have hP : Pω(v') = Pω(v) := congrArg (fun a : Ω ↦ Pω(a)) he
  exact coordinates_factor_through_projection (sLocalAdelicTheta F S).ker.mkQ
    (sLocalAdelicTheta F S).ker.mkQ_surjective (sLocalHomogeneousAdelicTheta F S v').ker.mkQ (Pω(v))
    (fun a ↦ (e a).val) (Subtype.val_injective.comp e.injective)
    (fun f ↦ ((sLocalThetaIsotypicAverage_equiv (F := F) (S := S) v').2.choose_spec f).trans
      (DFunLike.congr_fun hP _)) (fun a ↦ pairAtCharacter v (Trel a)) (sLocalZetaPair χ)
    (fun f ↦ (existsUnique_sLocalRelativeZetaPair τ hτ).exists.choose_spec f v) x y hxy

private theorem projection_mem_of_quotient {A X Y : Type*} (π : A → X) (hπ : Surjective π)
    (P : X → X) (W : Set X) (q : A → Y) (e : Y → W) (h : ∀ f, (e (q f)).val = P (π f))
    (x : X) : P x ∈ W := by
  obtain ⟨f,rfl⟩ := hπ x
  exact h f ▸ (e (q f)).property

private theorem relative_projector_mem (w : Ω) (x : Θₛ) :
    Pω(w) x ∈ actionIsotype actionK w := by
  exact projection_mem_of_quotient (sLocalAdelicTheta F S).ker.mkQ (sLocalAdelicTheta F S).ker.mkQ_surjective
    (Pω(w)) (actionIsotype actionK w) (sLocalHomogeneousAdelicTheta F S w).ker.mkQ
    (sLocalThetaIsotypicAverage_equiv (F := F) (S := S) w).2.choose (sLocalThetaIsotypicAverage_equiv (F := F) (S := S) w).2.choose_spec x

private theorem relative_projectors_orthogonal (v w : Ω) (hv : v ≠ w) (x : Θₛ) :
    Pω(v) (Pω(w) x) = 0 := by
  let : MeasurableSpace (sIdeleQuotientNorm F S).ker := borel _
  let : BorelSpace (sIdeleQuotientNorm F S).ker := ⟨rfl⟩
  let μ := sLocalNormOneQuotientMeasure F S
  let : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : PolynormableSpace ℂ Θₛ := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : T2Space Θₛ := (sLocalAdelicThetaSpace_t2_iff_isClosed (F := F) (S := S)).mpr (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : Module ℝ Θₛ := Module.restrictScalars ℝ ℂ Θₛ
  let : IsScalarTower ℝ ℂ Θₛ := IsScalarTower.restrictScalars ℝ ℂ Θₛ
  let : LocallyConvexSpace ℝ Θₛ := (PolynormableSpace.withSeminorms ℂ Θₛ).toLocallyConvexSpace
  let : SeparatingDual ℂ Θₛ := locallyConvexSpace_separatingDual ℂ Θₛ
  have hm := relative_projector_mem w x
  exact projector_zero_on_other_isotype ((μ univ)⁻¹ • μ) actionK v w hv (Pω(v))
    (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) v).exists.choose_spec _ hm

private theorem projected_pair_coordinates (w : Ω) (x : Θₛ) :
    pairAtCharacter w (Trel (Pω(w) x)) = pairAtCharacter w (Trel x) ∧
      ∀ v ≠ w, pairAtCharacter v (Trel (Pω(w) x)) = 0 := by
  have he : Pω(w) (Pω(w) x) = Pω(w) x := DFunLike.congr_fun (sLocalThetaIsotypicAverage_idempotent (F := F) (S := S) w) x
  refine ⟨equal_coordinate_of_equal_projection τ hτ w _ _ he,fun v hv ↦ ?_⟩
  have hp : Pω(v) (Pω(w) x) = Pω(v) 0 := (relative_projectors_orthogonal v w hv x).trans (map_zero _).symm
  exact (equal_coordinate_of_equal_projection τ hτ v _ _ hp).trans
    ((congrArg (pairAtCharacter v) (map_zero (Trel))).trans (map_zero (pairAtCharacter v)))

/-- Paper: Theorem 6.1.1.1, p. 295. On the finitely many finite-unit
restrictions the compact averaging projectors are uniformly bounded after
tensoring with the fixed test. Orthogonality retains exactly one coordinate. -/
private theorem template_projector_bound (V : OpenSubgroup finiteUnits)
    (q : Seminorm ℂ Θₛ) (hq : Continuous q) :
    ∃ p : Seminorm ℂ ArchTest, Continuous p ∧ ∀ (w : Λ(V)) (g : ArchTest),
      let x := (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) w.val).exists.choose
        (Submodule.Quotient.mk (finiteTemplateTest τ hτ w.val g))
      q x ≤ p g ∧ pairAtCharacter w.val (Trel x) = Mpair(w.val) g ∧
        ∀ v ≠ w.val, pairAtCharacter v (Trel x) = 0 := by
  let K : Type _ := (sIdeleQuotientNorm F S).ker
  let : MeasurableSpace K := borel _
  let : CompactSpace K := isCompact_iff_compactSpace.mp (modₛ).isCompact_ker
  let : BorelSpace K := ⟨rfl⟩
  let μ := sLocalNormOneQuotientMeasure F S
  let : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : PolynormableSpace ℂ Θₛ := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : BarrelledSpace ℂ Θₛ := sLocalAdelicThetaSpace_barrelled (F := F) (S := S)
  have hc (x : Θₛ) : Continuous (fun u : K ↦ actionK u x) :=
    (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.1.comp
      (continuous_subtype_val.prodMk continuous_const)
  let : IsFiniteMeasure μ := inferInstance
  let : NeZero μ := inferInstance
  have H := seminorm_isotypic_averages (K := K) (E := Θₛ) ((μ univ)⁻¹ • μ) actionK hc
    (fun w ↦ Pω(w)) (fun w ↦ (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) w).exists.choose_spec) q hq
  refine H.elim fun r hr ↦ ?_
  let π : tests →ₗ[ℂ] Θₛ := (sLocalAdelicTheta F S).ker.mkQ
  have T := finite_family_seminorm (fun w : Λ(V) ↦ finiteTemplateTest τ hτ w.val)
    (finite_template_family τ hτ V) (fun w ↦ finiteTemplate_continuous τ hτ w.val)
    (r.comp π) (hr.1.comp (sLocalAdelicTheta F S).ker.continuous_mkQ)
  exact T.elim fun p hp ↦ ⟨p,hp.1,fun w g ↦ ⟨(hr.2 w.val _).trans (hp.2 w g),projected_pair_coordinates τ hτ w.val _⟩⟩

private theorem scalar_match_eq_of_first (χ : PontryaginDual Jₛ) (a b : ScalarPair)
    (ha : a ∈ sLocalZetaMatching χ) (hb : b ∈ sLocalZetaMatching χ) (hr : a.1 = b.1) : a = b := by
  have hmatch (z : ℂ) (hz : z.re ∈ I₀) :
      sLocalRhoFactor (twist(χ,z)) * a.2.val z = sLocalRhoFactor (twist(χ,z)) * b.2.val z :=
    (((mem_sLocalZetaMatching χ a).mp ha hz).symm.trans
      ((congrArg (fun f : SchwartzBergman I₊ ↦ f.val z) hr).trans ((mem_sLocalZetaMatching χ b).mp hb hz)))
  have hol (f : SchwartzBergman I₋) : AnalyticOnNhd ℂ f.val (Complex.re ⁻¹' I₋) :=
    f.property.2.1.analyticOnNhd (isOpen_Iio.preimage Complex.continuous_re)
  have hband : ∀ᶠ z : ℂ in 𝓝[≠] (1/2 : ℂ), z ∈ Complex.re ⁻¹' I₀ :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by norm_num [mem_preimage,mem_Ioo]))
  refine Prod.ext hr (relativeBergman_ext ?_)
  apply (hol a.2).eqOn_of_preconnected_of_frequently_eq (hol b.2)
    (convex_halfSpace_re_lt 1).isPreconnected (z₀ := 1/2) (by norm_num [mem_preimage])
  apply Filter.Eventually.frequently
  filter_upwards [hband, nhdsNE_le_codiscrete _ (sLocalRhoFactor_mul_dual χ)] with z hz hd
  have hn : sLocalRhoFactor (twist(χ,z)) ≠ 0 := left_ne_zero_of_mul (hd.trans_ne
    ((Group.isUnit (QuotientGroup.mk (-1 : (SAdeleRing F S)ˣ) : Jₛ)).map (twist(χ,z))).ne_zero)
  exact mul_left_cancel₀ hn (hmatch z hz)

/-- The finite Mellin factor cancels on the right, and holomorphic uniqueness
in the reflected chart identifies the whole pair. -/
private theorem templatePair_of_right (w : Ω) (g : ArchTest) (a : ScalarPair)
    (ha : a ∈ sLocalZetaMatching liftχ(w))
    (h : ∀ z : ℂ, 0 < z.re → archMellinIntegral τ hτ w g z = Glued(w,a) z) :
    Mpair(w) g = a := by
  let b := Mpair(w) g
  have hr : b.1 = a.1 := by
    apply relativeBergman_ext
    intro z hz
    change 0 < z.re at hz
    have he := (sLocalRelativeZetaPair_mk τ hτ (finiteTemplateTest τ hτ w g) w).1 hz
    have hf := finiteTemplate_mellin τ hτ w g z hz
    refine he.trans (hf.2.trans ?_)
    rw [h z hz, gluedArchData, if_pos hz, mul_div_cancel_left₀ _ hf.1]
  exact scalar_match_eq_of_first liftχ(w) b a (templatePair_matching τ hτ w g) ha hr

private theorem interpolation_budget {u C Q ε : ℝ} (hu : 1 ≤ u) (hc : 0 ≤ C)
    (hq : 0 ≤ Q) (hε : 0 < ε) (k d : ℕ) :
    let e := ε / (2 + 2 * C * u^d)
    Q / u^(k+d) + e + C * u^d * (Q / u^(k+d) + e) ≤ (1+C)*Q / u^k + ε := by
  intro e
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hd : 1 ≤ u^d := one_le_pow₀ hu
  have hsmall : Q / u^(k+d) ≤ Q / u^k := by
    exact div_le_div_of_nonneg_left hq (by positivity) (pow_le_pow_right₀ hu (Nat.le_add_right _ _))
  have hcancel : C*u^d*(Q/u^(k+d)) = C*Q/u^k := by rw [pow_add]; field_simp
  have he : e + C*u^d*e ≤ ε := by
    have hp : 0 < 2 + 2*C*u^d := by positivity
    have := (div_mul_cancel₀ ε hp.ne' : e * (2 + 2*C*u^d) = ε)
    have he₀ : 0 ≤ e := div_nonneg hε.le hp.le
    nlinarith [mul_nonneg (mul_nonneg hc (pow_nonneg hu'.le d)) he₀]
  rw [mul_add, hcancel, add_mul, one_mul, add_div]
  linarith

/-- Add the low, high and regular lifts. The high-order error is chosen
after the polynomial cost of the regular lift is known. -/
private theorem combine_arch_lifts {X A : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup A] [Module ℂ A] (L : X →ₗ[ℂ] A) (p : Seminorm ℂ X)
    (W : Submodule ℂ A) (hL : ∀ g, L g ∈ W) (a : A) (ha : a ∈ W)
    (low entire : A → Prop) (bound : A → ℝ → Prop)
    (hb : ∀ {b c : A} {x y : ℝ}, bound b x → bound c y → bound (b-c) (x+y))
    (Q C u ε : ℝ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hu : 1 ≤ u) (hε : 0 < ε) (k d : ℕ)
    (hl : ∃ g : X, p g ≤ Q / u^(k+d) ∧ low (a-L g) ∧ bound (a-L g) (Q/u^(k+d)))
    (hh : ∀ b ∈ W, low b → ∀ e > (0 : ℝ), ∃ g : X, p g ≤ e ∧ bound (L g) e ∧ entire (b-L g))
    (hf : ∀ b ∈ W, entire b → ∀ bnd ≥ (0:ℝ), bound b bnd →
      ∃ g : X, p g ≤ C*u^d*bnd ∧ L g = b) :
    ∃ g : X, p g ≤ (1+C)*Q/u^k + ε ∧ L g = a := by
  let B := Q/u^(k+d)
  let e := ε/(2+2*C*u^d)
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have he : 0 < e := div_pos hε (by positivity)
  have hB : 0 ≤ B := div_nonneg hQ (by positivity)
  obtain ⟨lo,hlo,hr,hlb⟩ := hl
  have h₁ := W.sub_mem ha (hL lo)
  obtain ⟨hi,hhi,hhb,hreg⟩ := hh (a-L lo) h₁ hr e he
  have h₂ := W.sub_mem h₁ (hL hi)
  obtain ⟨g,hg,hg₀⟩ := hf _ h₂ hreg (B+e) (add_nonneg hB he.le) (hb hlb hhb)
  refine ⟨lo+hi+g,?_,?_⟩
  · calc
      p (lo+hi+g) ≤ p lo + p hi + p g :=
        (map_add_le_add p _ _).trans (add_le_add_left (map_add_le_add p _ _) _)
      _ ≤ B + e + C*u^d*(B+e) := add_le_add (add_le_add hlo hhi) hg
      _ ≤ _ := interpolation_budget hu hC hQ hε k d
  · rw [map_add,map_add,hg₀]
    abel

/-- Paper: Theorem 6.1.1.1, p. 295. Absorb the polynomial loss of the
flat lift by increasing the low-pole character weight and decreasing the
high-pole budget. The compact projection costs one Archimedean seminorm. -/
private theorem one_character_lift (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (q : Seminorm ℂ Θₛ) (hq : Continuous q) (k : ℕ) :
    ∃ Q : Seminorm ℂ (stage(V)), Continuous Q ∧ ∃ C ≥ (0 : ℝ), ∀ x : stage(V),
      (x.1.val,x.2.val) ∈ sLocalRelativeZetaMatching τ hτ → ∀ (w : Λ(V)) (ε : ℝ), 0 < ε →
      ∃ y : Θₛ, q y ≤ C * Q x / wt(gen,w,k) + ε ∧
        pairAtCharacter w.val (Trel y) = dataAt(x,w.val) ∧
        ∀ v ≠ w.val, pairAtCharacter v (Trel y) = 0 := by
  refine (template_projector_bound τ hτ V q hq).elim fun p hproj ↦ ?_
  refine (arch_high_interpolant τ hτ p hproj.1).elim fun m₁ hh ↦ ?_
  refine (arch_flat_remainder τ hτ V gen p hproj.1).elim fun m₂ hf ↦ ?_
  refine (arch_low_interpolant τ hτ p hproj.1).elim fun m₀ hl ↦ ?_
  let m := max (max m₀ m₁) m₂
  refine (hf m (le_max_right ..)).elim fun N hN ↦ ?_
  refine hN.elim fun d hd ↦ ?_
  refine hd.elim fun C hflat ↦ ?_
  refine (hl m ((le_max_left m₀ m₁).trans (le_max_left _ m₂)) V gen N (k+d)).elim fun Q hlow ↦ ?_
  refine ⟨Q,hlow.1,1+C,add_nonneg zero_le_one hflat.1,?_⟩
  intro x hx w ε hε
  let a := dataAt(x,w.val)
  let L := Mpair(w.val)
  let W := sLocalZetaMatching liftχ(w.val)
  let u : ℝ := 1+(gen.wordLength w : ℝ)
  let low (b : ScalarPair) := ∀ z : ℂ, -((m:ℝ)+1/4) ≤ z.re → regularGerm (Glued(w.val,b)) z
  let entire (b : ScalarPair) := ∀ z : ℂ, regularGerm (Glued(w.val,b)) z
  let bound (b : ScalarPair) (c : ℝ) := boundaryBound m N (Glued(w.val,b)) c
  have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (gen.wordLength w)]
  have ha : a ∈ W := (Submodule.mem_iInf _).mp hx w.val
  have assemble := combine_arch_lifts L p W (templatePair_matching τ hτ w.val) a ha low entire bound
    (fun ha hb ↦ boundaryBound_sub_data τ hτ w.val ha hb) (Q x) C u ε (apply_nonneg _ _) hflat.1 hu hε k d
  have high (b : ScalarPair) (hb : b ∈ W) (hl : low b) (e : ℝ) (he : 0 < e) :
      ∃ g : ArchTest, p g ≤ e ∧ bound (L g) e ∧ entire (b - L g) := by
    exact (hh m ((le_max_right m₀ m₁).trans (le_max_left _ m₂)) N w.val b hb hl e he).elim fun g h ↦ ⟨g,h.1,h.2.1,h.2.2.1⟩
  have flat (b : ScalarPair) (hb : b ∈ W) (he : entire b) (B : ℝ) (hB : 0 ≤ B) (hbd : bound b B) :
      ∃ g : ArchTest, p g ≤ C*u^d*B ∧ L g = b := by
    refine (entire_of_regular_germs _ he).elim fun R hR ↦ ?_
    refine (hflat.2 w b hb R hR.1 hR.2 B hB hbd).elim fun g hg ↦ ?_
    exact ⟨g,hg.1,templatePair_of_right τ hτ w.val g b hb (fun z hz ↦
      (hg.2 z hz).trans (regular_glued_right τ hτ w.val b R hR.1 hR.2 z hz))⟩
  refine (assemble (hlow.2 x hx w) high flat).elim fun g hg ↦ ?_
  have h := hproj.2 w g
  exact ⟨_,h.1.trans hg.1,h.2.1.trans hg.2,h.2.2⟩

include τ hτ in
private theorem relative_pair_coordinates_ext (x y : pairs)
    (h : ∀ w : Ω, pairAtCharacter w x = pairAtCharacter w y) : x = y := by
  have hp := (relativeChart_coordinates_properties mₛ modₛ surjₛ I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi τ hτ).1
  have hn := (relativeChart_coordinates_properties mₛ modₛ surjₛ I₋ isOpen_Iio ordConnected_Iio nonempty_Iio τ hτ).1
  exact Prod.ext (hp (funext fun w ↦ congrArg Prod.fst (h w))) (hn (funext fun w ↦ congrArg Prod.snd (h w)))

private theorem relative_pair_level_off (V : OpenSubgroup finiteUnits) (x : stage(V))
    (w : Ω) (hw : w ∉ range (Subtype.val : Λ(V) → Ω)) : dataAt(x,w) = 0 := by
  have h : w ∉ Λ(V) := fun h ↦ hw ⟨⟨w,h⟩,rfl⟩
  exact Prod.ext (((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi x.1.val).mp x.1.property) w h)
    (((mem_sLocalRelativeChartLevel_iff (F := F) (S := S) V I₋ isOpen_Iio ordConnected_Iio nonempty_Iio x.2.val).mp x.2.property) w h)

private theorem relative_pair_level_summation (V : OpenSubgroup finiteUnits) {n : ℕ}
    (gen : Group.Generators Λ(V) (Fin n)) (x : stage(V))
    (hx : (x.1.val,x.2.val) ∈ sLocalRelativeZetaMatching τ hτ) :
    (x.1.val,x.2.val) ∈ (Trel).toLinearMap.range := by
  let : PolynormableSpace ℂ Θₛ := sLocalAdelicThetaSpace_polynormable
  let : UniformSpace Θₛ := IsTopologicalAddGroup.rightUniformSpace Θₛ
  let : IsUniformAddGroup Θₛ := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace Θₛ := sLocalAdelicThetaSpace_complete
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I₊) :=
    (schwartzBergman_frechet I₊ isOpen_Ioi ordConnected_Ioi nonempty_Ioi).2.2.1
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I₋) :=
    (schwartzBergman_frechet I₋ isOpen_Iio ordConnected_Iio nonempty_Iio).2.2.1
  have hlift (q : Seminorm ℂ Θₛ) (hq : Continuous q) (k : ℕ) :
      ∃ c : ℝ, ∀ w : Λ(V), ∀ ε > (0 : ℝ), ∃ y : Θₛ, q y ≤ c / wt(gen,w,k) + ε ∧
        pairAtCharacter w.val (Trel y) = dataAt(x,w.val) ∧
        ∀ v ≠ w.val, pairAtCharacter v (Trel y) = 0 := by
    refine (one_character_lift τ hτ V gen q hq k).elim fun Q hQ ↦ ?_
    exact hQ.2.elim fun C h ↦ ⟨C * Q x,h.2 x hx⟩
  have assemble := range_of_summable_character_lifts (E := Θₛ) (Y := pairs) (Z := ScalarPair)
    Trel (pairAtCharacter (F := F) (S := S)) (relative_pair_coordinates_ext τ hτ) (relativeZetaPair_injective τ hτ)
    (Subtype.val : Λ(V) → Ω) Subtype.val_injective gen.wordLength (summable_inverse_word_weight gen)
  exact assemble (x.1.val,x.2.val) (relative_pair_level_off V x) hlift

/-- Paper: Theorem 6.1.1.1, p. 295. Put both charts on one finite-unit level.
Summing its uniquely determined one-character classes in the complete theta
quotient gives a preimage with all the prescribed coordinates. -/
private theorem matching_le_relativeZetaRange :
    sLocalRelativeZetaMatching τ hτ ≤ (Trel).toLinearMap.range := by
  intro a ha
  refine (relativePair_common_level a).elim fun V hv ↦ ?_
  refine hv.elim fun x he ↦ ?_
  have hfg := (Group.fg_iff_subgroup_fg Λ(V)).mpr (sLocalRelativeCharacterLevel_fg V)
  refine (Group.fg_iff_nonempty_finite_generators.mp hfg).elim fun _ hg ↦ ?_
  refine hg.elim fun gen ↦ ?_
  have hmatch := Eq.mpr (congrArg (fun p : pairs ↦ p ∈ sLocalRelativeZetaMatching τ hτ) he) ha
  exact Eq.mp (congrArg (fun p : pairs ↦ p ∈ (Trel).toLinearMap.range) he)
    (relative_pair_level_summation τ hτ V gen x hmatch)

end RelativeRange

/-- Paper: Theorem 6.1.1.1, p. 279. Every matching pair in the completed
tensor charts is the simultaneous Mellin pair of a theta class. -/
theorem sLocalRelativeZetaPair_range :
    LinearMap.range (sLocalRelativeZetaPair τ hτ).toLinearMap =
      sLocalRelativeZetaMatching τ hτ := by
  exact le_antisymm (relativeZetaRange_le_matching τ hτ) (matching_le_relativeZetaRange τ hτ)

end RiemannMasullo
