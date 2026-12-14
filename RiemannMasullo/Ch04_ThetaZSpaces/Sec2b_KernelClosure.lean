module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec5
import RiemannMasullo.Ch06_Complements.Sec2_Differences
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WithSeminorms
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.InfiniteAdeleRing
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-! # Closure of the arithmetic translation differences

Remark 4.2.3.4 uses Theorem 6.2.1.2 for the original Schwartz–Bruhat topology.
The proof regularizes at each place, cuts off the idelic norm on finitely many valuation
templates, and corrects compact idelic approximants by their localized periodizations.
The division and descent steps use the zeta coordinates of §4.4 and the individual
eigendistribution descent theorem of §4.5.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open Function IsDedekindDomain MeasureTheory NumberField Topology
open scoped NNReal NumberField.AdeleRing
set_option quotPrecheck false
variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}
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
local notation "K𝔽ω(" ω ")" => LinearMap.ker (homogeneousAdelicThetaLinearMap F ω)
local notation "Kₛω(" S ", " ω ")" => LinearMap.ker (sLocalHomogeneousAdelicTheta F S ω)
local notation "ρ𝔽" => (existsUnique_globalThetaAction (F := F)).exists.choose
local notation "ρₛ(" S ")" => (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose

local notation "diag𝔽" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "diagₛ(" S ")" => Units.map
  (((adeleProjection F S).comp (integralAdelesOutside F S).subtype).comp
    (integralAdeleDiagonal F S)).toMonoidHom

local notation "V𝔽" => Submodule.span ℂ (Set.range (fun p : Fˣ × ℬ𝔽 ↦
  p.2 - schwartzBruhatUnitTranslate (R := 𝔸[F]) (diag𝔽 p.1) p.2))
local notation "Vₛ(" S ")" => Submodule.span ℂ (Set.range (fun
  p : ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ × ℬₛ(S) ↦
    p.2 - schwartzBruhatUnitTranslate (R := SAdeleRing F S) (diagₛ(S) p.1) p.2))

section

/-- On an invariant functional, the scalar translate depends continuously on the class
of the translating element, jointly with the test. -/
private theorem sLocalThetaKernel_eq_closure_orbit
    {G J E : Type*} [CommGroup G] [CommGroup J] [TopologicalSpace G] [TopologicalSpace J]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (q : G →* J) (hq : IsOpenQuotientMap q) (ρ : Representation ℂ G E)
    (hc : Continuous fun p : G × E ↦ ρ p.1 p.2) (T : StrongDual ℂ E)
    (hT : ∀ g ∈ q.ker, ∀ f, T (ρ g f) = T f) :
    ∃ A : J → E →ₗ[ℂ] ℂ, Continuous (fun p : J × E ↦ A p.1 p.2) ∧
      ∀ g f, A (q g) f = T (ρ g f) := by
  choose r hr using hq.surjective
  let A (j : J) := T.toLinearMap.comp (ρ (r j))
  have hA (g : G) (f : E) : A (q g) f = T (ρ g f) := by
    let d := r (q g) / g
    have hd : d ∈ q.ker := by rw [MonoidHom.mem_ker, map_div, hr, div_self']
    have hprod : d * g = r (q g) := div_mul_cancel _ _
    change T (ρ (r (q g)) f) = _
    rw [← hprod, map_mul]
    exact hT d hd _
  refine ⟨A, ?_, hA⟩
  rw [← (hq.prodMap (IsOpenQuotientMap.id (X := E))).continuous_comp_iff]
  exact (T.continuous.comp hc).congr fun p ↦ (hA p.1 p.2).symm

/-- If an arithmetic-invariant distribution detects a test, one of its compact
character coefficients detects the same test. The eigenrelation is on every lift
of the compact subgroup. -/
private theorem sLocalThetaKernel_eq_closure_character
    {G J E : Type*} [CommGroup G] [CommGroup J] [TopologicalSpace G] [TopologicalSpace J]
    [IsTopologicalGroup J] [T2Space J] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (q : G →* J) (hq : IsOpenQuotientMap q) (K : Subgroup J) [CompactSpace K]
    (ρ : Representation ℂ G E) (hc : Continuous fun p : G × E ↦ ρ p.1 p.2)
    (T : StrongDual ℂ E) (hT : ∀ g ∈ q.ker, ∀ f, T (ρ g f) = T f)
    (f : E) (hf : T f ≠ 0) :
    ∃ (χ : PontryaginDual K) (U : StrongDual ℂ E), U f ≠ 0 ∧
      ∀ (g : G) (hg : q g ∈ K) (x : E), U (ρ g x) = (χ ⟨q g, hg⟩ : ℂ) * U x := by
  classical
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  obtain ⟨A, hcA, hA⟩ := sLocalThetaKernel_eq_closure_orbit q hq ρ hc T hT
  let coeff (χ : PontryaginDual K) (x : E) (k : K) := star (χ k : ℂ) * A k.val x
  have hcC (χ : PontryaginDual K) : Continuous (coeff χ).uncurry :=
    ((continuous_subtype_val.comp (χ.continuous.comp continuous_snd)).star).mul
      (hcA.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  have hInt (χ : PontryaginDual K) (x : E) : Integrable (coeff χ x) μ :=
    ((hcC χ).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hχ : ∃ χ : PontryaginDual K, ∫ k, coeff χ f k ∂μ ≠ 0 := by
    by_contra! hz
    have hcφ : Continuous (fun k : K ↦ A k.val f) :=
      hcA.comp (continuous_subtype_val.prodMk continuous_const)
    have hae := ae_eq_zero_of_character_integral_eq_zero μ
      (hcφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hz
    have he := congrFun (Measure.eq_of_ae_eq hae hcφ continuous_const) 1
    change A 1 f = 0 at he
    rw [← q.map_one, hA, ρ.map_one] at he
    exact hf he
  obtain ⟨χ, hχ⟩ := hχ
  let U : StrongDual ℂ E :=
    { toFun := fun x ↦ ∫ k, coeff χ x k ∂μ
      map_add' := fun x y ↦ by
        simp only [coeff, map_add, mul_add]
        exact integral_add (hInt χ x) (hInt χ y)
      map_smul' := fun c x ↦ by
        simp only [coeff, map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
        exact integral_const_mul _ _
      cont := continuousOn_univ.mp (continuousOn_integral_of_compact_support
        (μ := μ) (k := Set.univ) isCompact_univ (hcC χ).continuousOn
        (fun _ _ _ hk ↦ (hk trivial).elim)) }
  refine ⟨χ, U, hχ, ?_⟩
  intro g hg x
  let b : K := ⟨q g, hg⟩
  have hshift (k : K) : A k.val (ρ g x) = A (b * k).val x := by
    obtain ⟨u, hu⟩ := hq.surjective k.val
    rw [← hu, hA]
    change T (ρ u (ρ g x)) = A (q g * k.val) x
    rw [← hu, mul_comm (q g), ← map_mul, hA, map_mul]
    rfl
  have hphase : (χ b : ℂ) * star (χ b : ℂ) = 1 := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
      Complex.ofReal_one]
  change (∫ k, coeff χ (ρ g x) k ∂μ) = (χ b : ℂ) * ∫ k, coeff χ x k ∂μ
  rw [← integral_mul_left_eq_self (μ := μ) (coeff χ x) b, ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro k
  simp only [coeff, map_mul, Circle.coe_mul, star_mul', hshift]
  rw [← mul_assoc, ← mul_assoc, hphase, one_mul]

end

section

/-- A proper modulus and a period of modulus greater than one give compactness
of the quotient by the closed period subgroup. A compact norm band maps onto it. -/
private theorem sLocalThetaKernel_eq_closure_compactPeriod
    {J : Type*} [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J]
    (m : J →* ℝ≥0ˣ) (hm : IsProperMap m) (a : J) (ha : 1 < m a) :
    CompactSpace (J ⧸ (Subgroup.zpowers a).topologicalClosure) := by
  let e := (Nonneg.unitsHomeomorphPos ℝ).trans Real.expOrderIso.symm.toHomeomorph
  have hmon (x y : ℝ≥0ˣ) : e x ≤ e y ↔ x ≤ y := Real.expOrderIso.symm.le_iff_le
  have hI : IsCompact (Set.Icc 1 (m a)) := by
    rw [show Set.Icc 1 (m a) = e ⁻¹' Set.Icc (e 1) (e (m a)) from
      Set.ext fun _ ↦ and_congr (hmon _ _).symm (hmon _ _).symm]
    exact e.isProperMap.isCompact_preimage isCompact_Icc
  let H := (Subgroup.zpowers a).topologicalClosure
  let Q := QuotientGroup.mk' H
  have hq : Q a = 1 := (QuotientGroup.eq_one_iff _).mpr
    ((Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers a))
  constructor
  have hcover : Q '' (m ⁻¹' Set.Icc 1 (m a)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
    obtain ⟨n, hn, -⟩ := existsUnique_zpow_near_of_one_lt' ha (m x)
    refine ⟨x / a ^ n, ?_, ?_⟩
    · change m (x / a ^ n) ∈ Set.Icc 1 (m a)
      rw [map_div, map_zpow]
      exact ⟨hn.1, hn.2.le⟩
    · rw [map_div, map_zpow, hq, one_zpow, div_one]
  rw [← hcover]
  exact (hm.isCompact_preimage hI).image continuous_quotient_mk'

/-- A distribution periodic in a direction of nontrivial modulus is detected,
at any test where it is nonzero, by a full eigendistribution. These are the
Fourier coefficients after taking the period quotient on p. 290. -/
private theorem sLocalThetaKernel_eq_closure_periodic
    {G J E : Type*} [CommGroup G] [CommGroup J] [TopologicalSpace G] [TopologicalSpace J]
    [IsTopologicalGroup J] [T2Space J] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (q : G →* J) (hq : IsOpenQuotientMap q) (m : J →* ℝ≥0ˣ) (hm : IsProperMap m)
    (ρ : Representation ℂ G E) (hc : Continuous fun p : G × E ↦ ρ p.1 p.2)
    (T : StrongDual ℂ E) (hT : ∀ g ∈ q.ker, ∀ f, T (ρ g f) = T f)
    (a : G) (ha : 1 < m (q a)) (hperiod : ∀ f, T (ρ a f) = T f)
    (f : E) (hf : T f ≠ 0) :
    ∃ (c : QuasiCharacter J) (U : StrongDual ℂ E), U f ≠ 0 ∧
      ∀ g x, U (ρ g x) = c (q g) * U x := by
  let H := (Subgroup.zpowers (q a)).topologicalClosure
  let Q := QuotientGroup.mk' H
  have : IsClosed (H : Set J) := (Subgroup.zpowers (q a)).isClosed_topologicalClosure
  have : CompactSpace (J ⧸ H) := sLocalThetaKernel_eq_closure_compactPeriod m hm (q a) ha
  let P : Subgroup G :=
    { carrier := {g | ∀ x, T (ρ g x) = T x}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv x ↦ by
        rw [map_mul]
        exact (hu (ρ v x)).trans (hv x)
      inv_mem' := fun {u} hu x ↦ by
        have h := hu (ρ u⁻¹ x)
        change T (ρ u (ρ u⁻¹ x)) = T (ρ u⁻¹ x) at h
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
        exact h.symm }
  obtain ⟨A, hcA, hA⟩ := sLocalThetaKernel_eq_closure_orbit q hq ρ hc T hT
  have hd (g : G) (hg : g ∈ (Q.comp q).ker) (x : E) : T (ρ g x) = T x := by
    have hclosed : IsClosed {j : J | A j x = T x} :=
      isClosed_eq (hcA.comp (continuous_id.prodMk continuous_const)) continuous_const
    rw [← hA]
    apply closure_minimal (t := {j : J | A j x = T x}) ?_ hclosed
      ((QuotientGroup.eq_one_iff _).mp hg : q g ∈ H)
    rintro _ ⟨n, rfl⟩
    change A (q a ^ n) x = T x
    rw [← map_zpow, hA]
    exact (P.zpow_mem (show a ∈ P from hperiod) n : a ^ n ∈ P) x
  let K : Subgroup (J ⧸ H) := ⊤
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_univ
  obtain ⟨χ, U, hUf, hU⟩ := sLocalThetaKernel_eq_closure_character (Q.comp q)
    (QuotientGroup.isOpenQuotientMap_mk.comp hq) K ρ hc T hd f hf
  let p : J →ₜ* K := ⟨Q.codRestrict K (fun _ ↦ trivial), continuous_quotient_mk'.subtype_mk _⟩
  let c : QuasiCharacter J := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ.comp p)
  exact ⟨c, U, hUf, fun g ↦ hU g trivial⟩

end

local notation "Gₛ" => (SAdeleRing F S)ˣ
local notation "Eₛ" => ℬₛ(S)
local notation "Lₛ" => schwartzBruhatUnitTranslate (R := SAdeleRing F S)
local notation "classₛ" => (QuotientGroup.mk' (sProjectedDiagonal F S))

/-- Distributions transforming by the character on lifts of norm-one classes.
In particular every distribution in this submodule is arithmetic-invariant. -/
private def sLocalThetaKernel_eq_closure_weightSpace (χ : PontryaginDual (J₁(S))) :
    Submodule ℂ (StrongDual ℂ Eₛ) where
  carrier := {T | ∀ (g : Gₛ) (hg : classₛ g ∈ J₁(S)) (f : Eₛ),
    T (Lₛ g f) = (χ ⟨classₛ g, hg⟩ : ℂ) * T f}
  zero_mem' := fun _ _ _ ↦ (mul_zero _).symm
  add_mem' {U V} hU hV g hg f := by
    change U (Lₛ g f) + V (Lₛ g f) = _ * (U f + V f)
    rw [hU g hg f, hV g hg f, mul_add]
  smul_mem' c U hU g hg f := by
    change c * U (Lₛ g f) = _ * (c * U f)
    rw [hU g hg f, mul_left_comm]

local notation "Wₛ(" χ ")" => sLocalThetaKernel_eq_closure_weightSpace χ

open Classical in
/-- The factors of the regularizing product on p. 288. At a finite place the
factor is a uniformizer difference. At an infinite place its generator is
specified by differentiation against continuous linear functionals. -/
private def sLocalThetaKernel_eq_closure_factorAt
    (v : S ⊕ (InfinitePlace F × ℕ)) (B : Eₛ →L[ℂ] Eₛ) : Prop :=
  match v with
  | .inl v => ∃ π : (v.val.adicCompletion F)ˣ,
      (Valued.v : Valuation (v.val.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer π.val ∧
      ∀ f, B f = f - Lₛ (MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v π))) f
  | .inr (w, j) => ∀ (T : StrongDual ℂ Eₛ) (f : Eₛ),
      let expUnit := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
      let b := (Units.map (adeleProjection F S).toMonoidHom).comp (singlePlaceIdeleNormSection F w)
      HasDerivAt (fun t : ℝ ↦ T (Lₛ (b (expUnit t)) f))
        (T (B f) - ((j : ℂ) / w.mult) * T f) 0

local notation "regularizingFactor" => fun B ↦ ∃ v, sLocalThetaKernel_eq_closure_factorAt v B
local notation "factorIndices(" m ")" => S ⊕ (InfinitePlace F × Fin ((m : ℕ) + 1))

section

attribute [local instance] instT2SIdeleCh06Sec1 instLocallyCompactSIdeleCh06Sec1

local notation "Testₛ" => BruhatCompactSupport Gₛ
local notation "Γₛ" => ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)ˣ

/-- Extension by zero carries the kernel of compact-test periodization into the
arithmetic difference span. Only linearity and equivariance of extension are used. -/
private theorem sLocalThetaKernel_eq_closure_compactTests (i : Testₛ →ₗ[ℂ] Eₛ)
    (hi : ∀ (u : Γₛ) b, i (sIdeleTestTranslate F S (sUnitEmbedding F S u) b) =
      Lₛ (sUnitEmbedding F S u) (i b)) :
    (sIdeleTestPeriodization F S).ker ≤ (Vₛ(S)).comap i := by
  obtain ⟨_, A, _, hA⟩ := Group.fg_iff'.mp (sIdeleClassGroup_finiteness F S).2.2.2.1
  rw [sIdeleTestPeriodization_ker F S A hA]
  refine iSup_le fun u ↦ iSup_le fun _ ↦ ?_
  rintro _ ⟨b, rfl⟩
  change i (b - sIdeleTestTranslate F S (sUnitEmbedding F S u) b) ∈ Vₛ(S)
  rw [map_sub, hi]
  exact Submodule.subset_span (Set.mem_range_self (u, i b))

/-- On units the two translation formulas agree. On the complement both sides
vanish because multiplication by a unit preserves the nonunits. -/
private theorem sLocalThetaKernel_eq_closure_extendTranslate (i : Testₛ →ₗ[ℂ] Eₛ)
    (hi : ∀ b (g : Gₛ), i b (Multiplicative.ofAdd g.val) = b.val g)
    (hzero : ∀ b (x : SAdeleRing F S), ¬ IsUnit x → i b (Multiplicative.ofAdd x) = 0)
    (g : Gₛ) (b : Testₛ) : i (sIdeleTestTranslate F S g b) = Lₛ g (i b) := by
  apply SchwartzBruhat.ext
  intro y
  change i _ (Multiplicative.ofAdd y.toAdd) = Lₛ g (i b) (Multiplicative.ofAdd y.toAdd)
  rw [schwartzBruhatUnitTranslate_apply]
  by_cases h : IsUnit y.toAdd
  · obtain ⟨u, hu⟩ := h
    rw [← hu, hi, sIdeleTestTranslate_apply]
    exact (hi b (g⁻¹ * u)).symm
  · exact (hzero _ _ h).trans (hzero b _ (fun hx ↦ h ((g⁻¹.isUnit_units_mul _).mp hx))).symm

/-- Subtracting the compactly supported correction beta times the lifted
periodization gives a test of exactly zero periodization. -/
private theorem sLocalThetaKernel_eq_closure_correct
    (h β c : Testₛ) (K : Set Gₛ)
    (hK : Function.support (sIdeleTestPeriodization F S h).val ⊆ classₛ '' K)
    (hβ : ∀ x ∈ K, (sIdeleTestPeriodization F S β).val (classₛ x) = 1)
    (hc : ∀ x, c.val x = β.val x * (sIdeleTestPeriodization F S h).val (classₛ x)) :
    h - c ∈ (sIdeleTestPeriodization F S).ker := by
  let P := sIdeleTestPeriodization F S
  apply LinearMap.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  apply Subtype.ext
  funext j
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ j
  have hs := (sIdeleTestPeriodization_hasSum F S β x).mul_right ((P h).val (classₛ x))
  have he (γ : Γₛ) : c.val (sUnitEmbedding F S γ * x) =
      β.val (sUnitEmbedding F S γ * x) * (P h).val (classₛ x) := by
    have hγ : classₛ (sUnitEmbedding F S γ) = 1 :=
      (sIdeleQuotient_mk_eq_one F S _).mpr ⟨γ, rfl⟩
    rw [hc, map_mul, hγ, one_mul]
  have hval := (sIdeleTestPeriodization_hasSum F S c x).unique (hs.congr_fun he)
  change (P h).val (classₛ x) = (P c).val (classₛ x)
  refine Eq.trans ?_ hval.symm
  change (P h).val (classₛ x) = (P β).val (classₛ x) * (P h).val (classₛ x)
  by_cases hz : (P h).val (classₛ x) = 0
  · rw [hz, mul_zero]
  · obtain ⟨y, hy, heq⟩ := hK hz
    have hb : (P β).val (classₛ x) = 1 := (congrArg (P β).val heq).symm.trans (hβ y hy)
    rw [hb, one_mul]

section

local notation "FiniteUnitsₛ" => (v : S) → (v.val.adicCompletionIntegers F).units

/-- Finite integral units embed as norm-one ideles. -/
private theorem cutoff_finiteUnit_normOne (u : FiniteUnitsₛ) :
    classₛ (sFiniteUnitIdele u) ∈ J₁(S) := by
  change sIdeleNorm F S (sFiniteUnitIdele u) = 1
  apply Units.ext
  simp only [sIdeleNorm, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    MonoidHom.pow_apply, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]
  change (∏ w : InfinitePlace F, ‖(1 : InfiniteAdeleRing F) w‖₊ ^ w.mult) *
    ∏ v : S, ‖(u v).val.val‖₊ = 1
  have hf (v : S) : ‖(u v).val.val‖₊ = 1 := NNReal.eq
    (Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (u v).property))
  have h1 (w : InfinitePlace F) : (1 : InfiniteAdeleRing F) w = 1 := rfl
  simp [hf, h1]

/-- Haar projection onto the restriction of the weight to the finite units
preserves the theta kernel and the value of every functional of that weight. -/
private theorem cutoff_finiteUnit_projection (χ : PontryaginDual (J₁(S))) :
    ∃ (η : PontryaginDual (FiniteUnitsₛ)) (P : Eₛ →L[ℂ] Eₛ),
      (∀ f, P f ∈ sAdeleSchwartzFiniteUnitIsotype F S η) ∧
      (∀ f ∈ Kₛ(S), P f ∈ Kₛ(S)) ∧
      ∀ U ∈ Wₛ(χ), ∀ f, U (P f) = U f := by
  let H := (FiniteUnitsₛ)
  let (v : S) : CompactSpace (v.val.adicCompletionIntegers F).units :=
    isCompact_iff_compactSpace.mp (Submonoid.units_isCompact
      (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)))
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let j : H →* Gₛ :=
    { toFun := sFiniteUnitIdele
      map_one' := rfl
      map_mul' := fun _ _ ↦ Units.ext (Prod.ext (one_mul _).symm rfl) }
  have hj : Continuous j := (sIdeleGroup_description F S).1.continuous_iff.mpr
    (continuous_const.prodMk (continuous_pi fun v ↦
      Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply v))))
  let k : H →ₜ* J₁(S) := ⟨((classₛ).comp j).codRestrict _ cutoff_finiteUnit_normOne,
    (QuotientGroup.continuous_mk.comp hj).subtype_mk _⟩
  let η := χ.comp k
  have hρ : Continuous fun z : H × Eₛ ↦ Lₛ (j z.1) z.2 :=
    continuous_sAdeleSchwartz_unitTranslate.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  let ρ : H →* (Eₛ →L[ℂ] Eₛ) :=
    { toFun := fun u ↦ ⟨unitTranslateEnd (j u), hρ.comp (continuous_const.prodMk continuous_id)⟩
      map_one' := ContinuousLinearMap.ext fun f ↦ LinearMap.congr_fun ((unitTranslateEnd.comp j).map_one) f
      map_mul' := fun u v ↦ ContinuousLinearMap.ext fun f ↦
        LinearMap.congr_fun ((unitTranslateEnd.comp j).map_mul u v) f }
  let : T2Space Eₛ := (sAdeleSchwartz_nuclear.{_, 0} F S).1
  let : CompleteSpace Eₛ := sAdeleSchwartz_complete F S
  let : LocallyConvexSpace ℝ Eₛ := (PolynormableSpace.withSeminorms ℂ Eₛ).toLocallyConvexSpace
  let : SeparatingDual ℂ Eₛ := polynormableSpace_separatingDual ℂ _
  let A (u : H) := star (η u : ℂ) • ρ u
  have hA : Continuous fun z : H × Eₛ ↦ A z.1 z.2 :=
    (show Continuous (fun z : H × Eₛ ↦ star (η z.1 : ℂ)) from by fun_prop).smul hρ
  obtain ⟨P, hP, -⟩ := existsUnique_pettisIntegral_continuousFamily μ isCompact_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) A hA
  have hav : IsPettisIsotypicAverageOn μ Set.univ ρ η P := by
    intro f
    rw [Measure.restrict_univ]
    exact hP f
  have hval (f : Eₛ) (U : StrongDual ℂ Eₛ) :
      U (P f) = ∫ u : H, star (η u : ℂ) * U (Lₛ (j u) f) ∂μ := by
    have h := LinearMap.congr_fun (hP f).2 U
    change U (P f) = ∫ u : H, U (star (η u : ℂ) • Lₛ (j u) f) ∂μ at h
    simpa only [map_smul, smul_eq_mul] using h
  refine ⟨η, P, fun f ↦ ?_, fun f hf ↦ ?_, fun U hU f ↦ ?_⟩
  · apply (mem_sAdeleSchwartzFiniteUnitIsotype η _).mpr
    apply (mem_actionIsotype ρ η _).mp
    rw [← compactActionAverage_range μ ρ hρ η P hav]
    exact ⟨f, rfl⟩
  · apply LinearMap.mem_ker.mpr
    apply ContinuousMap.ext
    intro x
    let ev : StrongDual ℂ Eₛ :=
      ⟨(ContinuousMap.evalCLM ℂ x).toLinearMap.comp (sLocalAdelicTheta F S), sLocalAdelicTheta_continuous_eval x⟩
    change ev (P f) = 0
    have he (u : H) : ev (Lₛ (j u) f) = 0 :=
      (sLocalAdelicTheta_unitTranslate (j u) x f).trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) _)
    simp only [hval, he, mul_zero, integral_zero]
  · rw [hval]
    have he (u : H) : U (Lₛ (j u) f) = (η u : ℂ) * U f := hU _ (k u).property f
    simp only [he, ← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Circle.normSq_coe, Complex.ofReal_one, one_mul, integral_const, probReal_univ, one_smul]

open Filter

local notation "expParam" => Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm

/-- Integrating the continuous derivative on a compact interval identifies the
increment of the test by point evaluations. The same identity then holds
against every distribution. -/
private theorem cutoff_dual_derivative (u v : ℝ → Eₛ) (hv : Continuous v)
    (hd : ∀ x t, HasDerivAt (fun s ↦ u s x) (v t x) t) (T : StrongDual ℂ Eₛ) :
    HasDerivAt (fun t ↦ T (u t)) (T (v 0)) 0 := by
  let : T2Space Eₛ := (sAdeleSchwartz_nuclear.{_, 0} F S).1
  let : CompleteSpace Eₛ := sAdeleSchwartz_complete F S
  let : LocallyConvexSpace ℝ Eₛ := (PolynormableSpace.withSeminorms ℂ Eₛ).toLocallyConvexSpace
  let : ContinuousSMul ℝ Eₛ := IsScalarTower.continuousSMul ℂ
  let ev (x : Multiplicative (SAdeleRing F S)) : StrongDual ℂ Eₛ :=
    ⟨(LinearMap.proj x).comp (schwartzBruhatSubmodule _).subtype, continuous_schwartzBruhat_eval x⟩
  have hFTC (a b : ℝ) (hab : a ≤ b) : T (u b) - T (u a) = ∫ s in a..b, T (v s) := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
    let C := closure (convexHull ℝ (insert 0 (v '' Set.Icc a b)))
    have hC : IsCompact C := (((isCompact_Icc.image hv).insert 0).totallyBounded.convexHull).closure.isCompact_of_isClosed isClosed_closure
    have hi (U : StrongDual ℂ Eₛ) : Integrable (fun s ↦ U (v s)) μ :=
      ((U.continuous.comp hv).intervalIntegrable a b).1
    obtain ⟨z, -, hz⟩ := exists_hasPettisIntegral_mem_smul_of_isCompact_convex μ hi hC
      (convex_convexHull ..).closure (subset_closure (subset_convexHull _ _ (Set.mem_insert _ _)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ subset_closure
        (subset_convexHull _ _ (Set.mem_insert_of_mem _ ⟨s, Set.Ioc_subset_Icc_self hs, rfl⟩)))
    have he (U : StrongDual ℂ Eₛ) : U z = ∫ s in a..b, U (v s) := by
      rw [intervalIntegral.integral_of_le hab]
      exact LinearMap.congr_fun hz.2 U
    have hzu : z = u b - u a := by
      apply SchwartzBruhat.ext
      intro x
      exact (he (ev x)).trans (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd x t)
        (((ev x).continuous.comp hv).intervalIntegrable a b))
    rw [← map_sub, ← hzu, he]
  have h (t : ℝ) : T (u t) = T (u 0) + ∫ s in 0..t, T (v s) := by
    rcases le_total 0 t with ht | ht
    · rw [← hFTC 0 t ht]
      abel
    · rw [intervalIntegral.integral_symm, ← hFTC t 0 ht]
      abel
  have hc := T.continuous.comp hv
  apply HasDerivAt.congr_of_eventuallyEq _ (.of_forall h)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

/-- A positive-real slope gives the ordinary derivative after exponential reparametrization. -/
private theorem cutoff_log_deriv_of_slope (A : ℝ≥0ˣ → ℂ) (v : ℂ)
    (h : Tendsto (fun t : ℝ≥0ˣ ↦ (A t - A 1) / (((t.val : ℝ) : ℂ) - 1)) (𝓝[≠] 1) (𝓝 v)) :
    HasDerivAt (fun s : ℝ ↦ A (expParam s)) v 0 := by
  let E : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have h0 : E 0 = 1 := Units.ext (NNReal.coe_inj.mp Real.exp_zero)
  have hE : Tendsto E (𝓝[≠] 0) (𝓝[≠] 1) := by
    rw [← h0]
    refine tendsto_nhdsWithin_iff.mpr ⟨E.continuous.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he ↦ ht (E.injective he)
  have he : HasDerivAt (fun t : ℝ ↦ (Real.exp t : ℂ)) 1 0 := by
    simpa only [Real.exp_zero, Complex.ofReal_one] using (Real.hasDerivAt_exp 0).ofReal_comp
  have hp := (h.comp hE).mul he.tendsto_slope
  rw [mul_one] at hp
  change HasDerivAt (A ∘ E) v 0
  rw [hasDerivAt_iff_tendsto_slope]
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : (Real.exp t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (Real.exp_injective
    ((Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)).trans Real.exp_zero.symm))
  change ((A (E t) - A 1) / ((Real.exp t : ℂ) - 1)) * _ = _
  simp only [slope_def_module, sub_zero, Real.exp_zero, Complex.ofReal_one, Function.comp_apply, h0,
    Complex.real_smul]
  field_simp [hn]

/-- The additive directional derivative along the inverse one-parameter group
is the generator for translations. -/
private theorem cutoff_generator (b : ℝ≥0ˣ →ₜ* Gₛ) :
    ∃ D : Eₛ →L[ℂ] Eₛ,
      (∀ (U : StrongDual ℂ Eₛ) f, HasDerivAt (fun t ↦ U (Lₛ (b (expParam t)) f)) (U (D f)) 0) ∧
      ∀ g f, D (Lₛ g f) = Lₛ g (D f) := by
  let γ := b⁻¹
  let D : Eₛ →L[ℂ] Eₛ := ⟨sAdeleDirectionalDeriv F S γ, sAdeleDirectionalDeriv_continuous F S γ⟩
  have h0 : expParam (0 : ℝ) = 1 := Units.ext (NNReal.coe_inj.mp Real.exp_zero)
  have hd (f : Eₛ) (x : SAdeleRing F S) : HasDerivAt
      (fun t : ℝ ↦ Lₛ (b (expParam t)) f (Multiplicative.ofAdd x)) (D f (Multiplicative.ofAdd x)) 0 := by
    apply cutoff_log_deriv_of_slope (fun r ↦ f (Multiplicative.ofAdd ((γ r).val * x)))
    simpa only [D, ContinuousLinearMap.coe_mk', map_one, Units.val_one, one_mul] using sAdeleDirectionalDeriv_tendsto F S γ f x
  refine ⟨D, fun U f ↦ ?_, fun g f ↦ ?_⟩
  · let L (t : ℝ) := Lₛ (b (expParam t))
    have hadd (a t : ℝ) : expParam (t-a) * expParam a = expParam t := Units.ext (NNReal.coe_inj.mp
      ((Real.exp_add (t-a) a).symm.trans (congrArg Real.exp (sub_add_cancel t a))))
    have hd' (x : Multiplicative (SAdeleRing F S)) (a : ℝ) :
        HasDerivAt (fun t ↦ L t f x) (L a (D f) x) a := by
      let y := (b (expParam a))⁻¹.val * x.toAdd
      have h : HasDerivAt (fun t ↦ L t f (Multiplicative.ofAdd y)) (D f (Multiplicative.ofAdd y)) (a-a) :=
        (sub_self a).symm ▸ hd f y
      apply (h.comp_sub_const a a).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro t
      change f (Multiplicative.ofAdd ((b (expParam t))⁻¹.val * x.toAdd)) =
        f (Multiplicative.ofAdd ((b (expParam (t-a)))⁻¹.val * ((b (expParam a))⁻¹.val * x.toAdd)))
      have he : b (expParam (t-a)) * b (expParam a) = b (expParam t) :=
        (b.map_mul (expParam (t-a)) (expParam a)).symm.trans (congrArg b (hadd a t))
      rw [← mul_assoc, ← Units.val_mul, ← mul_inv, he]
    have hc : Continuous (fun t ↦ L t (D f)) :=
      continuous_sAdeleSchwartz_unitTranslate.comp ((b.continuous.comp (expParam).continuous).prodMk continuous_const)
    have h := cutoff_dual_derivative (fun t ↦ L t f) (fun t ↦ L t (D f)) hc hd' U
    have he : L 0 (D f) = D f := by
      change unitTranslateEnd (b (expParam 0)) (D f) = D f
      have hb : b (expParam 0) = 1 := (congrArg b h0).trans b.map_one
      rw [hb, map_one, one_apply_eq_self]
    exact he ▸ h
  · apply SchwartzBruhat.ext
    intro x
    have ha := hd (Lₛ g f) x.toAdd
    have hb := hd f (g⁻¹.val * x.toAdd)
    apply ha.unique (hb.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
    change f (Multiplicative.ofAdd (g⁻¹.val * (_ * x.toAdd))) =
      f (Multiplicative.ofAdd (_ * (g⁻¹.val * x.toAdd)))
    rw [mul_left_comm]

/-- The uniformizer differences and the shifted infinitesimal generators exist
on the original additive space and commute with all translations. -/
private theorem cutoff_regularizingFactors :
    ∃ A : (S ⊕ (InfinitePlace F × ℕ)) → (Eₛ →L[ℂ] Eₛ), ∀ v,
      sLocalThetaKernel_eq_closure_factorAt v (A v) ∧
        ∀ (g : Gₛ) f, A v (Lₛ g f) = Lₛ g (A v f) := by
  classical
  refine Classical.axiomOfChoice (r := fun (v : (S ⊕ (InfinitePlace F × ℕ))) (B : Eₛ →L[ℂ] Eₛ) ↦
    sLocalThetaKernel_eq_closure_factorAt v B ∧
      ∀ g f, B (Lₛ g f) = Lₛ g (B f)) ?_
  rintro (v | ⟨w,j⟩)
  · let val := (Valued.v : Valuation (v.val.adicCompletion F) (WithZero (Multiplicative ℤ)))
    obtain ⟨t, ht⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
    let π : (v.val.adicCompletion F)ˣ := Units.mk0 t.val ht.ne_zero
    let a : Gₛ := MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v π))
    let L : Eₛ →L[ℂ] Eₛ := ⟨unitTranslateEnd a,
      continuous_sAdeleSchwartz_unitTranslate.comp (continuous_const.prodMk continuous_id)⟩
    refine ⟨ContinuousLinearMap.id ℂ Eₛ - L, ⟨π, ht, fun _ ↦ rfl⟩, fun g f ↦ ?_⟩
    change Lₛ g f - unitTranslateEnd a (unitTranslateEnd g f) = unitTranslateEnd g (f - unitTranslateEnd a f)
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_comm a g, map_mul]
    rfl
  · let b : ℝ≥0ˣ →ₜ* Gₛ := ⟨(Units.map (adeleProjection F S).toMonoidHom).comp
      (singlePlaceIdeleNormSection F w), ((continuous_adeleProjection F S).units_map _).comp
        (singlePlaceIdeleNormSection_continuous F w)⟩
    obtain ⟨D, hd, hcomm⟩ := cutoff_generator b
    let c := (j : ℂ) / w.mult
    refine ⟨D + c • ContinuousLinearMap.id ℂ Eₛ, fun U f ↦ ?_, fun g f ↦ ?_⟩
    · change HasDerivAt _ (U (D f + c • f) - c * U f) 0
      rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_right]
      exact hd U f
    · change D (Lₛ g f) + c • unitTranslateEnd g f = unitTranslateEnd g (D f + c • f)
      rw [map_add, map_smul, hcomm]
      rfl

open scoped Classical

local notation "ArchTest" => SchwartzMap (mixedEmbedding.mixedSpace F) ℂ
local notation "archSeminorms" => schwartzSeminormFamily ℂ (mixedEmbedding.mixedSpace F) ℂ

/-- On finitely many coefficient spaces the restrictions of the distribution
are controlled by a single finite set of weights and derivative orders. -/
private theorem cutoff_uniform_order {k : ℕ} (M : Fin k → ArchTest →L[ℂ] Eₛ) (T : StrongDual ℂ Eₛ) :
    ∃ I : Finset (ℕ × ℕ), ∃ C : ℝ≥0, ∀ j (a : ArchTest), ‖T (M j a)‖ ≤ C * I.sup archSeminorms a := by
  classical
  let q (j : Fin k) := (normSeminorm ℂ ℂ).comp (T.comp (M j)).toLinearMap
  let p := Finset.univ.sup q
  have hc : Continuous p := Seminorm.continuous_finsetSup fun j _ ↦ continuous_norm.comp (T.comp (M j)).continuous
  obtain ⟨I, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ _ ℂ) p hc
  exact ⟨I, C, fun j a ↦ (Seminorm.le_def.mp (Finset.le_sup (f := q) (Finset.mem_univ j)) a).trans (hC a)⟩

local notation "AllPlaces" => S ⊕ (InfinitePlace F × ℕ)
local notation "Endₛ" => Eₛ →L[ℂ] Eₛ
local notation "archIndex(" m ")" => InfinitePlace F × Fin ((m : ℕ) + 1)

/-- A translation-equivariant endomorphism commutes with every regularizing
factor. For an Euler factor, differentiate the equivariance after evaluation. -/
private theorem cutoff_factor_commutes (v : AllPlaces) (B M : Endₛ)
    (hv : sLocalThetaKernel_eq_closure_factorAt v B) (hM : ∀ g f, M (Lₛ g f) = Lₛ g (M f)) :
    Commute B M := by
  classical
  ext f x
  rcases v with v | ⟨w,j⟩
  · obtain ⟨π, -, he⟩ := hv
    change B (M f) x = M (B f) x
    rw [he, he, map_sub, hM]
  · let U : StrongDual ℂ Eₛ :=
      ⟨(LinearMap.proj x).comp (schwartzBruhatSubmodule _).subtype, continuous_schwartzBruhat_eval x⟩
    have h₁ := hv U (M f)
    have h₂ := hv (U.comp M) f
    have hd := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ congrArg U (hM _ f).symm))
    exact sub_left_inj.mp hd

/-- Composing a list of continuous endomorphisms agrees with their right fold on tests. -/
private theorem cutoff_prod_apply (l : List Endₛ) (f : Eₛ) :
    l.prod f = l.foldr (fun B x ↦ B x) f := by
  induction l with
  | nil => rfl
  | cons b l ih => exact congrArg b ih

/-- A product of equivariant endomorphisms is equivariant. -/
private theorem cutoff_prod_translate (l : List Endₛ)
    (hl : ∀ B ∈ l, ∀ g f, B (Lₛ g f) = Lₛ g (B f)) (g : Gₛ) (f : Eₛ) :
    l.prod (Lₛ g f) = Lₛ g (l.prod f) := by
  induction l with
  | nil => rfl
  | cons B l ih =>
    change B (l.prod (Lₛ g f)) = Lₛ g (B (l.prod f))
    rw [ih (fun C hC ↦ hl C (List.mem_cons_of_mem _ hC)), hl B List.mem_cons_self]

/-- The full product may be taken with all finite differences first. -/
private theorem cutoff_split_product (A : AllPlaces → Endₛ)
    (hA : ∀ v, sLocalThetaKernel_eq_closure_factorAt v (A v) ∧
      ∀ g f, A v (Lₛ g f) = Lₛ g (A v f)) (m : ℕ) :
    let a : factorIndices(m) → Endₛ := fun i ↦ A (i.map id fun wj ↦ (wj.1, wj.2.val))
    (Finset.univ.toList.map a).prod =
      ((Finset.univ : Finset (archIndex(m))).toList.map fun wj ↦ A (.inr (wj.1,wj.2.val))).prod *
      ((Finset.univ : Finset S).toList.map fun v ↦ A (.inl v)).prod := by
  classical
  intro a
  let I := (Finset.univ : Finset (archIndex(m))).toList
  let J := (Finset.univ : Finset S).toList
  have perm : (Finset.univ : Finset (factorIndices(m))).toList.Perm (I.map Sum.inr ++ J.map Sum.inl) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
    · apply List.Nodup.append
      · exact (Finset.nodup_toList _).map Sum.inr_injective
      · exact (Finset.nodup_toList _).map Sum.inl_injective
      · intro v h₁ h₂
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp h₁
        obtain ⟨y, -, h⟩ := List.mem_map.mp h₂
        cases h
    · ext v
      cases v <;> simp [I, J]
  have hc (v w : factorIndices(m)) : Commute (a v) (a w) :=
    cutoff_factor_commutes _ _ _ (hA _).1 (hA _).2
  have h := (perm.map a).prod_eq' (List.pairwise_map.mpr
    (List.pairwise_of_forall hc))
  simpa only [List.map_append, List.prod_append, List.map_map, a, I, J, Function.comp_def, Sum.map_inr, Sum.map_inl, id_eq] using h

/-- Arithmetic differences are stable under a translation-equivariant operator. -/
private theorem cutoff_map_differences (M : Endₛ) (hM : ∀ g f, M (Lₛ g f) = Lₛ g (M f)) :
    Vₛ(S) ≤ (Vₛ(S)).comap M.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, f⟩, rfl⟩
  change M (f - Lₛ _ f) ∈ Vₛ(S)
  rw [map_sub, hM]
  exact Submodule.subset_span ⟨(u, M f), rfl⟩

/-- Each finite difference preserves the theta kernel by translation equivariance. -/
private theorem cutoff_finite_kernel (v : S) (B : Endₛ)
    (h : sLocalThetaKernel_eq_closure_factorAt (.inl v) B) (f : Eₛ) (hf : f ∈ Kₛ(S)) :
    B f ∈ Kₛ(S) := by
  obtain ⟨π, -, hB⟩ := h
  rw [hB]
  apply (Kₛ(S)).sub_mem hf
  apply LinearMap.mem_ker.mpr
  apply ContinuousMap.ext
  intro x
  exact (sLocalAdelicTheta_unitTranslate _ x f).trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) _)

local notation "Finites" => (v : S) → v.val.adicCompletion F
local notation "finFactors(" A ")" => (Finset.univ.toList.map fun v : S ↦ A (Sum.inl v)).prod
local notation "archFactors(" A ", " m ")" =>
  ((Finset.univ : Finset (archIndex(m))).toList.map fun wj ↦ A (Sum.inr (wj.1, wj.2.val))).prod

/-- Each coefficient map inserts a fixed finite test on a single valuation shell. -/
private def cutoff_shellTemplates {k : ℕ} (M : Fin k → ArchTest →L[ℂ] Eₛ) : Prop :=
  ∃ (t : Fin k → Finites → ℂ) (r : Fin k → S → ℝ≥0),
    (∀ j v, 0 < r j v) ∧ (∀ j x, t j x ≠ 0 → ∀ v, ‖x v‖₊ = r j v) ∧
    ∀ j (a : ArchTest) (x : SAdeleRing F S), M j a (Multiplicative.ofAdd x) =
      a (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * t j x.2

open scoped TensorProduct

local notation "Lv(" v ")" => HeightOneSpectrum.adicCompletion F v
local notation "Uv(" v ")" => (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v)).units
local notation "Shells" => (v : S) → (Lv(v.val)ˣ ⧸ Uv(v.val))
local notation "FinIdeles" => (v : S) → Lv(v.val)ˣ
local notation "LocalTests" => (v : S) → SchwartzBruhat (Multiplicative (Lv(v.val)))
local notation "shell(" x ")" => (fun v : S ↦ (QuotientGroup.mk (x v) : Lv(v.val)ˣ ⧸ Uv(v.val)))

/-- Restrict a finite-place character test to the compact open unit shell.
Its inverse-character values implement the convention for left translations. -/
private theorem cutoff_local_shell (v : HeightOneSpectrum (𝓞 F)) (η : PontryaginDual Uv(v)) :
    ∃ ψ : SchwartzBruhat (Multiplicative (Lv(v))),
      (∀ u : Uv(v), ψ (Multiplicative.ofAdd u.val.val) = (η u : ℂ)⁻¹) ∧
      ∀ x : Lv(v), ψ (Multiplicative.ofAdd x) ≠ 0 → ∃ u : Uv(v), u.val.val = x := by
  classical
  let : ProperSpace Lv(v) := properSpace_adicCompletion v
  let : LocallyCompactSpace Lv(v)ˣ := (Units.isOpenEmbedding_val (R := Lv(v))).locallyCompactSpace
  have hc : IsCompact (Uv(v) : Set Lv(v)ˣ) := Submonoid.units_isCompact
    (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v))
  obtain ⟨e, he⟩ := lcaDualQuotient_equiv_subgroupDual Uv(v) hc.isClosed
  obtain ⟨ξ, hξ⟩ := QuotientGroup.mk_surjective (e.symm η)
  let χ : QuasiCharacter Lv(v)ˣ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp ξ
  have heη := (congrArg e hξ).trans (e.apply_symm_apply η)
  have hχ (u : Uv(v)) : χ u.val = (η u : ℂ) :=
    congrArg Subtype.val ((he ξ u).symm.trans (congrArg (fun f : PontryaginDual Uv(v) ↦ f u) heη))
  let f := finiteStandardGaussian_prev v χ
  let U : Set Lv(v) := Units.val '' (Uv(v) : Set Lv(v)ˣ)
  have hU : IsClopen U := ⟨(hc.image Units.continuous_val).isClosed,
    (Units.isOpenEmbedding_val (R := Lv(v))).isOpenMap _ (Submonoid.isOpen_units
      (Valued.isOpen_valuationSubring _))⟩
  let t := LocallyConstant.charFn ℂ hU
  let b (x : Lv(v)) := t x * f (Multiplicative.ofAdd x)
  have hb0 (x : Lv(v)) (hx : x ∉ U) : b x = 0 := by
    change t x * _ = 0
    rw [show t x = 0 from (LocallyConstant.charFn_eq_zero ℂ x hU).mpr hx, zero_mul]
  have hloc := ((mem_finitePlaceSchwartz_iff F v _).mp ⟨f, fun _ ↦ rfl⟩).1
  obtain ⟨ψ, hψ⟩ := (mem_finitePlaceSchwartz_iff F v b).mpr ⟨t.isLocallyConstant.mul hloc,
    HasCompactSupport.intro (hc.image Units.continuous_val) fun x hx ↦ hb0 x hx⟩
  refine ⟨ψ, fun u ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hψ]
    have hu : u.val.val ∈ U := ⟨u.val, u.property, rfl⟩
    change t u.val.val * _ = _
    rw [show t u.val.val = 1 from (LocallyConstant.charFn_eq_one ℂ _ hU).mpr hu, one_mul]
    exact (finiteStandardGaussian_integerUnit_prev v χ u.val u.property).trans (congrArg Inv.inv (hχ u))
  · by_contra! hn
    have hxU : x ∉ U := fun ⟨a, ha, hax⟩ ↦ hn ⟨a, ha⟩ hax
    exact hx ((hψ _).trans (hb0 x hxU))

/-- The product of the local unit-shell tests has the prescribed joint character. -/
private theorem cutoff_unit_shell (η : PontryaginDual (FiniteUnitsₛ)) :
    ∃ ψ : LocalTests,
      (∀ u : FiniteUnitsₛ, ∏ v : S, ψ v (Multiplicative.ofAdd (u v).val.val) = (η u : ℂ)⁻¹) ∧
      ∀ v (x : Lv(v.val)), ψ v (Multiplicative.ofAdd x) ≠ 0 → ∃ u : Uv(v.val), u.val.val = x := by
  classical
  let c (v : S) : PontryaginDual Uv(v.val) := η.comp
    ⟨MonoidHom.mulSingle (fun v : S ↦ Uv(v.val)) v, continuous_mulSingle (A := fun v : S ↦ Uv(v.val)) v⟩
  choose ψ he hs using fun v : S ↦ cutoff_local_shell v.val (c v)
  refine ⟨ψ, fun u ↦ ?_, hs⟩
  rw [Finset.prod_congr rfl (fun v _ ↦ he v (u v)), Finset.prod_inv_distrib]
  congr 1
  change (∏ v : S, Circle.coeHom (η (Pi.mulSingle v (u v)))) = Circle.coeHom (η u)
  rw [← map_prod, ← map_prod]
  congr 2
  funext v
  simp only [Finset.prod_apply]
  simp

/-- Insert the product of translated local shell tests, continuously in its
Archimedean coefficient. -/
private theorem cutoff_shell_map (ψ : LocalTests) (z : FinIdeles) :
    ∃ M : ArchTest →L[ℂ] Eₛ, ∀ (a : ArchTest) (x : SAdeleRing F S),
      M a (Multiplicative.ofAdd x) = a (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
        ∏ v, ψ v (Multiplicative.ofAdd ((z v)⁻¹.val * x.2 v)) := by
  let X := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let Y := FinestLocallyConvex (⨂[ℂ] v : S, SchwartzBruhat (Multiplicative (Lv(v.val))))
  let t (v : S) := schwartzBruhatUnitTranslate (z v) (ψ v)
  let s : Y := ⨂ₜ[ℂ] v, t v
  let L : X →ₗ[ℂ] InductiveTensor X Y := (TensorProduct.mk ℂ X Y).flip s
  have hL : Continuous L := (withGeneratingSeminorms_spec _ _).continuous_of_continuous_comp L
    (fun q ↦ q.property.2 s)
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨E, hE⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  refine ⟨E.toContinuousLinearMap.comp ((⟨L, hL⟩ : X →L[ℂ] InductiveTensor X Y).comp J.toContinuousLinearMap),
    fun a x ↦ (hE (J a) t x).trans ?_⟩
  rw [hJ]
  rfl

/-- A local test vanishing at zero meets only finitely many multiplicative
classes modulo the integer units. The support on the units is compact and
the local quotient is discrete. -/
private theorem cutoff_local_classes (v : HeightOneSpectrum (𝓞 F))
    (f : SchwartzBruhat (Multiplicative (Lv(v)))) (hf : f (Multiplicative.ofAdd 0) = 0) :
    ∃ t : Finset (Lv(v)ˣ ⧸ Uv(v)), ∀ y : Lv(v)ˣ, f (Multiplicative.ofAdd y.val) ≠ 0 →
      QuotientGroup.mk y ∈ t := by
  let : DiscreteTopology (Lv(v)ˣ ⧸ Uv(v)) := QuotientGroup.discreteTopology
    (Submonoid.isOpen_units (Valued.isOpen_valuationSubring _))
  have h := ((exists_finitePlaceSchwartz_zeroExtension_iff v _).mp ⟨f, hf, fun _ ↦ rfl⟩).2
  let q : Lv(v)ˣ → Lv(v)ˣ ⧸ Uv(v) := QuotientGroup.mk
  have ht := (h.image (f := q) QuotientGroup.continuous_mk).finite_of_discrete
  exact ⟨ht.toFinset, fun y hy ↦ ht.mem_toFinset.mpr ⟨y, subset_tsupport _ hy, rfl⟩⟩

/-- On the additive subspace vanishing along the finite coordinate hyperplanes,
every finite slice is an Archimedean Schwartz function, and the nonzero slices
occupy just finitely many joint valuation shells. -/
private theorem cutoff_slices (f : Eₛ) (hf : f ∈ sAdeleFiniteZeroSchwartz S S) :
    (∀ y : FinIdeles, ∃ a : ArchTest, ∀ x : InfiniteAdeleRing F,
      a (InfiniteAdeleRing.ringEquiv_mixedSpace F x) =
        f (Multiplicative.ofAdd (x, fun v ↦ (y v).val))) ∧
    ∃ t : Finset Shells, ∀ (x : InfiniteAdeleRing F) (y : FinIdeles),
      f (Multiplicative.ofAdd (x, fun v ↦ (y v).val)) ≠ 0 → shell(y) ∈ t := by
  classical
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  rw [sAdeleFiniteZeroSchwartz_eq_span_tmul] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, g, hg, rfl⟩ := hf
    let coeff (y : FinIdeles) := ∏ v, g v (Multiplicative.ofAdd (y v).val)
    have he := (sAdeleSchwartz_inductiveTensor_equiv F S).choose_spec a g
    choose N hN using fun v : S ↦ cutoff_local_classes v.val (g v) (hg v v.property)
    refine ⟨fun y ↦ ⟨coeff y • J.symm a, fun x ↦ ?_⟩, Fintype.piFinset N, fun x y hn ↦ ?_⟩
    · change coeff y * J.symm a (InfiniteAdeleRing.ringEquiv_mixedSpace F x) = _
      have hja : J.symm a (InfiniteAdeleRing.ringEquiv_mixedSpace F x) = a (Multiplicative.ofAdd x) :=
        (hJ (J.symm a) x).symm.trans (congrArg (fun h : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) ↦
          h (Multiplicative.ofAdd x)) (J.apply_symm_apply a))
      exact ((congrArg (coeff y * ·) hja).trans (mul_comm _ _)).trans (he (x, fun v ↦ (y v).val)).symm
    · apply Fintype.mem_piFinset.mpr
      intro v
      apply hN v (y v)
      intro hz
      exact hn ((he (x, fun j ↦ (y j).val)).trans (by
        change _ * (∏ j : S, g j (Multiplicative.ofAdd (y j).val)) = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ v) hz, mul_zero]))
  | zero => exact ⟨fun _ ↦ ⟨0, fun _ ↦ rfl⟩, ∅, fun _ _ hn ↦ (hn rfl).elim⟩
  | add f g _ _ hf hg =>
    obtain ⟨N, hN⟩ := hf.2
    obtain ⟨M, hM⟩ := hg.2
    refine ⟨fun y ↦ ?_, N ∪ M, fun x y hn ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hf.1 y
      obtain ⟨b, hb⟩ := hg.1 y
      exact ⟨a+b, fun x ↦ congrArg₂ (·+·) (ha x) (hb x)⟩
    · by_contra h
      have h₁ := not_or.mp (fun h' ↦ h (Finset.mem_union.mpr h'))
      exact hn ((congrArg₂ (·+·) (not_ne_iff.mp (mt (hN x y) h₁.1))
        (not_ne_iff.mp (mt (hM x y) h₁.2))).trans (add_zero _))
  | smul c f _ hf =>
    obtain ⟨N, hN⟩ := hf.2
    refine ⟨fun y ↦ ?_, N, fun x y hn ↦ hN x y (fun h ↦ hn ?_)⟩
    · obtain ⟨a, ha⟩ := hf.1 y
      exact ⟨c • a, fun x ↦ congrArg (c * ·) (ha x)⟩
    · exact (congrArg (c * ·) h).trans (mul_zero _)

local notation "finPart(" g ")" => MulEquiv.piUnits (MulEquiv.prodUnits g).2
local notation "archPart(" g ")" => (MulEquiv.prodUnits g).1
local notation "finVal(" z ")" => (fun v : S ↦ (z v : Lv(v.val)ˣ).val)
local notation "uVal(" u ")" => (fun v : S ↦ (u v : Uv(v.val)).val)

/-- There are finitely many joint valuation classes modulo S-unit valuations. -/
private theorem cutoff_finite_shell_classes :
    Finite (Shells ⧸ (sUnitLocalClasses F S S).range) := by
  classical
  let := (sIdeleClassGroup_finiteness F ∅).2.2.2.2.2
  have h := picard_localization_exact_orders F ∅ S (Finset.empty_subset S)
  dsimp only at h
  rw [Finset.sdiff_empty] at h
  obtain ⟨i, hi, -⟩ := h
  let : Finite ((S → Multiplicative ℤ) ⧸ (sUnitOrders F S S).range) := Finite.of_injective i hi
  obtain ⟨e, -⟩ := sUnitLocalClasses_valuationQuotient F S S
  exact Finite.of_injective e e.injective

/-- The finite class of an embedded S-unit is its coordinate in the
localization sequence. -/
private theorem cutoff_diagonal_class (γ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (v : S) :
    let g : Γₛ := (S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F γ
    (QuotientGroup.mk (finPart(diagₛ(S) g) v) : Lv(v.val)ˣ ⧸ Uv(v.val)) = sUnitLocalClasses F S S γ v := by
  intro g
  let u : Lv(v.val)ˣ := Units.map (algebraMap F (Lv(v.val))).toMonoidHom γ.val
  have h : finPart(diagₛ(S) g) v = u := Units.ext rfl
  exact congrArg (fun x : Lv(v.val)ˣ ↦ (QuotientGroup.mk x : Lv(v.val)ˣ ⧸ Uv(v.val))) h

/-- Two valuation vectors in the same class differ by an S-unit, place by
place up to an integral unit. -/
private theorem cutoff_shell_translate (z r : FinIdeles)
    (h : (shell(z) : Shells) / shell(r) ∈ (sUnitLocalClasses F S S).range) :
    ∃ (γ : Γₛ) (u : FiniteUnitsₛ), z = finPart(diagₛ(S) γ) * r * uVal(u) := by
  obtain ⟨γ, hγ⟩ := h
  let g : Γₛ := (S : Set (HeightOneSpectrum (𝓞 F))).unitEquivUnitsInteger F γ
  let d := finPart(diagₛ(S) g) * r
  have hu (v : S) : z v / d v ∈ Uv(v.val) := by
    apply QuotientGroup.eq_iff_div_mem.mp
    change QuotientGroup.mk (z v) = QuotientGroup.mk (finPart(diagₛ(S) g) v * r v)
    rw [QuotientGroup.mk_mul, cutoff_diagonal_class γ v]
    exact (div_mul_cancel (shell(z) v) (shell(r) v)).symm.trans
      (congrArg (· * shell(r) v) (congrFun hγ v).symm)
  let u (v : S) : Uv(v.val) := ⟨z v / d v, hu v⟩
  exact ⟨g, u, funext fun v ↦ (mul_div_cancel (d v) (z v)).symm⟩

/-- The quotient of the finite valuation classes by S-units injects into
the Picard group of the integers. Lift its elements once, before any test
or distribution is specified. -/
private theorem cutoff_shell_representatives :
    ∃ (k : ℕ) (r : Fin k → FinIdeles), ∀ z : FinIdeles,
      ∃ (j : Fin k) (γ : Γₛ) (u : FiniteUnitsₛ), z = finPart(diagₛ(S) γ) * r j * uVal(u) := by
  classical
  let Q := Shells ⧸ (sUnitLocalClasses F S S).range
  let : Finite Q := cutoff_finite_shell_classes
  let : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let r (c : Q) (v : S) : Lv(v.val)ˣ := (c.out v).out
  have hr (c : Q) : shell(r c) = c.out := funext fun v ↦ (c.out v).out_eq
  refine ⟨_, fun j ↦ r (e.symm j), fun z ↦ ?_⟩
  let c : Q := QuotientGroup.mk (shell(z))
  have hc : (QuotientGroup.mk (shell(z)) : Q) = QuotientGroup.mk (shell(r c)) :=
    c.out_eq.symm.trans (congrArg QuotientGroup.mk (hr c).symm)
  obtain ⟨g, u, h⟩ := cutoff_shell_translate z (r c)
    ((QuotientGroup.eq_iff_div_mem (N := (sUnitLocalClasses F S S).range)).mp hc)
  exact ⟨e c, g, u, h.trans (congrArg (fun q : Q ↦ finPart(diagₛ(S) g) * r q * uVal(u))
    (e.symm_apply_apply c).symm)⟩

/-- Collect the finite test into one weight. It vanishes off the unit shell,
takes inverse-character values there, and transforms by the character. -/
private theorem cutoff_shell_weight (η : PontryaginDual (FiniteUnitsₛ)) :
    ∃ (w : Finites → ℂ) (M : FinIdeles → ArchTest →L[ℂ] Eₛ),
      (∀ u : FiniteUnitsₛ, w (finVal(uVal(u))) = (η u : ℂ)⁻¹) ∧
      (∀ y, w y ≠ 0 → ∃ u : FiniteUnitsₛ, finVal(uVal(u)) = y) ∧
      (∀ (u : FiniteUnitsₛ) y, w (finVal(uVal(u)⁻¹) * y) = (η u : ℂ) * w y) ∧
      ∀ z (a : ArchTest) (x : SAdeleRing F S), M z a (Multiplicative.ofAdd x) =
        a (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * w (finVal(z⁻¹) * x.2) := by
  classical
  obtain ⟨ψ, hu, hs⟩ := cutoff_unit_shell η
  choose M hM using cutoff_shell_map ψ
  let w (y : Finites) := ∏ v : S, ψ v (Multiplicative.ofAdd (y v))
  have hU (y : Finites) (hy : w y ≠ 0) : ∃ u : FiniteUnitsₛ, finVal(uVal(u)) = y := by
    choose u he using fun v : S ↦ hs v (y v) (fun hz ↦ hy (Finset.prod_eq_zero (Finset.mem_univ v) hz))
    exact ⟨u, funext he⟩
  refine ⟨w, M, hu, hU, fun u y ↦ ?_, hM⟩
  by_cases h : ∃ k : FiniteUnitsₛ, finVal(uVal(k)) = y
  · obtain ⟨k, rfl⟩ := h
    change w (finVal(uVal(u⁻¹ * k))) = (η u : ℂ) * w (finVal(uVal(k)))
    rw [show w (finVal(uVal(u⁻¹ * k))) = _ from hu _, show w (finVal(uVal(k))) = _ from hu _,
      map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, mul_inv, inv_inv, mul_comm]
  · have h0 := not_ne_iff.mp (mt (hU y) h)
    rw [h0, mul_zero]
    by_contra hz
    obtain ⟨k, hk⟩ := hU _ hz
    apply h
    refine ⟨u * k, ?_⟩
    change finVal(uVal(u)) * finVal(uVal(k)) = y
    rw [hk, ← mul_assoc]
    have hi : finVal(uVal(u)) * finVal(uVal(u)⁻¹) = 1 := funext fun v ↦ (u v).val.val_inv
    rw [hi, one_mul]

/-- Each finite factor kills its coordinate plane, and the other finite
dilations preserve that plane. -/
private theorem cutoff_finite_zero (A : AllPlaces → Endₛ)
    (hfin : ∀ v : S, sLocalThetaKernel_eq_closure_factorAt (.inl v) (A (.inl v))) (f : Eₛ) :
    finFactors(A) f ∈ sAdeleFiniteZeroSchwartz S S := by
  classical
  choose π _ hπ using hfin
  let g (v : S) : Gₛ := MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v (π v)))
  have he (v : S) (z : Eₛ) (x : SAdeleRing F S) : A (.inl v) z (Multiplicative.ofAdd x) =
      z (Multiplicative.ofAdd x) - z (Multiplicative.ofAdd ((g v)⁻¹.val * x)) :=
    congrArg (fun y : Eₛ ↦ y (Multiplicative.ofAdd x)) (hπ v z)
  have hd (l : List S) (v : S) (hv : v ∈ l) (x : SAdeleRing F S) (hx : x.2 v = 0) :
      (l.map (fun j ↦ A (.inl j))).prod f (Multiplicative.ofAdd x) = 0 := by
    induction l generalizing x with
    | nil => simp at hv
    | cons j l ih =>
      change A (.inl j) _ (Multiplicative.ofAdd x) = 0
      rw [he]
      rcases List.mem_cons.mp hv with h | h
      · subst j
        have hh : (g v)⁻¹.val * x = x := by
          apply Prod.ext
          · exact one_mul _
          · funext i
            change ((Pi.mulSingle (M := fun j : S ↦ Lv(j.val)ˣ) v (π v)) i)⁻¹.val * x.2 i = x.2 i
            by_cases hi : i = v
            · rw [hi, hx, mul_zero]
            · rw [Pi.mulSingle_eq_of_ne hi]
              exact one_mul _
        rw [hh, sub_self]
      · have h' : ((g j)⁻¹.val * x).2 v = 0 := by change _ * x.2 v = 0; rw [hx, mul_zero]
        exact ((congrArg₂ (·-·) (ih h x hx) (ih h _ h')).trans (sub_zero 0))
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨x, v, _, hx⟩
  exact hd _ v (Finset.mem_toList.mpr (Finset.mem_univ _)) x hx

/-- A shell translate can contribute only at its own tuple of local classes. -/
private theorem cutoff_shell_only (w : Finites → ℂ)
    (hs : ∀ y, w y ≠ 0 → ∃ u : FiniteUnitsₛ, finVal(uVal(u)) = y)
    (z : FinIdeles) (y : Finites) (hy : w (finVal(z⁻¹) * y) ≠ 0) :
    ∃ t : FinIdeles, finVal(t) = y ∧ shell(t) = shell(z) := by
  obtain ⟨u, hu⟩ := hs _ hy
  refine ⟨z * uVal(u), ?_, funext fun v ↦ ?_⟩
  · funext v
    change (z v).val * (u v).val.val = y v
    rw [congrFun hu v]
    change (z v).val * ((z v)⁻¹.val * y v) = _
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · change QuotientGroup.mk (z v * (u v).val) = QuotientGroup.mk (z v)
    have h : (QuotientGroup.mk (u v).val : Lv(v.val)ˣ ⧸ Uv(v.val)) = 1 := (QuotientGroup.eq_one_iff _).mpr (u v).property
    rw [QuotientGroup.mk_mul, h, mul_one]

/-- A finite-unit eigentest vanishing on the finite hyperplanes is the finite
sum of its slices at shell representatives times the translated unit weights. -/
private theorem cutoff_shell_expansion (η : PontryaginDual (FiniteUnitsₛ))
    (w : Finites → ℂ) (M : FinIdeles → ArchTest →L[ℂ] Eₛ)
    (hU : ∀ u : FiniteUnitsₛ, w (finVal(uVal(u))) = (η u : ℂ)⁻¹)
    (hs : ∀ y, w y ≠ 0 → ∃ u : FiniteUnitsₛ, finVal(uVal(u)) = y)
    (hM : ∀ z (a : ArchTest) (x : SAdeleRing F S), M z a (Multiplicative.ofAdd x) =
      a (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * w (finVal(z⁻¹) * x.2))
    (f : Eₛ) (hη : f ∈ sAdeleSchwartzFiniteUnitIsotype F S η)
    (hf : f ∈ sAdeleFiniteZeroSchwartz S S) :
    ∃ (t : Finset Shells) (z : Shells → FinIdeles) (a : Shells → ArchTest), f = ∑ j ∈ t, M (z j) (a j) := by
  classical
  obtain ⟨hsl, t, ht⟩ := cutoff_slices f hf
  let z (j : Shells) (v : S) : Lv(v.val)ˣ := (j v).out
  choose a ha using fun j : Shells ↦ hsl (z j)
  refine ⟨t, z, a, SchwartzBruhat.ext fun x ↦ ?_⟩
  let X := x.toAdd
  let ev : Eₛ →ₗ[ℂ] ℂ := (LinearMap.proj (Multiplicative.ofAdd X)).comp (schwartzBruhatSubmodule _).subtype
  change f (Multiplicative.ofAdd X) = ev (∑ j ∈ t, M (z j) (a j))
  refine Eq.trans ?_ (map_sum ev _ t).symm
  have hterm (j : Shells) (hn : ev (M (z j) (a j)) ≠ 0) :
      ∃ y : FinIdeles, finVal(y) = X.2 ∧ shell(y) = j := by
    have h := (hM (z j) (a j) X).symm.trans_ne hn
    obtain ⟨y, hy, hc⟩ := cutoff_shell_only w hs _ _ (mul_ne_zero_iff.mp h).2
    exact ⟨y, hy, hc.trans (funext fun v ↦ (j v).out_eq)⟩
  by_cases h : ∀ v : S, X.2 v ≠ 0
  · let y (v : S) := Units.mk0 (X.2 v) (h v)
    let j := shell(y)
    have hclass (i : Shells) (hne : ev (M (z i) (a i)) ≠ 0) : i = j := by
      obtain ⟨b, hb, hi⟩ := hterm i hne
      have hby : b = y := funext fun v ↦ Units.ext (congrFun hb v)
      exact hi.symm.trans (congrArg (fun p : FinIdeles ↦ shell(p)) hby)
    have hv (v : S) : y v / z j v ∈ Uv(v.val) :=
      QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq (j v)).symm
    let u (v : S) : Uv(v.val) := ⟨y v / z j v, hv v⟩
    have hu : finVal((z j)⁻¹) * X.2 = finVal(uVal(u)) := by
      funext v
      change (z j v)⁻¹.val * (y v).val = (y v / z j v).val
      rw [Units.val_div_eq_div_val, Units.val_inv_eq_inv_val, div_eq_inv_mul]
    have he : f (Multiplicative.ofAdd X) = ev (M (z j) (a j)) := by
      have hR := congrArg (fun p : Eₛ ↦ p (Multiplicative.ofAdd (X.1, finVal(z j))))
        ((mem_sAdeleSchwartzFiniteUnitIsotype η f).mp hη u⁻¹)
      have eX : (sFiniteUnitIdele u⁻¹)⁻¹.val * (X.1, finVal(z j)) = X := by
        apply Prod.ext
        · exact one_mul _
        · funext v
          change (u v).val.val * (z j v).val = (y v).val
          exact congrArg Units.val (div_mul_cancel (y v) (z j v))
      change f (Multiplicative.ofAdd ((sFiniteUnitIdele u⁻¹)⁻¹.val * (X.1, finVal(z j)))) =
        (η u⁻¹ : ℂ) * f (Multiplicative.ofAdd (X.1, finVal(z j))) at hR
      have hiη : (η u⁻¹ : ℂ) = (η u : ℂ)⁻¹ :=
        (congrArg (fun c : Circle ↦ (c : ℂ)) (map_inv η u)).trans (Circle.coe_inv _)
      rw [eX, hiη] at hR
      change _ = M (z j) (a j) (Multiplicative.ofAdd X)
      refine hR.trans ?_
      exact (mul_comm _ _).trans ((congrArg₂ (· * ·) (ha j X.1).symm
        ((hU u).symm.trans (congrArg w hu.symm))).trans (hM (z j) (a j) X).symm)
    by_cases hj : j ∈ t
    · exact he.trans (Finset.sum_eq_single_of_mem j hj (fun i _ hi ↦ not_ne_iff.mp (mt (hclass i) hi))).symm
    · have hz : f (Multiplicative.ofAdd X) = 0 := not_ne_iff.mp (mt (ht X.1 y) hj)
      rw [hz]
      exact (Finset.sum_eq_zero fun i hi ↦ not_ne_iff.mp (fun hn ↦ hj ((hclass i hn) ▸ hi))).symm
  · push Not at h
    obtain ⟨v, hv⟩ := h
    have hz : f (Multiplicative.ofAdd X) = 0 :=
      (Submodule.mem_iInf _).mp hf ⟨X, v, v.property, hv⟩
    rw [hz]
    apply (Finset.sum_eq_zero _).symm
    intro j _
    by_contra hn
    obtain ⟨y, hy, -⟩ := hterm j hn
    exact (y v).ne_zero ((congrFun hy v).trans hv)

/-- Move a shell to its valuation-class representative by subtracting one
arithmetic translation difference. The Archimedean dilation and the finite
unit scalar are absorbed into the coefficient. -/
private theorem cutoff_move_shell (η : PontryaginDual (FiniteUnitsₛ)) (w : Finites → ℂ)
    (M : FinIdeles → ArchTest →L[ℂ] Eₛ)
    (hw : ∀ (u : FiniteUnitsₛ) y, w (finVal(uVal(u)⁻¹) * y) = (η u : ℂ) * w y)
    (hM : ∀ z (a : ArchTest) (x : SAdeleRing F S), M z a (Multiplicative.ofAdd x) =
      a (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * w (finVal(z⁻¹) * x.2))
    (r : FinIdeles) (γ : Γₛ) (u : FiniteUnitsₛ) (a : ArchTest) :
    ∃ b : ArchTest, M (finPart(diagₛ(S) γ) * r * uVal(u)) a - M r b ∈ Vₛ(S) := by
  let g := diagₛ(S) γ
  let v := archPart(g)
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let b := J.symm ((η u : ℂ) • schwartzBruhatUnitTranslate v⁻¹ (J a))
  have hb (x : InfiniteAdeleRing F) : b (InfiniteAdeleRing.ringEquiv_mixedSpace F ((g⁻¹).val.1 * x)) =
      (η u : ℂ) * a (InfiniteAdeleRing.ringEquiv_mixedSpace F x) := by
    rw [← hJ b, show J b = _ from J.apply_symm_apply _]
    change (η u : ℂ) * J a (Multiplicative.ofAdd (v⁻¹⁻¹.val * (v⁻¹.val * x))) = _
    rw [inv_inv, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, hJ]
  have he : M (finPart(g) * r * uVal(u)) a = Lₛ g (M r b) := by
    apply SchwartzBruhat.ext
    intro x
    let X := x.toAdd
    change M _ a (Multiplicative.ofAdd X) = M r b (Multiplicative.ofAdd (g⁻¹.val * X))
    rw [hM, hM]
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [hb X.1]
    have hfin : finVal((finPart(g) * r * uVal(u))⁻¹) * X.2 =
        finVal(uVal(u)⁻¹) * (finVal(r⁻¹) * (g⁻¹.val.2 * X.2)) := by
      funext j
      change ((finPart(g) j * r j * (u j).val)⁻¹).val * X.2 j =
        (u j).val⁻¹.val * ((r j)⁻¹.val * ((finPart(g) j)⁻¹.val * X.2 j))
      rw [mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]
    rw [hfin, hw]
    ring
  refine ⟨b, ?_⟩
  rw [he, ← neg_sub]
  exact (Vₛ(S)).neg_mem (Submodule.subset_span ⟨(γ, M r b), rfl⟩)

/-- A finite difference commutes with integral units, so their isotype is
preserved by the finite product. -/
private theorem cutoff_finite_isotype (η : PontryaginDual (FiniteUnitsₛ)) (A : AllPlaces → Endₛ)
    (hfin : ∀ v : S, sLocalThetaKernel_eq_closure_factorAt (.inl v) (A (.inl v)))
    (f : Eₛ) (hf : f ∈ sAdeleSchwartzFiniteUnitIsotype F S η) :
    finFactors(A) f ∈ sAdeleSchwartzFiniteUnitIsotype F S η := by
  apply (mem_sAdeleSchwartzFiniteUnitIsotype η _).mpr
  intro u
  have hc (v : S) (g : Gₛ) (x : Eₛ) : A (.inl v) (Lₛ g x) = Lₛ g (A (.inl v) x) := by
    obtain ⟨π, -, h⟩ := hfin v
    rw [h, h]
    change unitTranslateEnd g x - unitTranslateEnd _ (unitTranslateEnd g x) = unitTranslateEnd g (_ - _)
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_comm _ g, map_mul]
    rfl
  have he := cutoff_prod_translate (Finset.univ.toList.map fun v : S ↦ A (.inl v))
    (fun B hB ↦ by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hB; exact hc v) (sFiniteUnitIdele u) f
  rw [← he, (mem_sAdeleSchwartzFiniteUnitIsotype η f).mp hf, map_smul]

/-- Paper: Theorem 6.2.1.2, p. 288. On a finite-unit isotype, applying the
uniformizer differences removes the finite coordinate hyperplanes. Modulo
arithmetic differences the remaining shells have finitely many representatives. -/
private theorem cutoff_valuation_templates (η : PontryaginDual (FiniteUnitsₛ))
    (A : AllPlaces → Endₛ) (hfin : ∀ v : S, sLocalThetaKernel_eq_closure_factorAt (.inl v) (A (.inl v))) :
    ∃ (k : ℕ) (M : Fin k → ArchTest →L[ℂ] Eₛ), cutoff_shellTemplates M ∧
      ∀ f ∈ sAdeleSchwartzFiniteUnitIsotype F S η, ∃ a : Fin k → ArchTest,
        finFactors(A) f - ∑ j, M j (a j) ∈ Vₛ(S) := by
  classical
  obtain ⟨k, r, hr⟩ := cutoff_shell_representatives (F := F) (S := S)
  obtain ⟨w, M, hU, hs, hc, hM⟩ := cutoff_shell_weight η
  refine ⟨k, fun j ↦ M (r j), ?_, fun f hf ↦ ?_⟩
  · refine ⟨fun j y ↦ w (finVal((r j)⁻¹) * y), fun j v ↦ ‖(r j v).val‖₊,
      fun j v ↦ nnNorm_pos.mpr (r j v).ne_zero, fun j y hy v ↦ ?_, fun j ↦ hM _⟩
    obtain ⟨u, hu⟩ := hs _ hy
    have hval : (r j v).val * (u v).val.val = y v := by
      rw [congrFun hu v]
      change (r j v).val * ((r j v)⁻¹.val * y v) = _
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hn : ‖(u v).val.val‖₊ = 1 := NNReal.eq (Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (u v).property))
    rw [← hval, nnNorm_mul, hn, mul_one]
  · obtain ⟨t, z, a, he⟩ := cutoff_shell_expansion η w M hU hs hM _ (cutoff_finite_isotype η A hfin f hf)
      (cutoff_finite_zero A hfin f)
    let L : (Fin k → ArchTest) →ₗ[ℂ] Eₛ := ∑ j : Fin k, (M (r j)).toLinearMap.comp (LinearMap.proj j)
    have hL (b : Fin k → ArchTest) : L b = ∑ j, M (r j) (b j) := LinearMap.sum_apply _ _ _
    have hmem : finFactors(A) f ∈ Vₛ(S) ⊔ L.range := by
      rw [he]
      apply Submodule.sum_mem
      intro i _
      obtain ⟨j, γ, u, hu⟩ := hr (z i)
      obtain ⟨b, hb⟩ := cutoff_move_shell η w M hc hM (r j) γ u (a i)
      rw [← hu] at hb
      have hLb : L (Pi.single j b) = M (r j) b := by
        rw [hL, Finset.sum_eq_single_of_mem j (Finset.mem_univ j), Pi.single_eq_same]
        intro l _ hl
        rw [Pi.single_eq_of_ne hl, map_zero]
      exact Submodule.mem_sup.mpr ⟨_, hb, _, ⟨_, hLb⟩, sub_add_cancel _ _⟩
    obtain ⟨d, hd, _, ⟨b, rfl⟩, h⟩ := Submodule.mem_sup.mp hmem
    exact ⟨b, (hL b) ▸ ((eq_sub_of_add_eq h).symm ▸ hd)⟩

/-- On the support of the additive test, both the idelic norm and the finite
valuation coordinates lie in the specified sets. -/
private def cutoff_supported_in_band (b : Eₛ) (B : TopologicalSpace.Compacts ℝ≥0ˣ)
    (r : Finset (S → ℝ≥0)) : Prop :=
  ∀ x : SAdeleRing F S, b (Multiplicative.ofAdd x) ≠ 0 →
    ∃ g : Gₛ, g.val = x ∧ sIdeleNorm F S g ∈ B ∧ (fun v : S ↦ ‖x.2 v‖₊) ∈ r

/-- A shifted infinitesimal generator preserves the theta kernel. For each
theta evaluation the scalar orbit of a kernel test is identically zero. -/
private theorem cutoff_euler_kernel (w : InfinitePlace F) (j : ℕ) (A : Endₛ)
    (hA : sLocalThetaKernel_eq_closure_factorAt (.inr (w, j)) A) (f : Eₛ) (hf : f ∈ Kₛ(S)) :
    A f ∈ Kₛ(S) := by
  apply LinearMap.mem_ker.mpr
  apply ContinuousMap.ext
  intro x
  let U : StrongDual ℂ Eₛ :=
    ⟨(ContinuousMap.evalCLM ℂ x).toLinearMap.comp (sLocalAdelicTheta F S), sLocalAdelicTheta_continuous_eval x⟩
  have hz (g : Gₛ) : U (Lₛ g f) = 0 :=
    (sLocalAdelicTheta_unitTranslate g x f).trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) _)
  have hd := hA U f
  have h := hd.unique ((hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ))).congr_of_eventuallyEq
    (.of_forall fun _ ↦ hz _))
  have h0 : U f = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x
  rwa [h0, mul_zero, sub_zero] at h

/-- Multiplication by a function of the idelic norm preserves vanishing of
the S-unit sum. Only equality on ideles enters this argument. -/
private theorem cutoff_norm_kernel (u b : Eₛ) (hu : u ∈ Kₛ(S)) (κ : ℝ≥0ˣ → ℂ)
    (h : ∀ g : Gₛ, b (Multiplicative.ofAdd g.val) =
      κ (sIdeleNorm F S g) * u (Multiplicative.ofAdd g.val)) : b ∈ Kₛ(S) := by
  apply LinearMap.mem_ker.mpr
  apply ContinuousMap.ext
  intro x
  rw [sLocalAdelicTheta_apply]
  have he (γ : Γₛ) : b (Multiplicative.ofAdd (sUnitEmbedding F S γ * x).val) =
      κ (sIdeleNorm F S x) * u (Multiplicative.ofAdd (sUnitEmbedding F S γ * x).val) := by
    have hγ : classₛ (sUnitEmbedding F S γ) = 1 := (sIdeleQuotient_mk_eq_one F S _).mpr ⟨γ, rfl⟩
    have hnorm : sIdeleNorm F S (sUnitEmbedding F S γ * x) = sIdeleNorm F S x := by
      change mₛ(S) (classₛ (sUnitEmbedding F S γ * x)) = mₛ(S) (classₛ x)
      rw [map_mul, hγ, one_mul]
    exact (h _).trans (congrArg (· * _) (congrArg κ hnorm))
  exact (tsum_congr he).trans ((tsum_mul_left).trans ((congrArg (κ (sIdeleNorm F S x) * ·)
    (DFunLike.congr_fun (LinearMap.mem_ker.mp hu) x)).trans (mul_zero _)))

local notation "mixedR" => InfiniteAdeleRing.ringEquiv_mixedSpace F
local notation "Mixed" => mixedEmbedding.mixedSpace F
local notation "onePlace(" w ")" => (Units.map (adeleProjection F S).toMonoidHom).comp (singlePlaceIdeleNormSection F w)
local notation "normalBlock(" w ")" => mixedR (Pi.single (M := fun v : InfinitePlace F ↦ v.Completion) w 1)

/-- The inverse one-place section dilates the normal block and fixes its complement. -/
private theorem cutoff_one_place (w : InfinitePlace F) (t : ℝ) :
    let g := onePlace(w) (expParam t)
    mixedR (g⁻¹.val.1) = Real.exp (-t * (w.mult : ℝ)⁻¹) • normalBlock(w) + (1 - normalBlock(w)) ∧
      g⁻¹.val.2 = 1 := by
  intro g
  have hinv : g⁻¹ = onePlace(w) (expParam (-t)) := by
    exact ((onePlace(w)).map_inv (expParam t)).symm.trans
      (congrArg onePlace(w) (Units.ext (NNReal.coe_inj.mp (Real.exp_neg t).symm)))
  rw [hinv]
  refine ⟨?_, rfl⟩
  let s := Real.exp (-t * (w.mult : ℝ)⁻¹)
  change mixedR (Pi.mulSingle w (infinitePlaceRealPower F w (w.mult : ℝ)⁻¹ (expParam (-t))).val) =
    s • normalBlock(w) + (1 - normalBlock(w))
  apply (mixedR).symm.injective
  rw [Algebra.smul_def, map_add, map_sub, map_mul, map_one,
    RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  funext v
  let e : InfiniteAdeleRing F := Pi.single w 1
  change _ = (mixedR).symm (algebraMap ℝ Mixed s) v * e v + (1 - e v)
  dsimp only [e]
  by_cases hv : v = w
  · subst v
    simp only [Pi.mulSingle_eq_same, Pi.single_eq_same, mul_one, sub_self, add_zero]
    change (mixedR).symm (algebraMap ℝ Mixed ((Real.exp (-t)) ^ (w.mult : ℝ)⁻¹)) w = _
    rw [← Real.exp_mul]
  · rw [Pi.mulSingle_eq_of_ne hv, Pi.single_eq_of_ne hv, mul_zero, sub_zero, zero_add]

/-- Contraction on the finite tensor factor is separately continuous. -/
private theorem cutoff_contract_tensor {X V : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [PolynormableSpace ℂ X] [T2Space X] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [PolynormableSpace ℂ V] [T2Space V] (z : V →ₗ[ℂ] ℂ) (hz : Continuous z) :
    ∃ P : InductiveTensor X V →L[ℂ] X, ∀ a t, P (a ⊗ₜ[ℂ] t) = z t • a := by
  let : ContinuousSMul ℂ X := PolynormableSpace.continuousSMul ℂ X
  let P : InductiveTensor X V →ₗ[ℂ] X := (TensorProduct.rid ℂ X).toLinearMap.comp (TensorProduct.map LinearMap.id z)
  have hP (a : X) (t : V) : P (a ⊗ₜ[ℂ] t) = z t • a := by
    change TensorProduct.rid ℂ X (TensorProduct.map LinearMap.id z (a ⊗ₜ[ℂ] t)) = _
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
    rfl
  have hc : Continuous P := (continuous_inductiveTensor_iff P).mpr
    ⟨fun a ↦ (show Continuous fun t : V ↦ z t • a from (hz).smul continuous_const).congr
        (fun t ↦ (hP a t).symm),
      fun t ↦ (show Continuous fun a : X ↦ z t • a from continuous_id.const_smul (z t)).congr
        (fun a ↦ (hP a t).symm)⟩
  exact ⟨⟨P,hc⟩, hP⟩

/-- Pure tensors in both factors determine a functional on the algebraic tensor product. -/
private theorem cutoff_tensor_ext {ι X : Type*} {Y : ι → Type*} [AddCommGroup X] [Module ℂ X]
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)]
    (L R : (X ⊗[ℂ] (⨂[ℂ] j, Y j)) →ₗ[ℂ] ℂ)
    (h : ∀ (a : X) (g : ∀ j, Y j), L (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] j, g j)) = R (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] j, g j))) : L = R := by
  apply TensorProduct.ext'
  intro a b
  let inc := TensorProduct.mk ℂ X (⨂[ℂ] j, Y j) a
  suffices L.comp inc = R.comp inc from LinearMap.congr_fun this b
  exact PiTensorProduct.ext (MultilinearMap.ext (h a))

/-- Contract all finite tensor factors against linear functionals. Their tensor
has the finest locally convex topology. -/
private theorem cutoff_contract_finite {ι X : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)] [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X] (e : ∀ j, Y j →ₗ[ℂ] ℂ) :
    let V := FinestLocallyConvex (⨂[ℂ] j, Y j)
    ∃ P : InductiveTensor X V →L[ℂ] X, ∀ (a : X) (g : ∀ v, Y v),
      P (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, g v)) = (∏ j, e j (g j)) • a := by
  intro V
  let z : V →ₗ[ℂ] ℂ := PiTensorProduct.lift ((MultilinearMap.mkPiRing ℂ ι (1 : ℂ)).compLinearMap e)
  have hz (g : ∀ v, Y v) : z (⨂ₜ[ℂ] v, g v) = ∏ v, e v (g v) := by
    exact (PiTensorProduct.lift.tprod (φ := (MultilinearMap.mkPiRing ℂ ι (1 : ℂ)).compLinearMap e) g).trans (by
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one])
  let : T2Space V := finestLocallyConvex_t2 (⨂[ℂ] v, Y v)
  let : PolynormableSpace ℂ V := (finestLocallyConvex_withSeminorms (⨂[ℂ] v, Y v)).toPolynormableSpace
  obtain ⟨P, hP⟩ := cutoff_contract_tensor (X := X) (V := V) z (continuous_of_finestLocallyConvex (⨂[ℂ] v, Y v) z)
  exact ⟨P, fun a g ↦ (hP a (⨂ₜ[ℂ] v, g v)).trans (congrArg (fun c : ℂ ↦ c • a) (hz g))⟩

/-- Evaluation at a fixed finite adele is a continuous Archimedean Schwartz
slice. In tensor coordinates this contracts the finite factors against their
evaluation functionals. -/
private theorem cutoff_arch_slice (y : Finites) :
    ∃ Z : Eₛ →L[ℂ] ArchTest, ∀ (f : Eₛ) (x : InfiniteAdeleRing F),
      Z f (InfiniteAdeleRing.ringEquiv_mixedSpace F x) = f (Multiplicative.ofAdd (x,y)) := by
  classical
  let X := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let Y (v : S) := SchwartzBruhat (Multiplicative (Lv(v.val)))
  let V := FinestLocallyConvex (⨂[ℂ] v : S, Y v)
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let : T2Space X := J.symm.toHomeomorph.isEmbedding.t2Space
  let e (v : S) : Y v →ₗ[ℂ] ℂ := (LinearMap.proj (Multiplicative.ofAdd (y v))).comp (schwartzBruhatSubmodule _).subtype
  obtain ⟨P, hP⟩ := cutoff_contract_finite (X := X) e
  obtain ⟨E, hE⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  let Z := J.symm.toContinuousLinearMap.comp (P.comp E.symm.toContinuousLinearMap)
  refine ⟨Z, fun f x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := E.surjective f
  let ev (x : InfiniteAdeleRing F) : ArchTest →ₗ[ℂ] ℂ := (TemperedDistribution.delta (InfiniteAdeleRing.ringEquiv_mixedSpace F x)).toLinearMap
  let v : Eₛ →ₗ[ℂ] ℂ := (LinearMap.proj (Multiplicative.ofAdd (x,y))).comp (schwartzBruhatSubmodule _).subtype
  let L := (ev x).comp (Z.toLinearMap.comp E.toLinearEquiv.toLinearMap)
  let R := v.comp E.toLinearEquiv.toLinearMap
  have hh (a : X) (g : ∀ v, Y v) :
      L (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, g v)) = R (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, g v)) := by
    let q : V := ⨂ₜ[ℂ] v, g v
    change J.symm (P (E.symm (E (a ⊗ₜ[ℂ] q)))) (InfiniteAdeleRing.ringEquiv_mixedSpace F x) =
      E (a ⊗ₜ[ℂ] q) (Multiplicative.ofAdd (x,y))
    have hja (c : X) := (hJ (J.symm c) x).symm.trans (congrArg
      (fun h : SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)) ↦ h (Multiplicative.ofAdd x))
      (J.apply_symm_apply c))
    refine (congrArg (fun u : InductiveTensor X V ↦ J.symm (P u) (InfiniteAdeleRing.ringEquiv_mixedSpace F x))
      (E.symm_apply_apply (a ⊗ₜ[ℂ] q))).trans ?_
    exact (hja (P (a ⊗ₜ[ℂ] q))).trans ((congrArg
      (fun c : X ↦ c (Multiplicative.ofAdd x)) (hP a g)).trans
      ((mul_comm _ _).trans (hE a g (x,y)).symm))
  exact LinearMap.congr_fun (cutoff_tensor_ext (Y := Y) L R hh) t

/-- A distribution of normal degree j is annihilated by the corresponding shifted factor,
which can be placed outermost in the commuting product. -/
private theorem cutoff_annihilate_degree (A : AllPlaces → Endₛ) (m : ℕ)
    (hA : ∀ w j, sLocalThetaKernel_eq_closure_factorAt (.inr (w,j)) (A (.inr (w,j))) ∧
      ∀ g f, A (.inr (w,j)) (Lₛ g f) = Lₛ g (A (.inr (w,j)) f))
    (w : InfinitePlace F) (j : ℕ) (hj : j ≤ m) (U : StrongDual ℂ Eₛ)
    (hu : ∀ t : ℝ, ∀ f, U (Lₛ (onePlace(w) (expParam t)) f) =
      Real.exp (-t * (w.mult : ℝ)⁻¹) ^ j • U f) (f : Eₛ) :
    U (archFactors(A, m) f) = 0 := by
  classical
  let a : archIndex(m) → Endₛ := fun i ↦ A (.inr (i.1,i.2.val))
  let l := (Finset.univ : Finset (archIndex(m))).toList.map a
  let B := A (.inr (w,j))
  have hB : B ∈ l := List.mem_map.mpr ⟨(w, ⟨j, Nat.lt_succ_of_le hj⟩), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have he := List.prod_erase_of_comm hB (fun b hb c hc ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
    exact cutoff_factor_commutes _ _ _ (hA i.1 i.2).1 (hA k.1 k.2).2)
  let v := (l.erase B).prod f
  change U (l.prod f) = 0
  rw [← he]
  change U (B v) = 0
  let c := -(j : ℝ) * (w.mult : ℝ)⁻¹
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (U v)
  have hfun (t : ℝ) : U (Lₛ (onePlace(w) (expParam t)) v) = (Real.exp (c * t) : ℂ) * U v := by
    rw [hu, ← Real.exp_nat_mul, show c * t = (j:ℝ) * (-t * (w.mult:ℝ)⁻¹) by dsimp [c]; ring]
    rfl
  have hh := ((hA w j).1 U v).unique (hc.congr_of_eventuallyEq (.of_forall hfun))
  change U (B v) - ((j:ℂ) / w.mult) * U v = (c:ℂ) * U v at hh
  have hec : (c:ℂ) = -((j:ℂ) / w.mult) := by
    simp only [c, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv, neg_mul]
  rw [hec, neg_mul] at hh
  linear_combination hh

/-- The mixed-space block representing one place is an idempotent. -/
private theorem cutoff_block_idem (w : InfinitePlace F) :
    normalBlock(w) * normalBlock(w) = normalBlock(w) := by
  rw [← map_mul]
  apply congrArg mixedR
  funext v
  let e : InfiniteAdeleRing F := Pi.single w 1
  change e v * e v = e v
  dsimp only [e]
  by_cases h : v = w
  · subst v
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Under one-place translation each finite slice is pulled back by the linear
dilation on the corresponding mixed-space coordinate. -/
private theorem cutoff_slice_orbit (y : Finites) (Z : Eₛ →L[ℂ] ArchTest)
    (hZ : ∀ f x, Z f (mixedR x) = f (Multiplicative.ofAdd (x,y)))
    (w : InfinitePlace F) (t : ℝ) (f : Eₛ) :
    let g := onePlace(w) (expParam t)
    let D := ContinuousLinearMap.mul ℝ Mixed (mixedR g⁻¹.val.1)
    (Z (Lₛ g f) : Mixed → ℂ) = (Z f) ∘ D := by
  intro g D
  funext x
  obtain ⟨u, rfl⟩ := (mixedR).surjective x
  rw [hZ]
  change f (Multiplicative.ofAdd (g⁻¹.val.1 * u, g⁻¹.val.2 * y)) =
    Z f (mixedR g⁻¹.val.1 * mixedR u)
  rw [← map_mul, hZ, (cutoff_one_place (S := S) w t).2, one_mul]

/-- At a coordinate hyperplane expand the directions of a Cartesian jet into
normal and tangent parts. Each summand has a definite normal degree, so an Euler
factor of the product annihilates it. -/
private theorem cutoff_arch_jet (A : AllPlaces → Endₛ) (m : ℕ)
    (hA : ∀ w j, sLocalThetaKernel_eq_closure_factorAt (.inr (w,j)) (A (.inr (w,j))) ∧
      ∀ g f, A (.inr (w,j)) (Lₛ g f) = Lₛ g (A (.inr (w,j)) f))
    (y : Finites) (Z : Eₛ →L[ℂ] ArchTest)
    (hZ : ∀ f x, Z f (mixedR x) = f (Multiplicative.ofAdd (x,y)))
    (f : Eₛ) (w : InfinitePlace F) (x : Mixed) (hx : normalBlock(w) * x = 0) (k : ℕ) (hk : k ≤ m) :
    iteratedFDeriv ℝ k (Z (archFactors(A, m) f) : Mixed → ℂ) x = 0 := by
  classical
  ext v
  let e := normalBlock(w)
  have he : e * e = e := cutoff_block_idem w
  let N (i : Fin k) := e * v i
  let P (i : Fin k) := (1 - e) * v i
  have hv : v = N + P := funext fun i ↦ by change _ = e * v i + (1-e)*v i; ring
  let J := iteratedFDeriv ℝ k (Z (archFactors(A, m) f) : Mixed → ℂ) x
  change J v = 0
  change J.toMultilinearMap v = 0
  rw [hv, J.toMultilinearMap.map_add_univ]
  apply Finset.sum_eq_zero
  intro s _
  let d := s.piecewise N P
  let U := ((TemperedDistribution.delta x).comp (LineDeriv.iteratedLineDerivOpCLM ℂ ArchTest d)).comp Z
  have hU (u : Eₛ) : U u = iteratedFDeriv ℝ k (Z u : Mixed → ℂ) x d :=
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  change J d = 0
  rw [← hU]
  apply cutoff_annihilate_degree A m hA w s.card ((s.card_le_univ.trans_eq (Fintype.card_fin k)).trans hk) U _ f
  intro t u
  let g := onePlace(w) (expParam t)
  let D := ContinuousLinearMap.mul ℝ Mixed (mixedR g⁻¹.val.1)
  let a := Real.exp (-t * (w.mult : ℝ)⁻¹)
  have hD (z : Mixed) : D z = (a • e + (1-e)) * z :=
    congrArg (· * z) (cutoff_one_place (S := S) w t).1
  have hDx : D x = x := by rw [hD, add_mul, sub_mul, one_mul, smul_mul_assoc, hx, smul_zero, sub_zero, zero_add]
  have hDN (i) : D (N i) = a • N i := by
    rw [hD, add_mul, sub_mul, one_mul, smul_mul_assoc, show e * N i = N i from (mul_assoc e e _).symm.trans (congrArg (· * v i) he),
      sub_self, add_zero]
  have hDP (i) : D (P i) = P i := by
    have h0 : e * P i = 0 := by dsimp [P]; rw [← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
    rw [hD, add_mul, sub_mul, one_mul, smul_mul_assoc, h0, smul_zero, sub_zero, zero_add]
  have hd : (fun i ↦ D (d i)) = s.piecewise (fun i ↦ a • d i) d := by
    funext i
    by_cases hi : i ∈ s
    · simpa [d, Finset.piecewise, hi] using hDN i
    · simpa [d, Finset.piecewise, hi] using hDP i
  rw [hU, cutoff_slice_orbit y Z hZ w t u, D.iteratedFDeriv_comp_right ((Z u).smooth k) x le_rfl]
  change iteratedFDeriv ℝ k (Z u : Mixed → ℂ) (D x) (fun i ↦ D (d i)) = _
  rw [hDx, hd, hU]
  exact ((iteratedFDeriv ℝ k (Z u : Mixed → ℂ) x).toMultilinearMap.map_piecewise_smul (fun _ ↦ a) d s).trans (by rw [Finset.prod_const]; rfl)

/-- The finite profile of a pure template remains fixed under each shifted
infinite-place generator. Differentiation only acts on the Archimedean coordinate. -/
private theorem cutoff_euler_profile (w : InfinitePlace F) (j : ℕ) (A : Endₛ)
    (hA : sLocalThetaKernel_eq_closure_factorAt (.inr (w,j)) A)
    (t : Finites → ℂ) (y₀ : Finites) (f : Eₛ)
    (hf : ∀ (x : InfiniteAdeleRing F) y, t y₀ * f (Multiplicative.ofAdd (x,y)) =
      t y * f (Multiplicative.ofAdd (x,y₀))) (x : InfiniteAdeleRing F) (y : Finites) :
    t y₀ * A f (Multiplicative.ofAdd (x,y)) = t y * A f (Multiplicative.ofAdd (x,y₀)) := by
  let ev (z : Finites) : StrongDual ℂ Eₛ :=
    ⟨(LinearMap.proj (Multiplicative.ofAdd (x,z))).comp (schwartzBruhatSubmodule _).subtype,
      continuous_schwartzBruhat_eval _⟩
  let U := t y₀ • ev y - t y • ev y₀
  have h0 : U f = 0 := sub_eq_zero.mpr (hf x y)
  have hfun (s : ℝ) : U (Lₛ (onePlace(w) (expParam s)) f) = 0 := by
    let g := onePlace(w) (expParam s)
    change t y₀ * f (Multiplicative.ofAdd (g⁻¹.val.1 * x, g⁻¹.val.2 * y)) -
      t y * f (Multiplicative.ofAdd (g⁻¹.val.1 * x, g⁻¹.val.2 * y₀)) = 0
    rw [(cutoff_one_place (S := S) w s).2, one_mul, one_mul]
    exact sub_eq_zero.mpr (hf _ y)
  have hh := (hA U f).unique ((hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq (.of_forall hfun))
  rw [h0, mul_zero, sub_zero] at hh
  exact sub_eq_zero.mp hh

/-- On each finite shell the product has an Archimedean coefficient whose
Cartesian derivatives through order m vanish on every coordinate hyperplane. -/
private theorem cutoff_template_jets (M : ArchTest →L[ℂ] Eₛ) (t : Finites → ℂ)
    (hM : ∀ a (z : SAdeleRing F S), M a (Multiplicative.ofAdd z) = a (mixedR z.1) * t z.2)
    (A : AllPlaces → Endₛ) (m : ℕ)
    (hA : ∀ w j, sLocalThetaKernel_eq_closure_factorAt (.inr (w,j)) (A (.inr (w,j))) ∧
      ∀ g f, A (.inr (w,j)) (Lₛ g f) = Lₛ g (A (.inr (w,j)) f))
    (a : ArchTest) :
    ∃ b : ArchTest, M b = archFactors(A, m) (M a) ∧ ∀ (w : InfinitePlace F) x,
      normalBlock(w) * x = 0 → ∀ k ≤ m, iteratedFDeriv ℝ k (b : Mixed → ℂ) x = 0 := by
  by_cases ht : ∃ y, t y ≠ 0
  · obtain ⟨y₀, hy₀⟩ := ht
    obtain ⟨Z, hZ⟩ := cutoff_arch_slice y₀
    let v := archFactors(A, m) (M a)
    have hprof : ∀ (x : InfiniteAdeleRing F) y, t y₀ * v (Multiplicative.ofAdd (x,y)) =
        t y * v (Multiplicative.ofAdd (x,y₀)) := by
      dsimp only [v]
      generalize (Finset.univ : Finset (archIndex(m))).toList = l
      induction l with
      | nil =>
        intro x y
        change t y₀ * M a (Multiplicative.ofAdd (x,y)) = t y * M a (Multiplicative.ofAdd (x,y₀))
        rw [hM, hM]
        ring
      | cons i l ih => exact cutoff_euler_profile _ _ _ (hA i.1 i.2).1 t y₀ _ ih
    refine ⟨(t y₀)⁻¹ • Z v, ?_, fun w x hx k hk ↦ ?_⟩
    · apply SchwartzBruhat.ext
      intro z
      let x := z.toAdd.1
      let y := z.toAdd.2
      refine (hM _ z.toAdd).trans ?_
      change ((t y₀)⁻¹ * Z v (mixedR x)) * t y = v (Multiplicative.ofAdd (x,y))
      rw [hZ, mul_assoc, mul_comm _ (t y), ← hprof, inv_mul_cancel_left₀ hy₀]
    · change iteratedFDeriv ℝ k (fun x ↦ (t y₀)⁻¹ • Z v x) x = _
      rw [iteratedFDeriv_const_smul_apply' ((Z v).smooth k).contDiffAt, cutoff_arch_jet A m hA y₀ Z hZ (M a) w x hx k hk, smul_zero]
  · have hzero : M a = 0 := by
      apply SchwartzBruhat.ext
      intro z
      exact (hM a z.toAdd).trans ((congrArg (_ * ·) (not_ne_iff.mp (not_exists.mp ht z.toAdd.2))).trans (mul_zero _))
    refine ⟨0, by rw [hzero, map_zero, map_zero], fun w x _ k _ ↦ ?_⟩
    change iteratedFDeriv ℝ k (0 : Mixed → ℂ) x = 0
    rw [iteratedFDeriv_zero]
    rfl

/-- In mixed coordinates the Euclidean modulus at a place agrees with
the norm in that completion. -/
private theorem cutoff_place_norm (x : InfiniteAdeleRing F) (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w (mixedR x) = ‖x w‖ := by
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _) (x w)
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp hw)]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) (x w)

/-- The mixed-space block norms give the local absolute values of the infinite adele. -/
private theorem cutoff_mixed_norm (x : InfiniteAdeleRing F) :
    mixedEmbedding.norm (mixedR x) = ∏ w, ‖x w‖ ^ w.mult := by
  rw [mixedEmbedding.norm_apply]
  apply Finset.prod_congr rfl
  intro w _
  apply congrArg (· ^ w.mult)
  exact cutoff_place_norm x w

/-- On a unit the product of the additive local moduli is the idelic norm. -/
private theorem cutoff_modulus_unit (g : Gₛ) :
    (∏ v : S, ‖g.val.2 v‖) * mixedEmbedding.norm (mixedR g.val.1) = ((sIdeleNorm F S g).val : ℝ) := by
  rw [mul_comm, cutoff_mixed_norm]
  simp only [sIdeleNorm, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
    Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_pow]
  rfl

/-- The product of the local additive moduli vanishes off the S-ideles. -/
private theorem cutoff_modulus_nonunit (x : SAdeleRing F S) (hx : ¬ IsUnit x) :
    (∏ v : S, ‖x.2 v‖) * mixedEmbedding.norm (mixedR x.1) = 0 := by
  rw [cutoff_mixed_norm]
  by_contra hn
  obtain ⟨hf,ha⟩ := mul_ne_zero_iff.mp hn
  apply hx
  apply Prod.isUnit_iff.mpr
  constructor
  · apply Pi.isUnit_iff.mpr
    intro w
    apply isUnit_iff_ne_zero.mpr
    intro hw
    apply ha
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hw, norm_zero, zero_pow w.mult_ne_zero])
  · apply Pi.isUnit_iff.mpr
    intro v
    apply isUnit_iff_ne_zero.mpr
    intro hv
    exact hf (Finset.prod_eq_zero (Finset.mem_univ v) (norm_eq_zero.mpr hv))

/-- Iterating the mean-value bound gives one power of the distance per vanishing derivative. -/
private theorem cutoff_flat_jet_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : SchwartzMap X ℂ) (p : X) (ε : ℝ) (hε : 0 ≤ ε)
    (j d : ℕ) (hjet : ∀ i < d, iteratedFDeriv ℝ (j + i) (f : X → ℂ) p = 0)
    (x : X) (hx : ‖x - p‖ ≤ ε) :
    ‖iteratedFDeriv ℝ j (f : X → ℂ) x‖ ≤ ε ^ d * SchwartzMap.seminorm ℂ 0 (j + d) f := by
  induction d generalizing j x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x
  | succ d ih =>
    let K := Metric.closedBall p ε
    have hz : iteratedFDeriv ℝ j (f : X → ℂ) p = 0 := by simpa using hjet 0 d.succ_pos
    have hstep (y : X) (hy : y ∈ K) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j (f : X → ℂ)) y‖ ≤
          ε ^ d * SchwartzMap.seminorm ℂ 0 (j + (d + 1)) f := by
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [Nat.succ_add, Nat.add_succ] using ih (j + 1)
        (fun i hi ↦ by rw [show j + 1 + i = j + (i + 1) by omega]; exact hjet _ (Nat.succ_lt_succ hi))
        y (by simpa only [K, Metric.mem_closedBall, dist_eq_norm] using hy)
    have hd := (convex_closedBall p ε).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ ((f.smooth (j + 1 : ℕ)).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j)).differentiableAt)
      hstep (Metric.mem_closedBall_self hε) (show x ∈ K by simpa [K, dist_eq_norm] using hx)
    rw [hz, sub_zero] at hd
    calc _ ≤ _ := hd
         _ ≤ (ε ^ d * SchwartzMap.seminorm ℂ 0 (j + (d + 1)) f) * ε :=
           mul_le_mul_of_nonneg_left hx (mul_nonneg (pow_nonneg hε _) (apply_nonneg _ _))
         _ = _ := by rw [pow_succ]; ring

/-- Distance to a nearest coordinate hyperplane is the reciprocal norm of the
inverse, for the product supremum norm on the mixed space. -/
private theorem cutoff_nearest_wall (u : Mixedˣ) :
    ∃ (w : InfinitePlace F) (p : Mixed), normalBlock(w) * p = 0 ∧
      ‖u.val - p‖ * ‖u⁻¹.val‖ = 1 := by
  classical
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun v : InfinitePlace F ↦ mixedEmbedding.normAtPlace v u⁻¹.val)
  have hwi : ‖u⁻¹.val‖ = mixedEmbedding.normAtPlace w u⁻¹.val :=
    (mixedEmbedding.norm_eq_sup'_normAtPlace _).trans hw
  let e := normalBlock(w)
  have he (v : InfinitePlace F) : mixedEmbedding.normAtPlace v e = if v = w then 1 else 0 := by
    rw [cutoff_place_norm]
    by_cases hv : v = w
    · subst v; rw [Pi.single_eq_same, norm_one, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hv, norm_zero, ite_eq_right hv]
  have hdist : ‖e * u.val‖ = mixedEmbedding.normAtPlace w u.val := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    apply le_antisymm
    · apply Finset.sup'_le
      intro v _
      rw [map_mul, he]
      split_ifs with hv
      · rw [hv, one_mul]
      · rw [zero_mul]
        exact mixedEmbedding.normAtPlace_nonneg _ _
    · have h := Finset.le_sup' (s := Finset.univ) (fun v : InfinitePlace F ↦ mixedEmbedding.normAtPlace v (e * u.val)) (Finset.mem_univ w)
      apply le_trans _ h
      rw [map_mul, he, ite_eq_left rfl, one_mul]
  refine ⟨w, u.val - e * u.val, ?_, ?_⟩
  · rw [mul_sub, ← mul_assoc, cutoff_block_idem, sub_self]
  · rw [sub_sub_cancel, hdist, hwi, ← map_mul, Units.mul_inv, map_one]

/-- Through the prescribed order, the vanishing jets supply powers of the inverse
coordinate norm while the ordinary Schwartz bounds supply powers of the radius. -/
private theorem cutoff_weighted_flat (b : ArchTest) (p i j : ℕ) (m : ℕ) (hm : j + 2 * (i+1) ≤ m + 1)
    (hjet : ∀ (w : InfinitePlace F) x, normalBlock(w) * x = 0 → ∀ k ≤ m,
      iteratedFDeriv ℝ k (b : Mixed → ℂ) x = 0) :
    ∃ C ≥ 0, ∀ u : Mixedˣ, (1 + ‖u.val‖) ^ (p+1) * (max 1 ‖u⁻¹.val‖) ^ (i+1) *
      ‖iteratedFDeriv ℝ j (b : Mixed → ℂ) u.val‖ ≤ C := by
  let d := 2 * (i+1)
  let e := 2 * (p+1)
  let A := SchwartzMap.seminorm ℂ 0 (j+d) b
  let B := 2 ^ e * (Finset.Iic (e,j)).sup (fun n ↦ SchwartzMap.seminorm ℂ n.1 n.2) b
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨max A B, hA.trans (le_max_left _ _), fun u ↦ ?_⟩
  let a := (1 + ‖u.val‖) ^ (p+1)
  let c := (max 1 ‖u⁻¹.val‖) ^ (i+1)
  let D := ‖iteratedFDeriv ℝ j (b : Mixed → ℂ) u.val‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 ≤ D := norm_nonneg _
  have hs : a * a * D ≤ B := by
    simpa only [a, D, ← pow_add, e, two_mul, B] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (e,j)) le_rfl le_rfl b u.val)
  by_cases h : c ≤ a
  · exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) hD).trans hs).trans (le_max_right _ _)
  have hr : 1 < ‖u⁻¹.val‖ := by
    by_contra! hn
    have h1 : c = 1 := by dsimp only [c]; rw [max_eq_left hn, one_pow]
    exact h (h1 ▸ one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  obtain ⟨w,x,hx,hd⟩ := cutoff_nearest_wall u
  have ht := cutoff_flat_jet_bound b x ‖u.val - x‖ (norm_nonneg _) j d
    (fun k hk ↦ hjet w x hx _ (by dsimp [d] at hk; omega)) u.val le_rfl
  have hcc : c * c * D ≤ A := by
    change (max 1 ‖u⁻¹.val‖) ^ (i+1) * _ * D ≤ _
    rw [max_eq_right hr.le, show c = ‖u⁻¹.val‖ ^ (i+1) by dsimp only [c]; rw [max_eq_right hr.le], ← pow_add]
    have hdd : i+1 + (i+1) = d := (two_mul _).symm
    rw [hdd]
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg _) d)).trans_eq (by
      rw [← mul_assoc, ← mul_pow, mul_comm ‖u⁻¹.val‖, hd, one_pow, one_mul])
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_not_ge h) hc) hD).trans hcc).trans (le_max_left _ _)

local notation "modSq" => (fun x : Mixed ↦ mixedEmbedding.norm x ^ 2)

/-- The squared Archimedean radius at one place is a smooth real polynomial. -/
private theorem cutoff_local_modSq_temperate (w : InfinitePlace F) :
    Function.HasTemperateGrowth (fun x : Mixed ↦ mixedEmbedding.normAtPlace w x ^ 2) := by
  classical
  by_cases hw : w.IsReal
  · let p := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {v : InfinitePlace F // v.IsReal} ↦ ℝ) ⟨w,hw⟩).comp
      (ContinuousLinearMap.fst ℝ ({v : InfinitePlace F // v.IsReal} → ℝ) ({v : InfinitePlace F // v.IsComplex} → ℂ))
    have hp : Function.HasTemperateGrowth (fun x : Mixed ↦ p x ^ 2) := p.hasTemperateGrowth.pow 2
    simp only [mixedEmbedding.normAtPlace_apply_of_isReal hw, Real.norm_eq_abs, sq_abs]
    exact hp
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let p := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {v : InfinitePlace F // v.IsComplex} ↦ ℂ) ⟨w,hc⟩).comp
      (ContinuousLinearMap.snd ℝ ({v : InfinitePlace F // v.IsReal} → ℝ) ({v : InfinitePlace F // v.IsComplex} → ℂ))
    let r := Complex.reCLM.comp p
    let i := Complex.imCLM.comp p
    have hp := (r.hasTemperateGrowth.mul r.hasTemperateGrowth).add (i.hasTemperateGrowth.mul i.hasTemperateGrowth)
    simp only [mixedEmbedding.normAtPlace_apply_of_isComplex hc, Complex.sq_norm, Complex.normSq_apply]
    exact hp

/-- Squaring the normalized product modulus makes it a polynomial in the real
and imaginary coordinates, including on the coordinate hyperplanes. -/
private theorem cutoff_modSq_temperate : Function.HasTemperateGrowth (fun x : Mixed ↦ mixedEmbedding.norm x ^ 2) := by
  classical
  have hprod (s : Finset (InfinitePlace F)) :
      Function.HasTemperateGrowth (fun x : Mixed ↦ ∏ w ∈ s, (mixedEmbedding.normAtPlace w x ^ 2) ^ w.mult) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw ih =>
      simp only [Finset.prod_insert hw]
      exact ((cutoff_local_modSq_temperate w).pow w.mult).mul ih
  convert hprod Finset.univ using 1
  funext x
  rw [mixedEmbedding.norm_apply, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro w _
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- At the identity, derivatives of a rescaled bump of the squared modulus
are bounded independently of its positive scale. Large scales vanish locally. -/
private theorem cutoff_bump_at_one (φ : SchwartzMap ℝ ℝ) (hs : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-2) 2)
    (k : ℕ) : ∃ C ≥ 0, ∀ s ≥ (0:ℝ),
      ‖iteratedFDeriv ℝ k (fun x : Mixed ↦ φ (s * (modSq x))) 1‖ ≤ C := by
  let P := fun x : Mixed ↦ mixedEmbedding.norm x ^ 2
  have hP : P.HasTemperateGrowth := cutoff_modSq_temperate
  obtain ⟨d,D,hD,hbound⟩ := hP.norm_iteratedFDeriv_le_uniform k
  let K := max 1 (2 * (D * (1 + ‖(1 : Mixed)‖)^d))
  have hK : 1 ≤ K := le_max_left _ _
  let Q := ∑ i ∈ Finset.range (k+1), SchwartzMap.seminorm ℝ 0 i φ
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  refine ⟨k.factorial * Q * K^k, by positivity, fun s hs₀ ↦ ?_⟩
  have hcont : Continuous (fun x ↦ s * P x) := continuous_const.mul hP.1.continuous
  by_cases h : s ≤ 2
  · have hsm : ContDiff ℝ (k : ℕ) (fun x : Mixed ↦ s * P x) := contDiff_const.mul (hP.1.of_le (by simp))
    apply norm_iteratedFDeriv_comp_le (φ.smooth k) hsm (n := k) le_rfl (1:Mixed)
    · intro i hi
      exact (φ.norm_iteratedFDeriv_le_seminorm ℝ i _).trans
        (Finset.single_le_sum (fun j _ ↦ apply_nonneg (SchwartzMap.seminorm ℝ 0 j) φ)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    · intro i hi hik
      change ‖iteratedFDeriv ℝ i (fun x : Mixed ↦ s • P x) 1‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hP.1.contDiffAt.of_le (by simp)), norm_smul, Real.norm_of_nonneg hs₀]
      exact ((mul_le_mul h (hbound i hik _) (norm_nonneg _) (by norm_num)).trans (le_max_right _ _)).trans
        (le_self_pow₀ hK (by omega))
  · have h1 : 2 < s * P 1 := by simpa [P] using lt_of_not_ge h
    have hv : (fun x : Mixed ↦ φ (s * P x)) =ᶠ[𝓝 1] 0 := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h1)] with x hx
      exact image_eq_zero_of_notMem_tsupport (fun h ↦ (not_le_of_gt hx) (hs h).2)
    have he := (hv.iteratedFDeriv ℝ k).self_of_nhds
    rw [show (fun x : Mixed ↦ φ (s * modSq x)) = (fun x ↦ φ (s * P x)) from rfl, he, iteratedFDeriv_zero]
    simpa using (show 0 ≤ (k.factorial:ℝ) * Q * K^k by positivity)

/-- Rescaling a bump in the modulus costs at most one power of the reciprocal
smallest radius per derivative. This follows by dilating the point to one. -/
private theorem cutoff_bump_deriv (φ : SchwartzMap ℝ ℝ) (hs : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-2) 2)
    (k : ℕ) : ∃ C ≥ 0, ∀ s ≥ (0:ℝ), ∀ u : Mixedˣ,
      ‖iteratedFDeriv ℝ k (fun x : Mixed ↦ φ (s * modSq x)) u.val‖ ≤ C * (max 1 ‖u⁻¹.val‖)^k := by
  obtain ⟨C,hC,h⟩ := cutoff_bump_at_one (F := F) φ hs k
  refine ⟨C,hC,fun s hs u ↦ ?_⟩
  let D := ContinuousLinearMap.mul ℝ Mixed u⁻¹.val
  let a := s * modSq u.val
  let f := fun x : Mixed ↦ φ (a * modSq x)
  have hf : ContDiff ℝ (k : ℕ) f := (φ.smooth k).comp
    (contDiff_const.mul (cutoff_modSq_temperate (F := F)).1 |>.of_le (by simp))
  have hfun : (fun x : Mixed ↦ φ (s * modSq x)) = f ∘ D := by
    funext x
    change _ = φ ((s * mixedEmbedding.norm u.val ^ 2) * mixedEmbedding.norm (u⁻¹.val * x) ^ 2)
    apply congrArg φ
    rw [map_mul mixedEmbedding.norm, mul_pow, ← mul_assoc, mul_assoc s, ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow, mul_one]
  have hD : ‖D‖ ≤ ‖u⁻¹.val‖ := D.opNorm_le_bound (norm_nonneg _) (norm_mul_le _)
  have h1 : D u.val = 1 := u.inv_mul
  rw [hfun, D.iteratedFDeriv_comp_right hf _ le_rfl, h1]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply mul_le_mul (h a (mul_nonneg hs (sq_nonneg _))) (pow_le_pow_left₀ (norm_nonneg _) (hD.trans (le_max_right _ _)) _)
    (pow_nonneg (norm_nonneg _) _) hC

/-- Multiplier of the error after cutting off equally at both ends of the
positive modulus. Squaring the modulus makes the multipliers smooth at the walls. -/
private def cutoff_remainder (φ : SchwartzMap ℝ ℝ) (a b : ℝ) (x : Mixed) : ℝ :=
  1 - φ (a * modSq x) + φ (b * modSq x)

private theorem cutoff_remainder_temperate (φ : SchwartzMap ℝ ℝ) (a b : ℝ) :
    Function.HasTemperateGrowth (cutoff_remainder (F := F) φ a b) := by
  let P := fun x : Mixed ↦ mixedEmbedding.norm x ^ 2
  have hp : P.HasTemperateGrowth := cutoff_modSq_temperate
  have h (t : ℝ) : Function.HasTemperateGrowth (φ ∘ (fun x : Mixed ↦ t * P x)) :=
    φ.hasTemperateGrowth.comp ((Function.HasTemperateGrowth.const t).mul hp)
  exact ((Function.HasTemperateGrowth.const (1:ℝ)).sub (h a)).add (h b)

/-- Every derivative of the error multiplier satisfies the same uniform
inverse-coordinate estimate. -/
private theorem cutoff_remainder_deriv (φ : SchwartzMap ℝ ℝ) (hs : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-2) 2)
    (i : ℕ) : ∃ C ≥ 0, ∀ a ≥ (0:ℝ), ∀ b ≥ (0:ℝ), ∀ u : Mixedˣ,
      ‖iteratedFDeriv ℝ i (cutoff_remainder φ a b) u.val‖ ≤ C * (max 1 ‖u⁻¹.val‖)^i := by
  obtain ⟨D,hD,hd⟩ := cutoff_bump_deriv (F := F) φ hs i
  have hc (s : ℝ) : ContDiff ℝ i (fun x : Mixed ↦ φ (s * modSq x)) :=
    (φ.smooth i).comp (contDiff_const.mul (cutoff_modSq_temperate (F := F)).1 |>.of_le (by simp))
  refine ⟨1+D+D, by positivity, fun a ha b hb u ↦ ?_⟩
  let X := (max 1 ‖u⁻¹.val‖)^i
  have hX : 1 ≤ X := one_le_pow₀ (le_max_left _ _)
  have h1 : ‖iteratedFDeriv ℝ i (fun _ : Mixed ↦ (1:ℝ)) u.val‖ ≤ X := by
    cases i with
    | zero => simp [X, norm_iteratedFDeriv_zero]
    | succ i =>
      rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i) (1:ℝ)) u.val]
      exact (norm_zero (E := Mixed [×i+1]→L[ℝ] ℝ)) ▸ (zero_le_one.trans hX)
  change ‖iteratedFDeriv ℝ i (fun x : Mixed ↦ (1:ℝ) - φ (a * modSq x) + φ (b * modSq x)) u.val‖ ≤ _
  change ‖iteratedFDeriv ℝ i ((fun x : Mixed ↦ (1:ℝ) - φ (a * modSq x)) + (fun x ↦ φ (b * modSq x))) u.val‖ ≤ _
  rw [iteratedFDeriv_add_apply (contDiff_const.sub (hc a)).contDiffAt (hc b).contDiffAt,
    show (fun x : Mixed ↦ (1:ℝ) - φ (a * modSq x)) = (fun _ ↦ (1:ℝ)) - (fun x ↦ φ (a * modSq x)) from rfl,
    iteratedFDeriv_sub_apply contDiffAt_const (hc a).contDiffAt]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (_ + _) + _ := add_le_add (norm_sub_le ..) le_rfl
    _ ≤ X + D*X + D*X := add_le_add (add_le_add h1 (hd a ha u)) (hd b hb u)
    _ = _ := by dsimp only [X]; ring

/-- After the product rule, all weighted derivatives of the error have one
spare power of the radius or its inverse. The bound is uniform in both scales. -/
private theorem cutoff_remainder_weighted (φ : SchwartzMap ℝ ℝ) (hs : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-2) 2)
    (f : ArchTest) (p n m : ℕ) (hm : 2*n+2 < m)
    (hjet : ∀ (w : InfinitePlace F) x, normalBlock(w) * x = 0 → ∀ j ≤ m,
      iteratedFDeriv ℝ j (f : Mixed → ℂ) x = 0) :
    ∃ C ≥ 0, ∀ a ≥ (0:ℝ), ∀ b ≥ (0:ℝ), ∀ u : Mixedˣ,
      max (1+‖u.val‖) (max 1 ‖u⁻¹.val‖) * (‖u.val‖^p *
        ‖iteratedFDeriv ℝ n (fun x : Mixed ↦ cutoff_remainder φ a b x • f x) u.val‖) ≤ C := by
  choose A hA hA' using cutoff_remainder_deriv (F := F) φ hs
  choose B hB hB' using fun i : Fin (n+1) ↦ cutoff_weighted_flat f p i.val (n-i.val) m
    (by have := i.isLt; omega) hjet
  let C (i : Fin (n+1)) := (n.choose i : ℝ) * A i * B i
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ by dsimp [C]; positivity [hA i, hB i]), fun a ha b hb u ↦ ?_⟩
  let r := 1 + ‖u.val‖
  let s := max 1 ‖u⁻¹.val‖
  let R := max r s
  have hr : 1 ≤ r := le_add_of_nonneg_right (norm_nonneg _)
  have hs₁ : 1 ≤ s := le_max_left _ _
  have hR : R ≤ r * s := max_le (le_mul_of_one_le_right (zero_le_one.trans hr) hs₁)
    (le_mul_of_one_le_left (zero_le_one.trans hs₁) hr)
  have hder := norm_iteratedFDeriv_smul_le ((cutoff_remainder_temperate (F := F) φ a b).1.of_le (by simp))
    (f.smooth n) u.val (n := n) le_rfl
  rw [← Fin.sum_univ_eq_sum_range] at hder
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hder (pow_nonneg (norm_nonneg _) p))
    (zero_le_one.trans (hr.trans (le_max_left _ _)))).trans
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let D := ‖iteratedFDeriv ℝ (n-i.val) (f : Mixed → ℂ) u.val‖
  have hpow : ‖u.val‖ ^ p ≤ r^p := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) p
  calc
    _ ≤ (r*s) * (r^p * ((n.choose i:ℝ) * (A i * s^i.val) * D)) := by
      gcongr
      exact hA' i a ha b hb u
    _ = (n.choose i:ℝ) * A i * (r^(p+1) * s^(i.val+1) * D) := by rw [pow_succ,pow_succ]; ring
    _ ≤ C i := mul_le_mul_of_nonneg_left (hB' i u) (mul_nonneg (by positivity) (hA i))

/-- The error vanishes on an open neighborhood of every point with bounded
coordinates and bounded inverse coordinates once the two scales are far enough apart. -/
private theorem cutoff_remainder_center (φ : SchwartzMap ℝ ℝ)
    (h₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ t = 1) (h₂ : ∀ t : ℝ, 2 ≤ t → φ t = 0)
    (q L : ℝ) (hq : 0 < q) :
    ∀ᶠ R : ℝ in atTop, ∀ u : Mixedˣ, max (1 + ‖u.val‖) (max 1 ‖u⁻¹.val‖) ≤ L →
      cutoff_remainder φ (q^2/R) (q^2*R) =ᶠ[𝓝 u.val] 0 := by
  let P := fun x : Mixed ↦ mixedEmbedding.norm x ^ 2
  have hPc : Continuous P := (cutoff_modSq_temperate (F := F)).1.continuous
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Mixed) L).bddAbove_image hPc.continuousOn
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (q^2*K), eventually_gt_atTop (2*K/q^2)] with R hR hR₁ hR₂
  intro u hu
  have hu₁ := (max_le_iff.mp hu).1
  have hu₂ := (max_le_iff.mp (max_le_iff.mp hu).2).2
  have hb (v : Mixed) (hv : ‖v‖ ≤ L) : P v ≤ K := hK ⟨v, by simpa [Metric.mem_closedBall] using hv, rfl⟩
  have hi : P u⁻¹.val * P u.val = 1 := by dsimp [P]; rw [← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow]
  have hp : 0 < P u.val := lt_of_le_of_ne (sq_nonneg _) (fun h ↦ by rw [← h, mul_zero] at hi; exact zero_ne_one hi)
  have hsmall : (q^2/R)*P u.val < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hR]
    exact (mul_le_mul_of_nonneg_left (hb _ (by linarith)) (sq_nonneg q)).trans_lt hR₁
  have hlarge : 2 < (q^2*R)*P u.val := calc
    (2:ℝ) = (2 * P u⁻¹.val) * P u.val := by rw [mul_assoc,hi,mul_one]
    _ < _ := mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left (hb _ hu₂) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
      ((div_lt_iff₀ (sq_pos_of_pos hq)).mp hR₂ |>.trans_eq (mul_comm _ _))) hp
  have hlow := (continuous_const.mul hPc).continuousAt.eventually (gt_mem_nhds hsmall)
  have hhigh := (continuous_const.mul hPc).continuousAt.eventually (lt_mem_nhds hlarge)
  filter_upwards [hlow,hhigh] with x hx hx'
  change 1 - φ ((q^2/R)*P x) + φ ((q^2*R)*P x) = 0
  rw [h₁ _ (mul_nonneg (div_nonneg (sq_nonneg _) hR.le) (sq_nonneg _)) hx.le, h₂ ((q^2*R)*P x) hx'.le, sub_self, add_zero]

/-- A nonunit in the mixed algebra lies on one of the coordinate hyperplanes. -/
private theorem cutoff_nonunit_wall (x : Mixed) (hx : ¬IsUnit x) :
    ∃ w : InfinitePlace F, normalBlock(w) * x = 0 := by
  obtain ⟨z,rfl⟩ := (mixedR).surjective x
  have hn : ¬ ∀ w : InfinitePlace F, IsUnit (z w) := fun h ↦ hx ((Pi.isUnit_iff.mpr h).map (mixedR).toRingHom)
  obtain ⟨w,hw⟩ := not_forall.mp hn
  have hz : z w = 0 := not_ne_iff.mp (fun h ↦ hw (isUnit_iff_ne_zero.mpr h))
  refine ⟨w, ?_⟩
  rw [← map_mul, ← (mixedR).map_zero]
  apply congrArg mixedR
  funext v
  change (Pi.single w (1:w.Completion) v) * z v = 0
  by_cases hv : v = w
  · subst v; rw [hz,mul_zero]
  · rw [Pi.single_eq_of_ne hv,zero_mul]

/-- Uniform estimates off a compact set and eventual equality on that compact
set give convergence of one weighted Cartesian seminorm. -/
private theorem cutoff_remainder_small (φ : SchwartzMap ℝ ℝ) (hs : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-2) 2)
    (h₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ t = 1) (h₂ : ∀ t : ℝ, 2 ≤ t → φ t = 0)
    (q : ℝ) (hq : 0 < q) (f : ArchTest) (p n m : ℕ) (hm : 2*n+2 < m)
    (hjet : ∀ (w : InfinitePlace F) x, normalBlock(w) * x = 0 → ∀ j ≤ m,
      iteratedFDeriv ℝ j (f : Mixed → ℂ) x = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, SchwartzMap.seminorm ℂ p n (SchwartzMap.smulLeftCLM ℂ
      (cutoff_remainder φ (q^2/R) (q^2*R)) f) < δ := by
  obtain ⟨C,hC,h⟩ := cutoff_remainder_weighted φ hs f p n m hm hjet
  let L := C / (δ/2) + 1
  have hhalf := half_pos hδ
  filter_upwards [eventually_gt_atTop (0:ℝ), cutoff_remainder_center (F := F) φ h₁ h₂ q L hq] with R hR hcent
  let g := cutoff_remainder (F := F) φ (q^2/R) (q^2*R)
  have hg : g.HasTemperateGrowth := cutoff_remainder_temperate φ _ _
  apply lt_of_le_of_lt _ (half_lt_self hδ)
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ hhalf.le
  intro x
  rw [SchwartzMap.smulLeftCLM_apply hg]
  by_cases hx : IsUnit x
  · obtain ⟨u,rfl⟩ := hx
    let r := max (1 + ‖u.val‖) (max 1 ‖u⁻¹.val‖)
    by_cases hc : r ≤ L
    · have he : (fun x : Mixed ↦ g x • f x) =ᶠ[𝓝 u.val] 0 := (hcent u hc).mono (fun x hx ↦ by
        change g x • f x = 0
        rw [show g x = 0 from hx, zero_smul])
      rw [(he.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_zero]
      simpa using hhalf.le
    · have hh := h (q^2/R) (by positivity) (q^2*R) (by positivity) u
      change r * _ ≤ C at hh
      have hr : 0 < r := zero_lt_one.trans_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _))
      apply (le_of_mul_le_mul_left _ hr)
      refine hh.trans ?_
      have hh' := mul_le_mul_of_nonneg_right (le_of_not_ge hc) hhalf.le
      dsimp only [L] at hh'
      rw [add_mul, div_mul_cancel₀ _ hhalf.ne', one_mul] at hh'
      linarith
  · obtain ⟨w,hw⟩ := cutoff_nonunit_wall x hx
    have hh := norm_iteratedFDeriv_smul_le (hg.1.of_le (by simp)) (f.smooth n) x (n := n) le_rfl
    have hz (i : ℕ) : (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (n-i) (f : Mixed → ℂ) x‖ = 0 := by
      rw [hjet w x hw (n-i) (by omega), norm_zero, mul_zero]
    rw [Finset.sum_eq_zero (fun i _ ↦ hz i)] at hh
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg _) _) hh).trans hhalf.le

/-- The scalar cutoff is supported in a compact interval of positive units.
Both bump evaluations agree at zero and outside this interval. -/
private theorem cutoff_modulus_support (φ : ℝ → ℝ) (h₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ t = 1)
    (h₂ : ∀ t : ℝ, 2 ≤ t → φ t = 0) (R : ℝ) (hR : 1 ≤ R) :
    ∃ B : TopologicalSpace.Compacts ℝ≥0ˣ, ∀ t : ℝ≥0ˣ,
      φ ((t.val : ℝ)^2/R) - φ (R*(t.val : ℝ)^2) ≠ 0 → t ∈ B := by
  let K := Set.Icc R⁻¹ (2*R)
  have hr := zero_lt_one.trans_le hR
  let e := Nonneg.unitsHomeomorphPos ℝ
  let lift (x : K) := e.symm ⟨x.val, (inv_pos.mpr hr).trans_le x.property.1⟩
  have hcont : Continuous lift := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (show IsCompact K from isCompact_Icc)
  refine ⟨⟨Set.range lift, isCompact_range hcont⟩, fun u hu ↦ ?_⟩
  let t := (u.val : ℝ)
  have ht : 0 ≤ t := u.val.coe_nonneg
  have hK : t ∈ K := by
    constructor
    · by_contra! h
      have ht₁ : t ≤ 1 := h.le.trans ((inv_le_one₀ hr).mpr hR)
      have ht₂ : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht ht₁
      have hlow : t^2/R ≤ 1 := (div_le_one hr).mpr (ht₂.trans (ht₁.trans hR))
      have hhigh : R*t^2 ≤ 1 := (mul_le_mul_of_nonneg_left (ht₂.trans h.le) hr.le).trans_eq (mul_inv_cancel₀ hr.ne')
      apply hu
      rw [show ((u.val:ℝ)) = t from rfl, h₁ _ (by positivity) hlow, h₁ _ (by positivity) hhigh, sub_self]
    · by_contra! h
      have ht₁ : 1 ≤ t := by linarith
      have ht₂ : t ≤ t^2 := by rw [sq]; exact le_mul_of_one_le_right ht ht₁
      have hlow : 2 ≤ t^2/R := (le_div_iff₀ hr).mpr (h.le.trans ht₂)
      have hhigh : 2 ≤ R*t^2 := (show 2 ≤ t by linarith).trans (ht₂.trans (le_mul_of_one_le_left (sq_nonneg t) hR))
      apply hu
      rw [show ((u.val:ℝ)) = t from rfl, h₂ _ hlow, h₂ _ hhigh, sub_self]
  exact ⟨⟨t,hK⟩, e.symm_apply_apply u⟩

/-- Paper: Theorem 6.2.1.2, p. 288. A common smooth cutoff of the scaled
Archimedean modulus approximates finitely many coefficients with vanishing jets
in the required weighted Cartesian seminorms. -/
private theorem cutoff_log_norm_coefficients {k : ℕ} (b : Fin k → ArchTest) (q : Fin k → ℝ)
    (hq : ∀ j, 0 < q j) (I : Finset (ℕ × ℕ)) (m : ℕ) (hm : 2 * I.sup Prod.snd + 2 < m)
    (hjet : ∀ j (w : InfinitePlace F) x, normalBlock(w) * x = 0 → ∀ n ≤ m,
      iteratedFDeriv ℝ n (b j : Mixed → ℂ) x = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (κ : ℝ → ℂ) (B : TopologicalSpace.Compacts ℝ≥0ˣ) (c : Fin k → ArchTest),
      (∀ t : ℝ≥0ˣ, κ (t.val : ℝ) ≠ 0 → t ∈ B) ∧ κ 0 = 0 ∧
      ∀ j, I.sup archSeminorms (b j - c j) < δ ∧
        ∀ x, c j x = κ (q j * mixedEmbedding.norm x) * b j x := by
  let χ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let φ := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have hs : tsupport (φ : ℝ → ℝ) ⊆ Set.Icc (-2) 2 := by
    change tsupport (χ : ℝ → ℝ) ⊆ _
    rw [χ.tsupport_eq, Real.closedBall_eq_Icc]
    simp [χ]
  have h₁ (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : φ t = 1 :=
    χ.one_of_mem_closedBall (by simpa [χ, Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg ht] using ht')
  have h₂ (t : ℝ) (ht : 2 ≤ t) : φ t = 0 :=
    χ.zero_of_le_dist (by simpa [χ, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ t)] using ht)
  have hall (j : Fin k) (v : ℕ × ℕ) (hv : v ∈ I) := cutoff_remainder_small φ hs h₁ h₂ (q j) (hq j)
    (b j) v.1 v.2 m (by have := Finset.le_sup (f := Prod.snd) hv; omega) (hjet j) δ hδ
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_all.mpr
    (fun j : Fin k ↦ I.eventually_all.mpr (fun v hv ↦ hall j v hv)))).exists
  obtain ⟨B,hB⟩ := cutoff_modulus_support φ h₁ h₂ R hR
  let κ (t : ℝ) := (φ (t^2/R) - φ (R*t^2) : ℝ)
  let g (j : Fin k) := cutoff_remainder (F := F) φ (q j^2/R) (q j^2*R)
  let c (j : Fin k) := b j - SchwartzMap.smulLeftCLM ℂ (g j) (b j)
  refine ⟨fun t ↦ (κ t : ℂ), B,c,fun t ht ↦ hB t (fun hh ↦ ht (by change (κ (t.val:ℝ):ℂ) = 0; exact_mod_cast hh)), by simp [κ], fun j ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · change I.sup archSeminorms (b j - (b j - _)) < δ
    rw [sub_sub_cancel]
    exact Seminorm.finset_sup_apply_lt hδ (fun v hv ↦ h j v hv)
  · rw [show c j = _ from rfl, sub_apply, SchwartzMap.smulLeftCLM_apply_apply (cutoff_remainder_temperate φ _ _)]
    have h₃ : q j ^ 2 / R * modSq x = (q j * mixedEmbedding.norm x)^2/R := by rw [mul_pow,div_mul_eq_mul_div]
    have h₄ : q j ^ 2 * R * modSq x = R*(q j * mixedEmbedding.norm x)^2 := by rw [mul_pow]; ring
    change b j x - ((1 - φ (q j^2/R*modSq x) + φ (q j^2*R*modSq x) : ℝ) : ℂ) * b j x = _
    rw [h₃,h₄]
    simp only [κ,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    ring

/-- Paper: Theorem 6.2.1.2, p. 288. After the Euler factors, a common smooth
cutoff of the log norm approximates all of the finitely many coefficients in
the specified Cartesian Schwartz seminorms. The cutoffs extend by zero on the
coordinate hyperplanes. -/
private theorem cutoff_taylor_norm {k : ℕ} (M : Fin k → ArchTest →L[ℂ] Eₛ)
    (hM : cutoff_shellTemplates M) (I : Finset (ℕ × ℕ)) (m : ℕ) (hm : 2 * I.sup Prod.snd + 2 < m)
    (A : AllPlaces → Endₛ)
    (hA : ∀ w j, sLocalThetaKernel_eq_closure_factorAt (.inr (w,j)) (A (.inr (w,j))) ∧
      ∀ g f, A (.inr (w,j)) (Lₛ g f) = Lₛ g (A (.inr (w,j)) f))
    (a : Fin k → ArchTest) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (κ : ℝ≥0ˣ → ℂ) (B : TopologicalSpace.Compacts ℝ≥0ˣ) (b c : Fin k → ArchTest),
      Function.support κ ⊆ B ∧
      ∀ j, M j (b j) = archFactors(A, m) (M j (a j)) ∧ I.sup archSeminorms (b j - c j) < δ ∧
        (∀ g : Gₛ, M j (c j) (Multiplicative.ofAdd g.val) =
          κ (sIdeleNorm F S g) * M j (b j) (Multiplicative.ofAdd g.val)) ∧
        ∀ x : SAdeleRing F S, ¬ IsUnit x → M j (c j) (Multiplicative.ofAdd x) = 0 := by
  obtain ⟨t,r,hr,hs,hM⟩ := hM
  choose b hb hj using fun j ↦ cutoff_template_jets (M j) (t j) (hM j) A m hA (a j)
  let q (j : Fin k) := ∏ v : S, (r j v : ℝ)
  have hq (j) : 0 < q j := Finset.prod_pos fun v _ ↦ hr j v
  obtain ⟨κ,B,c,hB,h0,hc⟩ := cutoff_log_norm_coefficients b q hq I m hm hj δ hδ
  have hqv (j) (y : Finites) (hy : t j y ≠ 0) : q j = ∏ v, ‖y v‖ :=
    Finset.prod_congr rfl fun v _ ↦ congrArg NNReal.toReal (hs j y hy v).symm
  refine ⟨fun u ↦ κ (u.val : ℝ), B, b, c, fun u hu ↦ hB u hu, fun j ↦ ⟨hb j, (hc j).1, ?_, ?_⟩⟩
  · intro g
    rw [hM, hM, (hc j).2, mul_assoc]
    by_cases ht : t j g.val.2 = 0
    · rw [ht, mul_zero, mul_zero, mul_zero]
    · rw [hqv j _ ht, cutoff_modulus_unit]
  · intro x hx
    rw [hM, (hc j).2]
    by_cases ht : t j x.2 = 0
    · rw [ht, mul_zero]
    · rw [hqv j _ ht, cutoff_modulus_nonunit x hx, h0, zero_mul, zero_mul]

/-- Paper: Theorem 6.2.1.2, p. 288. After annihilating the Taylor jets through
order m, truncation in the logarithm of the norm approximates a reduced kernel
test in the prescribed distribution seminorm and preserves the kernel. -/
private theorem cutoff_norm_band {k : ℕ} (M : Fin k → ArchTest →L[ℂ] Eₛ)
    (hM : cutoff_shellTemplates M) (T : StrongDual ℂ Eₛ) (I : Finset (ℕ × ℕ)) (C : ℝ≥0)
    (hT : ∀ j a, ‖T (M j a)‖ ≤ C * I.sup archSeminorms a)
    (m : ℕ) (hm : 2 * I.sup Prod.snd + 2 < m) (A : AllPlaces → Endₛ)
    (hA : ∀ w j, sLocalThetaKernel_eq_closure_factorAt (.inr (w,j)) (A (.inr (w,j))) ∧
      ∀ g f, A (.inr (w,j)) (Lₛ g f) = Lₛ g (A (.inr (w,j)) f))
    (a : Fin k → ArchTest) (ha : (∑ j, M j (a j)) ∈ Kₛ(S)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b ∈ Kₛ(S), ∃ (B : TopologicalSpace.Compacts ℝ≥0ˣ) (r : Finset (S → ℝ≥0)),
      (∃ c : Fin k → ArchTest, b = ∑ j, M j (c j)) ∧
      cutoff_supported_in_band b B r ∧ ‖T (archFactors(A, m) (∑ j, M j (a j)) - b)‖ < ε := by
  classical
  let H := archFactors(A, m)
  let y := ∑ j, M j (a j)
  have hH : H y ∈ Kₛ(S) := by
    change ((Finset.univ : Finset (archIndex(m))).toList.map fun i ↦ A (.inr (i.1, i.2.val))).prod y ∈ Kₛ(S)
    generalize (Finset.univ : Finset (archIndex(m))).toList = l
    induction l with
    | nil => exact ha
    | cons i l ih => exact cutoff_euler_kernel _ _ _ (hA i.1 i.2.val).1 _ ih
  let δ := ε / ((k : ℝ) * C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨κ, B, b, c, hB, hbc⟩ := cutoff_taylor_norm M hM I m hm A hA a δ hδ
  let bR := ∑ j, M j (c j)
  have he : H y = ∑ j, M j (b j) := (map_sum H _ _).trans (Finset.sum_congr rfl fun j _ ↦ (hbc j).1.symm)
  let ev (x : SAdeleRing F S) : Eₛ →ₗ[ℂ] ℂ :=
    (LinearMap.proj (Multiplicative.ofAdd x)).comp (schwartzBruhatSubmodule _).subtype
  have hval (g : Gₛ) : ev g.val bR = κ (sIdeleNorm F S g) * ev g.val (H y) := by
    rw [he, map_sum (ev g.val) (fun j ↦ M j (b j)), Finset.mul_sum]
    exact (map_sum (ev g.val) _ _).trans (Finset.sum_congr rfl fun j _ ↦ (hbc j).2.2.1 g)
  obtain ⟨tpl, r, -, hr, htpl⟩ := hM
  refine ⟨bR, cutoff_norm_kernel _ _ hH κ hval, B, Finset.univ.image r, ⟨c,rfl⟩, fun x hx ↦ ?_, ?_⟩
  · have hn (h : ∀ j, ev x (M j (c j)) = 0) : False :=
      hx ((map_sum (ev x) _ _).trans (Finset.sum_eq_zero fun j _ ↦ h j))
    obtain ⟨j, hj⟩ := not_forall.mp hn
    have hunit : IsUnit x := not_not.mp (fun h ↦ hj ((hbc j).2.2.2 x h))
    obtain ⟨g, rfl⟩ := hunit
    refine ⟨g, rfl, hB (mul_ne_zero_iff.mp ((hval g).symm.trans_ne hx)).1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact funext fun v ↦ (hr j g.val.2 (mul_ne_zero_iff.mp ((htpl j (c j) g.val).symm.trans_ne hj)).2 v).symm
  · change ‖T (H y - bR)‖ < ε
    rw [he, ← Finset.sum_sub_distrib, map_sum]
    have hbound (j : Fin k) : ‖T (M j (b j) - M j (c j))‖ ≤ (C : ℝ) * δ := by
      rw [← map_sub]
      exact (hT j _).trans (mul_le_mul_of_nonneg_left (hbc j).2.1.le C.coe_nonneg)
    calc
      _ ≤ ∑ j, ‖T (M j (b j) - M j (c j))‖ := norm_sum_le ..
      _ ≤ ∑ _ : Fin k, (C : ℝ) * δ := Finset.sum_le_sum fun j _ ↦ hbound j
      _ = k * C * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ < ε := by
        have hh : ((k : ℝ) * C + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
        linarith [hδ]

section

open Set
open scoped ContDiff

/-- Bruhat smoothness pulls back along a continuous homomorphism. Each source
stage has compactly generated image, so its generators fit in one target stage. -/
private theorem cutoff_smooth_pullback {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [T2Space A] [T2Space B] [LocallyCompactSpace A] [LocallyCompactSpace B]
    (q : A →ₜ* B) {g : B → ℂ}
    (hg : IsBruhatSmooth g) : IsBruhatSmooth (g ∘ q) := by
  intro p
  obtain ⟨k, hk, hinv, hdesc⟩ := hg p
  obtain ⟨H₀,hH₀⟩ := exists_openCompactlyGeneratedSubgroup_contains hk.isCompact
  let b₀ : BruhatStructuralPair B := ⟨(H₀.val,OrderDual.toDual k),H₀.property.1,H₀.property.2,hk,hH₀⟩
  obtain ⟨l, hl, hq⟩ := exists_good_subgroup_image_in_kernel q b₀
  refine ⟨l, hl, fun u x ↦ ?_, fun a ha ↦ ?_⟩
  · change g (q (u.val * x)) = g (q x)
    rw [map_mul]
    exact hinv ⟨q u.val, hq ⟨u.val, u.property, rfl⟩⟩ _
  obtain ⟨K,_,hK,hgen⟩ := a.property.2.1
  let d := q.toMonoidHom.comp a.val.1.subtype
  obtain ⟨H,hH⟩ := exists_openCompactlyGeneratedSubgroup_contains
    (hk.isCompact.union (hK.image (q.continuous.comp continuous_subtype_val)))
  have hmap : ⊤ ≤ H.val.comap d := hgen ▸ (Subgroup.closure_le _).mpr
    (fun x hx ↦ hH (Or.inr ⟨x,hx,rfl⟩))
  let b : BruhatStructuralPair B := ⟨(H.val,OrderDual.toDual k),H.property.1,H.property.2,hk,
    fun _ h ↦ hH (Or.inl h)⟩
  obtain ⟨g₀, hg₀, hsm⟩ := hdesc b rfl
  let r : a.val.1 →ₜ* H.val :=
    ⟨d.codRestrict H.val (fun _ ↦ hmap trivial),
      (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let r₀ : a.val.1 →* b.quotient := (QuotientGroup.mk' _).comp r.toMonoidHom
  have hr₀ : Continuous r₀ := QuotientGroup.continuous_mk.comp r.continuous
  have hker : (OrderDual.ofDual a.val.2).comap a.val.1.subtype ≤ r₀.ker := by
    intro x hx
    change (QuotientGroup.mk (r x) : b.quotient) = 1
    apply (b.quotient_mk_eq_one (r x)).mpr
    exact hq ⟨x.val, ha ▸ hx, rfl⟩
  let v : a.quotient →* b.quotient := QuotientGroup.lift _ r₀ hker
  have hv : Continuous v := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hr₀
  refine ⟨g₀ ∘ v, fun x ↦ hg₀ (r x), fun e z d ↦ ?_⟩
  let e' := Classical.choice b.elementary
  let T := AddMonoidHom.toMultiplicative.symm
    (e'.equiv.toMonoidHom.comp (v.comp e.equiv.symm.toMonoidHom))
  have hT : Continuous T := e'.equiv.continuous.comp (hv.comp e.equiv.symm.continuous)
  have hs := contDiff_comp_elementaryHom T hT
    (f := fun y ↦ g₀ (e'.equiv.symm (Multiplicative.ofAdd y))) (hsm e') z d
  convert hs using 1
  funext u
  change g₀ (v (e.equiv.symm _)) = g₀ (e'.equiv.symm (e'.equiv (v (e.equiv.symm _))))
  rw [e'.equiv.symm_apply_apply]

/-- Bruhat differentiability of a fixed order is preserved by products. -/
private theorem cutoff_smooth_mul {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] {p : ℕ} {f g : A → ℂ}
    (hf : IsBruhatContDiff p f) (hg : IsBruhatContDiff p g) :
    IsBruhatContDiff p (f * g) := by
  obtain ⟨k, hk, hfk, hfd⟩ := hf
  obtain ⟨l, hl, hgl, hgd⟩ := hg
  refine ⟨k ⊓ l, isBruhatGoodSubgroup_inf hk hl, ?_, ?_⟩
  · intro h x
    exact congrArg₂ (· * ·) (hfk ⟨h, h.property.1⟩ x) (hgl ⟨h, h.property.2⟩ x)
  · intro a ha
    obtain ⟨f₀, hf₀, hfSmooth⟩ := bruhatContDiff_descend_of_le hk hfd a (ha ▸ inf_le_left)
    obtain ⟨g₀, hg₀, hgSmooth⟩ := bruhatContDiff_descend_of_le hl hgd a (ha ▸ inf_le_right)
    exact ⟨f₀ * g₀, fun x ↦ congrArg₂ (· * ·) (hf₀ x) (hg₀ x),
      fun e z d ↦ (hfSmooth e z d).mul (hgSmooth e z d)⟩


/-- In a strict LF-space of functions, a linear endomorphism is continuous if every
evaluation of its output is continuous. Apply Fréchet factorization to each stage
using the Hausdorff topology of pointwise convergence on the image. -/
private theorem cutoff_continuous_by_eval {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [PolynormableSpace ℂ X] (hX : IsStrictLFSpace X)
    (e : X →L[ℂ] (Y → ℂ)) (he : Injective e) (L : X →ₗ[ℂ] X)
    (hc : Continuous (e ∘ L)) : Continuous L := by
  obtain ⟨_, D, hmono, hFr, hcov, htop⟩ := hX
  let Q := e.toLinearMap.range
  let E : X →L[ℂ] Q := e.codRestrict Q (fun x ↦ ⟨x,rfl⟩)
  let t (k : ℕ) := E.comp (D k).subtypeL
  have ht (k : ℕ) : Injective (t k) := fun _ _ h ↦ Subtype.ext (he (congrArg Subtype.val h))
  have hr (k : ℕ) : range (t k) ⊆ range (t (k+1)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,hmono k.le_succ x.property⟩,rfl⟩
  have hQ (y : Q) : ∃ k, y ∈ range (t k) := by
    obtain ⟨x,hx⟩ := y.property
    obtain ⟨k,hk⟩ := hcov x
    exact ⟨k,⟨x,hk⟩,Subtype.ext hx⟩
  have hs (k : ℕ) : Continuous (L ∘ (D k).subtype) := by
    let u : D k →L[ℂ] Q := ⟨E.toLinearMap.comp (L.comp (D k).subtype),
      (hc.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨j,v,hv⟩ := frechet_factorization hFr t ht hr hQ (hFr k) u
    exact (continuous_subtype_val.comp v.continuous).congr fun x ↦
      he (congrArg Subtype.val (DFunLike.congr_fun hv x))
  let w := PolynormableSpace.withSeminorms ℂ X
  let : IsTopologicalAddGroup X := w.isTopologicalAddGroup
  have gen : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ X // ∀ k, Continuous (p ∘ (D k).subtype)} → Seminorm ℂ X) := ⟨htop⟩
  exact w.continuous_of_continuous_comp L fun p ↦ gen.continuous_seminorm
    ⟨p.val.comp L,fun k ↦ (w.continuous_seminorm p).comp (hs k)⟩

/-- The weighted theta theorem gives Bruhat smoothness of the S-unit series on the
quotient. Pulling it back and multiplying by a fixed compact test gives an idelic test. -/
private theorem cutoff_localized_theta (β : Testₛ) (f : Eₛ) :
    (fun g : Gₛ ↦ β.val g * sLocalAdelicTheta F S f g) ∈ bruhatCompactSupportSubmodule Gₛ := by
  let m : Jₛ(S) →ₜ* ℝ≥0ˣ := ⟨mₛ(S), (isProperMap_sIdeleQuotientNorm F S).continuous⟩
  let I := Set.Ioi (0 : ℝ)
  have hne : I.Nonempty := ⟨1,zero_lt_one⟩
  obtain ⟨T,hT⟩ := sLocalAdelicTheta_continuous_weighted (F := F) (S := S) I isOpen_Ioi
    Set.ordConnected_Ioi hne Subset.rfl
  have hsm := (mem_bruhatSmoothSubmodule_iff _).mp
    (modulatedExponentialDecay_mem_bruhatSmooth m I hne (T f))
  let q : Gₛ →ₜ* Jₛ(S) := ⟨classₛ, QuotientGroup.continuous_mk⟩
  have h := cutoff_smooth_pullback q hsm
  have he : (T f).val ∘ q = fun g ↦ sLocalAdelicTheta F S f g :=
    funext fun g ↦ (hT f (q g)).trans (sLocalAdelicThetaOnClasses_mk F S f g)
  rw [he] at h
  refine ⟨(mem_bruhatSmoothSubmodule_iff _).mpr fun p ↦
    cutoff_smooth_mul ((mem_bruhatSmoothSubmodule_iff _).mp β.property.1 p) (h p), β.property.2.mul_right⟩

section

section

open scoped ENNReal

section ElementaryDescent
variable {m n r m' n' r' : ℕ} {F F' : Type*}
  [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
  [AddCommGroup F'] [TopologicalSpace F'] [DiscreteTopology F']

/-- On a neighborhood of the origin the elementary cover is injective. -/
private theorem cutoff_elementaryCover_injOn :
    ∃ W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      InjOn (elementaryCoverZeroHom (r := r) (F := F)) W := by
  let W := ⋂ i : Fin n, (fun v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ v.2 i) ⁻¹'
    Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  have hW : IsOpen W := isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hzero : 0 ∈ W := by simp [W]; norm_num
  refine ⟨W, hW.mem_nhds hzero, fun x hx y hy h ↦ Prod.ext (congrArg (fun v : ElementaryLieGroup m n r F ↦ v.1) h) ?_⟩
  apply PiLp.ext
  intro i
  apply AddCircle.injOn_coe_Ico (1 : ℝ) (-(1 / 2 : ℝ))
    (Ioo_subset_Ico_self (mem_iInter.mp hx i)) (Ioo_subset_Ico_self (mem_iInter.mp hy i))
  exact congrArg (fun v : ElementaryLieGroup m n r F ↦ v.2.1 i) h

/-- Openness of the homomorphism makes its linear lift between universal covers surjective. -/
private theorem cutoff_elementaryHom_cover_rightInverse
    (a : ElementaryLieGroup m n r F →+ ElementaryLieGroup m' n' r' F')
    (ha : Continuous a) (hao : IsOpenMap a) :
    ∃ lift : (EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin n')) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      ∀ v, a (elementaryCover (lift v) 0 0) = elementaryCover v 0 0 := by
  let c := elementaryCoverZeroHom (m := m) (n := n) (r := r) (F := F)
  let d := elementaryCoverZeroHom (m := m') (n := n') (r := r') (F := F')
  let A := a.comp c
  have hA : Continuous A := ha.comp elementaryCoverZeroHom_continuous_isOpenMap.1
  let R := (AddMonoidHom.fst _ _).comp A
  let T := (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp A)
  choose l hl using fun i : Fin n' ↦ exists_addCircle_coe_linearMap_eq
    ((Pi.evalAddMonoidHom _ i).comp T) ((continuous_apply i).comp hA.snd.fst)
  let L := (R.toRealLinearMap hA.fst).prod ((EuclideanSpace.equiv (Fin n') ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi l))
  have hL (v) : d (L v) = A v := by
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ hl i v) ?_)
    have h := hA.snd.snd.isConst_of_preconnectedSpace v 0
    rw [map_zero A] at h
    exact h.symm
  obtain ⟨W, hW, hi⟩ := cutoff_elementaryCover_injOn (m := m') (n := n') (r := r') (F := F')
  have hpre : L ⁻¹' W ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (L.map_zero.symm ▸ hW)
  have hopen : IsOpenMap A := hao.comp elementaryCoverZeroHom_continuous_isOpenMap.2
  have him : A '' (L ⁻¹' W) ∈ 𝓝 0 := A.map_zero ▸ hopen.image_mem_nhds hpre
  have hd : Continuous d := elementaryCoverZeroHom_continuous_isOpenMap.1
  have hV : d ⁻¹' (A '' (L ⁻¹' W)) ∈ 𝓝 0 := hd.continuousAt.preimage_mem_nhds (d.map_zero.symm ▸ him)
  have hs : L.range = ⊤ := L.range.eq_top_of_nonempty_interior' ⟨0, mem_interior_iff_mem_nhds.mpr (by
    filter_upwards [hW, hV] with x hx hdx
    rcases hdx with ⟨u, hu, he⟩
    exact ⟨u, hi hu hx ((hL u).trans he)⟩)⟩
  obtain ⟨lift, hJ⟩ := L.exists_rightInverse_of_surjective hs
  refine ⟨lift, fun x ↦ (hL (lift x)).symm.trans (congrArg d ?_)⟩
  exact DFunLike.congr_fun hJ x

/-- Smoothness on the cover descends through an open surjective elementary homomorphism. -/
private theorem cutoff_contDiff_of_comp_elementaryHom [Finite F] {p : ℕ∞}
    (a : ElementaryLieGroup m n r F →+ ElementaryLieGroup m' n' r' F')
    (ha : Continuous a) (hao : IsOpenMap a) (hs : Surjective a)
    {f : ElementaryLieGroup m' n' r' F' → ℂ}
    (hf : ∀ z b, ContDiff ℝ p (fun u ↦ f (a (elementaryCover u z b))))
    (z : Fin r' → ℤ) (b : F') : ContDiff ℝ p (fun v ↦ f (elementaryCover v z b)) := by
  obtain ⟨lift, hJ⟩ := cutoff_elementaryHom_cover_rightInverse a ha hao
  obtain ⟨u, hu⟩ := hs (elementaryCover 0 z b)
  obtain ⟨t, ht⟩ := elementaryCover_surjective u.2.2.1 u.2.2.2 u.1 u.2.1
  have hshift (v) : elementaryCover (lift v + (u.1,t)) u.2.2.1 u.2.2.2 = elementaryCover (lift v) 0 0 + u := by
    rw [← show elementaryCover (u.1, t) u.2.2.1 u.2.2.2 = u from ht]
    simp [elementaryCover, Pi.add_def, Pi.zero_def]
  have he (v) : a (elementaryCover (lift v + (u.1, t)) u.2.2.1 u.2.2.2) = elementaryCover v z b := by
    rw [hshift, map_add, hJ, hu]
    simp [elementaryCover, Pi.add_def, Pi.zero_def]
  simp_rw [← he]
  exact (hf u.2.2.1 u.2.2.2).comp (lift.contDiff.add contDiff_const)
end ElementaryDescent
/-- Compact support bounds every polynomially weighted partial on an elementary group.
The lift in the torus coordinates need not be compactly supported. -/
private theorem cutoff_elementarySchwartz_of_compactSupport {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (f : ElementaryLieGroup m n r F → ℂ) (hc : HasCompactSupport f)
    (hf : ∀ a b, ContDiff ℝ (∞ : ℕ∞ω) (fun u ↦ f (elementaryCover u a b))) :
    f ∈ elementarySchwartzSubmodule m n r F := by
  classical
  refine ⟨hf, fun ⟨α, β, γ, δ⟩ ↦ ?_⟩
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let Index := (Fin r → ℤ) × F
  let q : X × Index → ElementaryLieGroup m n r F := fun p ↦ elementaryCover p.1 p.2.1 p.2.2
  have hqW : IsOpenQuotientMap (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ (u i : AddCircle (1 : ℝ))) :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
      (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isOpenQuotientMap
  have hq : IsOpenQuotientMap q :=
    (Homeomorph.prodAssoc _ _ Index).isOpenQuotientMap.comp
      ((IsOpenQuotientMap.id.prodMap hqW).prodMap IsOpenQuotientMap.id)
  let P (u : X) (a : Fin r → ℤ) (b : F) :=
    ((∏ i, (u.1 i : ℂ) ^ α i) * (∏ i, (a i : ℂ) ^ δ i)) * elementaryPartial f β γ u a b
  have hP (a : Fin r → ℤ) (b : F) : Continuous (fun u : X ↦ P u a b) := by
    have hpartial := (elementaryPartial_descends f β γ a b (hf a b)).1.continuous
    exact ((continuous_finsetProd _ fun i _ ↦ ((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).pow _)).mul continuous_const).mul hpartial
  let W (y : ElementaryLieGroup m n r F) := P (y.1,
    (elementaryCover_surjective y.2.2.1 y.2.2.2 y.1 y.2.1).choose) y.2.2.1 y.2.2.2
  have hW (u : X) (a : Fin r → ℤ) (b : F) : W (elementaryCover u a b) = P u a b := by
    apply congrArg (fun z : ℂ ↦ ((∏ i, (u.1 i : ℂ) ^ α i) * (∏ i, (a i : ℂ) ^ δ i)) * z)
    apply (elementaryPartial_descends f β γ a b (hf a b)).2
    exact (elementaryCover_surjective a b u.1 (fun i ↦ (u.2 i : AddCircle (1 : ℝ)))).choose_spec
  have hcont : Continuous W := hq.continuous_comp_iff.mp (continuous_prod_of_discrete_right.mpr
    fun d ↦ (hP d.1 d.2).congr (fun u ↦ (hW u d.1 d.2).symm))
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  apply lt_of_le_of_lt (b := (R.toNNReal : ℝ≥0∞)) _ ENNReal.coe_lt_top
  refine iSup_le fun u ↦ iSup_le fun a ↦ iSup_le fun b ↦ ENNReal.coe_le_coe.mpr ?_
  change ‖P u a b‖₊ ≤ R.toNNReal
  by_cases hx : elementaryCover u a b ∈ tsupport f
  · exact_mod_cast (show ‖P u a b‖ ≤ (R.toNNReal : ℝ) from
      (hW u a b) ▸ (hR _ hx).trans (Real.le_coe_toNNReal R))
  · have hcq : Continuous (fun v : X ↦ elementaryCover v a b) :=
      hq.continuous.comp (continuous_id.prodMk (continuous_const (y := (a,b))))
    have hu : u ∉ tsupport (fun v : X ↦ f (elementaryCover v a b)) :=
      fun h ↦ hx (tsupport_comp_subset_preimage f hcq h)
    have h0 (j : ℕ) : iteratedFDeriv ℝ j (fun v : X ↦ f (elementaryCover v a b)) u = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hu (tsupport_iteratedFDeriv_subset j h))
    have hdirs (v : List X) : iteratedFDeriv ℝ v.length (fun x : X ↦ f (elementaryCover x a b)) u v.get = 0 := by
      rw [h0 v.length]
      rfl
    have hz : elementaryPartial f β γ u a b = 0 := hdirs _
    simp [P, hz]

section FixedQuotient
variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H]

/-- On any structural quotient to which a smooth function descends, its descent is smooth
at every order, even when the original finite-order witnesses use different kernels. -/
private theorem cutoff_bruhatSmooth_fixed_quotient {f : H → ℂ} (hf : IsBruhatSmooth f)
    (a : BruhatStructuralPair H) (e : ElementaryLCAPresentation a.quotient)
    {f₀ : a.quotient → ℂ} (h₀ : ∀ x : a.val.1, f₀ (QuotientGroup.mk x) = f x.val)
    (z : Fin e.latticeRank → ℤ) (t : e.finiteFactor) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun v ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCover v z t)))) := by
  apply contDiff_infty.mpr
  intro p
  obtain ⟨k, hk, _, hd⟩ := hf p
  let k₀ := OrderDual.ofDual a.val.2
  let b : BruhatStructuralPair H := ⟨(a.val.1, OrderDual.toDual (k₀ ⊓ k)), a.property.1, a.property.2.1,
    isBruhatGoodSubgroup_inf a.property.2.2.1 hk, inf_le_left.trans a.property.2.2.2⟩
  obtain ⟨g, hg, hgd⟩ := bruhatContDiff_descend_of_le hk hd b (show k₀ ⊓ k ≤ k from inf_le_right)
  let d := Classical.choice b.elementary
  let q : b.quotient →* a.quotient := QuotientGroup.map _ _ (MonoidHom.id a.val.1) (fun _ h ↦ h.1)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk.of_comp_iff.mp
    (show IsOpenQuotientMap (QuotientGroup.mk : a.val.1 → a.quotient) from QuotientGroup.isOpenQuotientMap_mk)
  let A := AddMonoidHom.toMultiplicative.symm
    (e.equiv.toMonoidHom.comp (q.comp d.equiv.symm.toMonoidHom))
  have hc : Continuous A := e.equiv.continuous.comp (hq.continuous.comp d.equiv.symm.continuous)
  have ho : IsOpenMap A := e.equiv.toHomeomorph.isOpenMap.comp
    (hq.isOpenMap.comp d.equiv.symm.toHomeomorph.isOpenMap)
  have hsur : Surjective A := e.equiv.surjective.comp (hq.surjective.comp d.equiv.symm.surjective)
  let F := fun v ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd v))
  apply cutoff_contDiff_of_comp_elementaryHom A hc ho hsur (f := F) _ z t
  intro z' t'
  have hdesc (v : b.quotient) : f₀ (q v) = g v := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
    exact (h₀ x).trans (hg x).symm
  have heq (v) : F (A v) = g (d.equiv.symm (Multiplicative.ofAdd v)) := by
    change f₀ (e.equiv.symm (e.equiv _)) = _
    rw [e.equiv.symm_apply_apply]
    exact hdesc _
  simp_rw [heq]
  exact hgd d z' t'
/-- Every smooth compactly supported function is the realization of an elementary Schwartz stage. -/
private theorem cutoff_compact_schwartz {f : H → ℂ} (hf : f ∈ bruhatCompactSupportSubmodule H) :
    f ∈ schwartzBruhatSubmodule H := by
  classical
  have h := (mem_bruhatSmoothSubmodule_iff f).mp hf.1
  obtain ⟨k, hk, _, hd⟩ := h 0
  have hkC : IsCompact (k : Set H) := (lcaDualAnnihilator_annihilator k hk.1) ▸
    isCompact_lcaDualAnnihilator (lcaAnnihilator k) hk.2.1
  obtain ⟨L, hL⟩ := exists_openCompactlyGeneratedSubgroup_contains (hf.2.union hkC)
  let a : BruhatStructuralPair H := ⟨(L.val, OrderDual.toDual k), L.property.1, L.property.2, hk,
    fun _ hx ↦ hL (Or.inr hx)⟩
  let e := Classical.choice a.elementary
  obtain ⟨f₀, h₀, _⟩ := hd a rfl
  let φ := fun y ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd y))
  let q : a.val.1 → ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor :=
    fun x ↦ (e.equiv (QuotientGroup.mk x)).toAdd
  have hq : Continuous q := continuous_toAdd.comp (e.equiv.continuous.comp QuotientGroup.continuous_mk)
  have hs : Surjective q := fun y ↦ (e.equiv.surjective.comp QuotientGroup.mk_surjective) (Multiplicative.ofAdd y)
  have he (x : a.val.1) : φ (q x) = f x.val := by
    change f₀ (e.equiv.symm (e.equiv _)) = _
    rw [e.equiv.symm_apply_apply, h₀]
  have hc : HasCompactSupport φ := by
    have hc' := (L.val.isClosed_of_isOpen L.property.1).isClosedEmbedding_subtypeVal.isCompact_preimage hf.2
    apply HasCompactSupport.intro (hc'.image hq)
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    exact (he x).trans (image_eq_zero_of_notMem_tsupport fun hx ↦ hy ⟨x, hx, rfl⟩)
  let s : SchwartzBruhatStage e := ⟨φ, cutoff_elementarySchwartz_of_compactSupport φ hc
    (cutoff_bruhatSmooth_fixed_quotient h a e h₀)⟩
  refine (mem_schwartzBruhatSubmodule_iff f).mpr ⟨a, e, s, funext fun x ↦ ?_⟩
  rw [schwartzBruhatStageRealization_apply]
  split_ifs with hx
  · exact he ⟨x, hx⟩
  · exact (image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hL (Or.inl ht))).symm
end FixedQuotient

end


/-- A quotient of a locally profinite group is nonarchimedean, and charts make
a locally Euclidean quotient locally connected. -/
private theorem cutoff_discrete_quotient {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (k : Subgroup G) (hk : IsBruhatGoodSubgroup k) : DiscreteTopology (G ⧸ k) := by
  let q := QuotientGroup.mk' k
  let : T1Space (G ⧸ k) := QuotientGroup.t1Space_iff.mpr hk.1
  let : T2Space (G ⧸ k) := inferInstance
  let : NonarchimedeanGroup (G ⧸ k) := ⟨fun U hU ↦ by
    have hq : Continuous q := QuotientGroup.continuous_mk
    have hpre : q ⁻¹' U ∈ 𝓝 (1 : G) := hq.continuousAt.preimage_mem_nhds
      (by simpa only [map_one] using hU)
    obtain ⟨H, _, hH⟩ := exists_compact_openSubgroup_sub_mem_nhds hpre
    refine ⟨⟨H.toSubgroup.map q, QuotientGroup.isOpenMap_coe (N := k) _ H.isOpen⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hH hx⟩
  obtain ⟨_, n, ⟨charts⟩⟩ := (isBruhatGoodSubgroup_iff_compact_locallyEuclidean k).mp hk
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (G ⧸ k) := charts
  let : LocallyConnectedSpace (G ⧸ k) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) (G ⧸ k)
  rw [discreteTopology_iff_isOpen_singleton_one, ← connectedComponent_eq_singleton]
  exact isOpen_connectedComponent


section
variable {A D : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [T2Space A] [LocallyCompactSpace A] [CommGroup D] [TopologicalSpace D]
  [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]

/-- A compact smooth test on a product with a totally disconnected factor has a
finite expansion in compact open cosets. Both projections of its support contain
the supports of the corresponding factors. -/
private theorem cutoff_rectangles (f : BruhatCompactSupport (A × D)) :
    ∃ (k : ℕ) (a : Fin k → BruhatCompactSupport A) (b : Fin k → D → ℂ),
      (∀ j, IsLocallyConstant (b j) ∧ HasCompactSupport (b j) ∧
        tsupport (a j).val ⊆ Prod.fst '' tsupport f.val ∧ tsupport (b j) ⊆ Prod.snd '' tsupport f.val) ∧
      ∀ x y, f.val (x,y) = ∑ j, (a j).val x * b j y := by
  classical
  let G := A × D
  let ins := ContinuousMonoidHom.inr A D
  obtain ⟨k,hk,hinv,-⟩ := (mem_bruhatSmoothSubmodule_iff _).mp f.property.1 0
  obtain ⟨K,hK⟩ := exists_openCompactlyGeneratedSubgroup_contains hk.isCompact
  let p : BruhatStructuralPair G := ⟨(K.val,OrderDual.toDual k),K.property.1,K.property.2,hk,hK⟩
  obtain ⟨l,hl,hle⟩ := exists_good_subgroup_image_in_kernel ins p
  let : DiscreteTopology (D ⧸ l) := cutoff_discrete_quotient l hl
  let q : D →* D ⧸ l := QuotientGroup.mk' l
  have hq : Continuous q := QuotientGroup.continuous_mk
  let cells := (q ∘ Prod.snd) '' Function.support f.val
  have hcells : cells.Finite := ((f.property.2.image (hq.comp continuous_snd)).finite_of_discrete).subset
    (Set.image_mono (subset_tsupport f.val))
  let J := hcells.toFinset
  have hrep (u : D ⧸ l) : q u.out = u := QuotientGroup.out_eq' _
  have he (x : A) {y z : D} (h : q y = q z) : f.val (x,y) = f.val (x,z) := by
    let w := z⁻¹ * y
    have hw : w ∈ l := (QuotientGroup.eq (s := l)).mp h.symm
    have h' := hinv ⟨ins w,hle ⟨w,hw,rfl⟩⟩ (x,z)
    change f.val (1*x,(z⁻¹*y)*z) = _ at h'
    simpa only [one_mul,mul_comm (z⁻¹*y) z,mul_inv_cancel_left] using h'
  let a (u : D ⧸ l) (x : A) := f.val (x,u.out)
  have hsa (u : D ⧸ l) : tsupport (a u) ⊆ Prod.fst '' tsupport f.val :=
    closure_minimal (fun x hx ↦ ⟨(x,u.out),subset_tsupport _ hx,rfl⟩) (f.property.2.image continuous_fst).isClosed
  have hA (u : D ⧸ l) : a u ∈ bruhatCompactSupportSubmodule A := by
    let F : SchwartzBruhat G := ⟨_,cutoff_compact_schwartz f.property⟩
    let t : SchwartzBruhat G := ⟨_,schwartzBruhat_translate_mem (1,u.out)⁻¹ F⟩
    let π := ContinuousMonoidHom.inl A D
    have ht : t.val ∘ π = a u := by
      funext x
      change f.val (((1,u.out)⁻¹)⁻¹ * (x,1)) = f.val (x,u.out)
      simp [Prod.mk_mul_mk]
    refine ⟨(mem_bruhatSmoothSubmodule_iff _).mpr (ht ▸ cutoff_smooth_pullback π (schwartzBruhat_isBruhatSmooth t)),?_⟩
    exact (f.property.2.image continuous_fst).of_isClosed_subset isClosed_closure (hsa u)
  let b (u : D ⧸ l) (y : D) : ℂ := if q y = u then 1 else 0
  have hsb (u : D ⧸ l) (hu : u ∈ J) : tsupport (b u) ⊆ Prod.snd '' tsupport f.val := by
    obtain ⟨⟨x,y⟩,hy,hyu⟩ := hcells.mem_toFinset.mp hu
    apply closure_minimal _ (f.property.2.image continuous_snd).isClosed
    intro z hz
    have hzu : q z = u := by by_contra h; exact hz (ite_eq_right h)
    exact ⟨(x,z),subset_tsupport _ (fun h ↦ hy ((he x (hyu.trans hzu.symm)).trans h)),rfl⟩
  let e := J.equivFin
  refine ⟨J.card,fun i ↦ ⟨a (e.symm i).val,hA _⟩,fun i ↦ b (e.symm i).val,fun i ↦ ?_,fun x y ↦ ?_⟩
  · let u := e.symm i
    exact ⟨(IsLocallyConstant.of_discrete (fun z ↦ if z = u.val then (1:ℂ) else 0)).comp_continuous hq,
      (f.property.2.image continuous_snd).of_isClosed_subset isClosed_closure (hsb _ u.property),hsa _,hsb _ u.property⟩
  · by_cases h : q y ∈ J
    · let u : J := ⟨q y,h⟩
      rw [Finset.sum_eq_single (e u)]
      · change f.val (x,y) = a (e.symm (e u)).val x * b (e.symm (e u)).val y
        rw [e.symm_apply_apply]
        exact (he x (hrep (q y)).symm).trans (by simp [b,u,a])
      · intro j _ hj
        have hn : q y ≠ (e.symm j).val := fun hh ↦ hj (by
          exact (e.apply_symm_apply j).symm.trans (congrArg e (Subtype.ext hh.symm : e.symm j = u)))
        change _ * b (e.symm j).val y = 0
        rw [show b (e.symm j).val y = 0 from ite_eq_right hn,mul_zero]
      · simp
    · have hz : f.val (x,y) = 0 := by
        by_contra hn
        exact h (hcells.mem_toFinset.mpr ⟨(x,y),hn,rfl⟩)
      rw [hz, Finset.sum_eq_zero]
      intro j _
      change _ * b (e.symm j).val y = 0
      rw [show b (e.symm j).val y = 0 from ite_eq_right (fun (he : q y = (e.symm j).val) ↦ h (he.symm ▸ (e.symm j).property)),mul_zero]
end

/-- A compactly supported function has compact zero extension along a continuous
injection. Its entire topological support stays in the image of the old support. -/
private theorem cutoff_extension_support {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {j : X → Y} (hj : Continuous j) {f : X → ℂ} (hc : HasCompactSupport f)
    {g : Y → ℂ} (he : ∀ x, g (j x) = f x) (hz : ∀ y ∉ range j, g y = 0) :
    tsupport g ⊆ j '' tsupport f := by
  apply closure_minimal _ (hc.image hj).isClosed
  intro y hy
  by_cases hr : y ∈ range j
  · obtain ⟨x,rfl⟩ := hr
    exact ⟨x,subset_tsupport _ (fun h ↦ hy ((he x).trans h)),rfl⟩
  · exact (hy (hz y hr)).elim

/-- Compact locally constant functions extend by zero over an open embedding. -/
private theorem cutoff_extend_lc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {j : X → Y} (hj : IsOpenEmbedding j) {f : X → ℂ}
    (hl : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ g : Y → ℂ, IsLocallyConstant g ∧ HasCompactSupport g ∧
      (∀ x, g (j x) = f x) ∧ ∀ y ∉ range j, g y = 0 := by
  let g := Function.extend j f (fun _ ↦ 0)
  have he (x) : g (j x) = f x := hj.injective.extend_apply _ _ _
  have hz (y) (hy : y ∉ range j) : g y = 0 := Function.extend_apply' _ _ _ hy
  have hs := cutoff_extension_support hj.continuous hc he hz
  have hK := hc.image hj.continuous
  refine ⟨g,?_,hK.of_isClosed_subset isClosed_closure hs,he,hz⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  by_cases h : y ∈ range j
  · obtain ⟨x,rfl⟩ := h
    refine ⟨j '' {z | f z = f x},hj.isOpenMap _ (hl.isOpen_fiber _),⟨x,rfl,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (he z).trans (hz.trans (he x).symm)
  · refine ⟨(j '' tsupport f)ᶜ,hK.isClosed.isOpen_compl,fun ⟨x,_,hx⟩ ↦ h ⟨x,hx⟩,fun z hzs ↦ ?_⟩
    exact (image_eq_zero_of_notMem_tsupport (fun h ↦ hzs (hs h))).trans (hz _ h).symm

/-- Separate Bruhat-smooth factors give a smooth finite sum on a product. -/
private theorem cutoff_smooth_sum {A D : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [CommGroup D] [TopologicalSpace D]
    [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D] {k : ℕ}
    (a : Fin k → A → ℂ) (b : Fin k → D → ℂ) (ha : ∀ j, IsBruhatSmooth (a j))
    (hb : ∀ j, IsBruhatSmooth (b j)) :
    (fun x : A × D ↦ ∑ j, a j x.1 * b j x.2) ∈ bruhatSmoothSubmodule := by
  let f (j : Fin k) (x : A × D) := a j x.1 * b j x.2
  have h (j : Fin k) : f j ∈ bruhatSmoothSubmodule := (mem_bruhatSmoothSubmodule_iff _).mpr
    fun p ↦ cutoff_smooth_mul (cutoff_smooth_pullback (ContinuousMonoidHom.fst A D) (ha j) p)
      (cutoff_smooth_pullback (ContinuousMonoidHom.snd A D) (hb j) p)
  have he : (∑ j, f j) = (fun x : A × D ↦ ∑ j, a j x.1 * b j x.2) := funext fun x ↦ Finset.sum_apply x _ f
  exact he ▸ (bruhatSmoothSubmodule (G := A × D)).sum_mem (t := Finset.univ) (fun j _ ↦ h j)

section
variable {A D A' D' : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [T2Space A] [LocallyCompactSpace A] [CommGroup D] [TopologicalSpace D]
  [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
  [CommGroup A'] [TopologicalSpace A'] [IsTopologicalGroup A'] [T2Space A'] [LocallyCompactSpace A']
  [CommGroup D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [T2Space D'] [LocallyCompactSpace D']
  [TotallyDisconnectedSpace D']

/-- Extension and restriction of compact tests on the two products reduce to the
archimedean chart. On the totally disconnected factors use compact open cosets. -/
private theorem cutoff_product_coordinates {v : A → A'} {w : D → D'}
    (hv : IsOpenEmbedding v) (hw : IsOpenEmbedding w)
    (extA : ∀ a : BruhatCompactSupport A, ∃ a' : BruhatCompactSupport A',
      (∀ x, a'.val (v x) = a.val x) ∧ ∀ x ∉ range v, a'.val x = 0)
    (resA : ∀ a : BruhatCompactSupport A', tsupport a.val ⊆ range v →
      IsBruhatSmooth (a.val ∘ v))
    (f : A × D → ℂ) (g : A' × D' → ℂ) (hc : HasCompactSupport f)
    (he : ∀ x, g (Prod.map v w x) = f x) (hz : ∀ x ∉ range (Prod.map v w), g x = 0) :
    f ∈ bruhatCompactSupportSubmodule (A × D) ↔ g ∈ bruhatCompactSupportSubmodule (A' × D') := by
  let j := Prod.map v w
  have hj := hv.prodMap hw
  have hs := cutoff_extension_support hj.continuous hc he hz
  have hgc := (hc.image hj.continuous).of_isClosed_subset isClosed_closure hs
  constructor
  · intro hf
    obtain ⟨k,a,b,hab,habf⟩ := cutoff_rectangles (⟨f,hf⟩ : BruhatCompactSupport (A × D))
    choose α hα zα using fun i ↦ extA (a i)
    choose δ hδ hcδ heδ zδ using fun i ↦ cutoff_extend_lc hw (hab i).1 (hab i).2.1
    have h (x : A' × D') : g x = ∑ i, (α i).val x.1 * δ i x.2 := by
      by_cases hx : x ∈ range j
      · obtain ⟨⟨s,t⟩,rfl⟩ := hx
        exact (he (s,t)).trans ((habf _ _).trans (Finset.sum_congr rfl (fun i _ ↦
          congrArg₂ (·*·) (hα i s).symm (heδ i t).symm)))
      · rw [hz x hx,Finset.sum_eq_zero]
        intro i _
        rw [Set.range_prodMap] at hx
        by_cases h₁ : x.1 ∈ range v
        · rw [zδ i _ (fun h₂ ↦ hx ⟨h₁,h₂⟩),mul_zero]
        · rw [zα i _ h₁,zero_mul]
    refine ⟨?_,hgc⟩
    rw [funext h]
    exact cutoff_smooth_sum _ _ (fun i ↦ (mem_bruhatSmoothSubmodule_iff _).mp (α i).property.1)
      (fun i ↦ isBruhatSmooth_of_isLocallyConstant_of_hasCompactSupport (hδ i) (hcδ i))
  · intro hg
    obtain ⟨k,a,b,hab,habg⟩ := cutoff_rectangles (⟨g,hg⟩ : BruhatCompactSupport (A' × D'))
    have hR (x) (hx : x ∈ tsupport g) : x ∈ range v ×ˢ range w := by
      rw [← Set.range_prodMap]
      obtain ⟨z,_,hz⟩ := hs hx
      exact ⟨z,hz⟩
    have ha (i) : tsupport (a i).val ⊆ range v := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := (hab i).2.2.1 hx
      exact (hR z hz).1
    have hb (i) : tsupport (b i) ⊆ range w := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := (hab i).2.2.2 hx
      exact (hR z hz).2
    have hbc (i) : HasCompactSupport (b i ∘ w) :=
      HasCompactSupport.intro ((hw.isInducing.isCompact_preimage_iff (hb i)).mpr (hab i).2.1)
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := b i) hx)
    refine ⟨?_,hc⟩
    have h (x : A × D) : f x = ∑ i, ((a i).val ∘ v) x.1 * (b i ∘ w) x.2 :=
      (he x).symm.trans (habg _ _)
    rw [funext h]
    exact cutoff_smooth_sum _ _ (fun i ↦ resA (a i) (ha i))
      (fun i ↦ isBruhatSmooth_of_isLocallyConstant_of_hasCompactSupport
        ((hab i).1.comp_continuous hw.continuous) (hbc i))
end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "ArchU" => ((ι → ℝˣ) × (κ → ℂˣ))

private def cutoff_norm_weight {R : Type*} [NormedField R] (d : ℕ) (a : ℝ) :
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

private theorem cutoff_norm_weight_apply {R : Type*} [NormedField R]
    (d : ℕ) (a : ℝ) (u : Rˣ) :
    ((cutoff_norm_weight d a u).val : ℝ) = (‖u.val‖ ^ d) ^ a := by
  change (((‖u.val‖₊ ^ d) ^ a : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_rpow, NNReal.coe_pow]
  rfl

private def cutoff_arch_weight (a : (ι → ℝ) × (κ → ℝ)) : ArchU →ₜ* ℝ≥0ˣ :=
  { toFun := fun u ↦ (∏ i, cutoff_norm_weight 1 (a.1 i) (u.1 i)) *
      ∏ j, cutoff_norm_weight 2 (a.2 j) (u.2 j)
    map_one' := by simp
    map_mul' := fun x y ↦ by
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
      ac_rfl
    continuous_toFun :=
      (continuous_finsetProd _ fun i _ ↦
        (cutoff_norm_weight 1 (a.1 i)).continuous.comp ((continuous_apply i).comp continuous_fst)).mul
        (continuous_finsetProd _ fun j _ ↦
          (cutoff_norm_weight 2 (a.2 j)).continuous.comp ((continuous_apply j).comp continuous_snd)) }

private theorem cutoff_arch_weight_apply (a : (ι → ℝ) × (κ → ℝ)) (u : ArchU) :
    ((cutoff_arch_weight a u).val : ℝ) =
      (∏ i, ‖(u.1 i).val‖ ^ a.1 i) * ∏ j, (‖(u.2 j).val‖ ^ (2 : ℕ)) ^ a.2 j := by
  change (((∏ i, cutoff_norm_weight 1 (a.1 i) (u.1 i)) *
    ∏ j, cutoff_norm_weight 2 (a.2 j) (u.2 j)).val : ℝ) = _
  simp only [Units.val_mul, NNReal.coe_mul, Units.coe_prod, NNReal.coe_prod,
    cutoff_norm_weight_apply, pow_one]


end

local notation "CutReal" => {w : InfinitePlace F // w.IsReal}
local notation "CutComplex" => {w : InfinitePlace F // w.IsComplex}
local notation "CutArch" => ((CutReal → ℝˣ) × (CutComplex → ℂˣ))
local notation "CutAdd" => Multiplicative (InfiniteAdeleRing F)
local notation "cutVal" => (fun u : CutArch ↦ (fun i ↦ (u.1 i).val,fun j ↦ (u.2 j).val))
local notation "cutRad" => InfiniteAdeleRing.ringEquiv_mixedSpace F
local notation "cutIncl" => (fun u : CutArch ↦ Multiplicative.ofAdd ((cutRad).symm (cutVal u)))

private local instance cutoffArchAddT2 : T2Space CutAdd := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
private local instance cutoffArchAddLC : LocallyCompactSpace CutAdd := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F))
private local instance cutoffRealUnitsLC : LocallyCompactSpace ℝˣ := Units.isOpenEmbedding_val.locallyCompactSpace
private local instance cutoffComplexUnitsLC : LocallyCompactSpace ℂˣ := Units.isOpenEmbedding_val.locallyCompactSpace

private theorem cutoff_arch_incl : IsOpenEmbedding (cutIncl : CutArch → CutAdd) := by
  let v := (IsOpenEmbedding.piMap (fun _ : CutReal ↦ Units.isOpenEmbedding_val (R := ℝ))).prodMap
    (IsOpenEmbedding.piMap (fun _ : CutComplex ↦ Units.isOpenEmbedding_val (R := ℂ)))
  exact (infiniteAdeleHomeomorphMixedSpace F).symm.isOpenEmbedding.comp v

private theorem cutoff_meets_wall (x : mixedEmbedding.mixedSpace F) :
    x ∉ range cutVal ↔ (∃ i, x.1 i = 0) ∨ (∃ j, x.2 j = 0) := by
  constructor
  · intro h
    by_contra! hh
    exact h ⟨(fun i ↦ Units.mk0 _ (hh.1 i), fun j ↦ Units.mk0 _ (hh.2 j)),rfl⟩
  · rintro h ⟨u,rfl⟩
    rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact (u.1 i).ne_zero hi
    · exact (u.2 j).ne_zero hj

/-- Compact support permits every archimedean norm weight. The inverse of flat
Schwartz restriction then supplies the zero extension in additive coordinates. -/
private theorem cutoff_arch_extend (a : BruhatCompactSupport CutArch) :
    ∃ a' : BruhatCompactSupport CutAdd, (∀ u, a'.val (cutIncl u) = a.val u) ∧
      ∀ x ∉ range cutIncl, a'.val x = 0 := by
  let incl : ℝ≥0ˣ →ₜ* ℂ :=
    ⟨Complex.ofRealHom.toMonoidHom.comp (NNReal.toRealHom.toMonoidHom.comp (Units.coeHom ℝ≥0)),
      Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp Units.continuous_val)⟩
  have hw : a.val ∈ archimedeanWeightedSchwartzSubmodule (ι := CutReal) (κ := CutComplex) univ := by
    apply (Submodule.mem_iInf _).mpr
    intro e
    let w := cutoff_arch_weight (fun i ↦ (e.1 i).val,fun j ↦ (e.2 j).val)
    let χ := incl.comp w
    let t (x : CutArch) := χ x * a.val x
    have ht : t ∈ schwartzBruhatSubmodule CutArch := cutoff_compact_schwartz
      ⟨(mem_bruhatSmoothSubmodule_iff _).mpr (fun p ↦ cutoff_smooth_mul
        ((mem_bruhatSmoothSubmodule_iff _).mp (quasiCharacter_mem_bruhatSmooth χ) p)
        ((mem_bruhatSmoothSubmodule_iff _).mp a.property.1 p)),a.property.2.mul_left⟩
    apply Submodule.mem_comap.mpr
    convert ht using 1
    funext x
    change _ = ((((w x).val : ℝ) : ℂ) * a.val x)
    rw [show ((w x).val : ℝ) = _ from cutoff_arch_weight_apply _ x,Complex.ofReal_mul]
    rfl
  let W : ArchimedeanWeightedSchwartz (ι := CutReal) (κ := CutComplex) univ := ⟨a.val,hw⟩
  obtain ⟨E,hE⟩ := archimedeanFlatSchwartz_restrict_equiv (ι := CutReal) (κ := CutComplex)
  let s := E.symm W
  let g (x : CutAdd) := s.val (cutRad x.toAdd)
  have h (u : CutArch) : g (cutIncl u) = a.val u := by
    change s.val (cutRad ((cutRad).symm (cutVal u))) = _
    rw [RingEquiv.apply_symm_apply,← hE,show E s = W from E.apply_symm_apply W]
  have hz (x : CutAdd) (hx : x ∉ range cutIncl) : g x = 0 := by
    have hwall := (cutoff_meets_wall (cutRad x.toAdd)).mp (fun ⟨u,hu⟩ ↦
      hx ⟨u,(congrArg (cutRad).symm hu).trans ((cutRad).symm_apply_apply _)⟩)
    have hs := s.property
    simp only [archimedeanFlatSchwartz, Submodule.mem_iInf, LinearMap.mem_ker, IsLinearMap.mk'_apply] at hs
    simpa only [iteratedFDeriv_zero_apply] using hs ⟨_,hwall⟩ 0 (fun j ↦ Fin.elim0 j)
  have hg : g ∈ schwartzBruhatSubmodule CutAdd :=
    (mem_archimedeanSchwartzBruhat_iff (fun x ↦ s.val (cutRad x))).mpr ⟨s.val,fun _ ↦ rfl⟩
  have hv := cutoff_arch_incl (F := F)
  exact ⟨⟨g,(mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth ⟨g,hg⟩),
    (a.property.2.image hv.continuous).of_isClosed_subset isClosed_closure
      (cutoff_extension_support hv.continuous a.property.2 h hz)⟩,h,hz⟩

/-- A compact additive test supported in the archimedean units is flat on all
coordinate planes. Its zero-weight restriction is therefore Bruhat smooth. -/
private theorem cutoff_arch_restrict (a : BruhatCompactSupport CutAdd) (ha : tsupport a.val ⊆ range cutIncl) :
    IsBruhatSmooth (a.val ∘ cutIncl) := by
  obtain ⟨s,hs⟩ := (mem_archimedeanSchwartzBruhat_iff (fun x ↦ a.val (Multiplicative.ofAdd x))).mp
    (cutoff_compact_schwartz a.property)
  let m := (infiniteAdeleHomeomorphMixedSpace F).symm
  have hsm (x) : s x = a.val (Multiplicative.ofAdd (m x)) :=
    (congrArg s ((cutRad).apply_symm_apply x).symm).trans (hs _)
  have hflat : s ∈ archimedeanFlatSchwartz := by
    apply mem_archimedeanFlatSchwartz_of_tsupport
    rw [Set.disjoint_left]
    intro x hx hw
    have hxs : m x ∈ tsupport a.val := by
      have hh : (s : mixedEmbedding.mixedSpace F → ℂ) = a.val ∘ m := funext hsm
      rw [hh] at hx
      exact (tsupport_comp_subset_preimage _ m.continuous) hx
    obtain ⟨u,hu⟩ := ha hxs
    exact (cutoff_meets_wall x).mpr hw ⟨u,(cutRad).symm.injective hu⟩
  obtain ⟨R,hR⟩ := archimedeanFlatSchwartz_restrict_to_weighted (ι := CutReal) (κ := CutComplex)
  let e := ((fun _ : CutReal ↦ (⟨0,mem_univ _⟩ : (univ : Set ℝ))),
    (fun _ : CutComplex ↦ (⟨0,mem_univ _⟩ : (univ : Set ℝ))))
  let t := archimedeanSchwartzTwist univ e (R ⟨s,hflat⟩)
  have ht (u : CutArch) : t u = (a.val ∘ cutIncl) u := by
    rw [show t u = _ from archimedeanSchwartzTwist_apply _ _ _ _,hR]
    simpa only [e,Real.rpow_zero,Finset.prod_const_one,Complex.ofReal_one,one_mul,Function.comp_apply,m,infiniteAdeleHomeomorphMixedSpace_symm_apply] using hsm (cutVal u)
  exact (funext ht) ▸ schwartzBruhat_isBruhatSmooth t

local notation "CutFin" => ((v : S) → (v.val.adicCompletion F)ˣ)
local notation "CutFinAdd" => Multiplicative (FinitePlaceProduct F S)
local notation "cutFIncl" => (fun y : CutFin ↦ Multiplicative.ofAdd (fun v ↦ (y v).val))

/-- The product of two continuous multiplicative equivalences. -/
private def cutoff_pair_equiv {X Y U V : Type*} [Monoid X] [Monoid Y] [Monoid U] [Monoid V]
      [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace V]
      (a : X ≃ₜ* Y) (b : U ≃ₜ* V) : (X × U) ≃ₜ* (Y × V) :=
    ContinuousMulEquiv.mk' (a.toHomeomorph.prodCongr b.toHomeomorph) (fun x y ↦ Prod.ext (map_mul a x.1 y.1) (map_mul b x.2 y.2))

/-- Mixed archimedean coordinates and finite unit coordinates, compatible with
the inclusion of ideles in the additive ring. -/
private theorem cutoff_product_charts :
    ∃ (e : Gₛ ≃ₜ* (CutArch × CutFin)) (d : Multiplicative (SAdeleRing F S) ≃ₜ* (CutAdd × CutFinAdd)),
      ∀ g : Gₛ, d (Multiplicative.ofAdd g.val) = Prod.map cutIncl cutFIncl (e g) := by
  let m : (InfiniteAdeleRing F)ˣ ≃ₜ* (mixedEmbedding.mixedSpace F)ˣ :=
    { Units.mapEquiv (cutRad).toMulEquiv with
      continuous_toFun := (continuous_infiniteAdeleRingEquivMixedSpace F).units_map (cutRad).toMonoidHom
      continuous_invFun := (continuous_infiniteAdeleRingEquivMixedSpace_symm F).units_map (cutRad).symm.toMonoidHom }
  let a := (m.trans (ContinuousMulEquiv.prodUnits _ _)).trans (cutoff_pair_equiv (ContinuousMulEquiv.piUnits (M := fun _ : CutReal ↦ ℝ))
    (ContinuousMulEquiv.piUnits (M := fun _ : CutComplex ↦ ℂ)))
  let e := (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) (FinitePlaceProduct F S)).trans (cutoff_pair_equiv a (ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)))
  let d : Multiplicative (SAdeleRing F S) ≃ₜ* (CutAdd × CutFinAdd) :=
    ⟨MulEquiv.prodMultiplicative _ _,continuous_id,continuous_id⟩
  exact ⟨e,d,fun g ↦ Prod.ext ((cutRad).symm_apply_apply g.val.1).symm rfl⟩

private theorem cutoff_compact_pullback {A B : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      [T2Space A] [LocallyCompactSpace A] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
      [T2Space B] [LocallyCompactSpace B] (d : A ≃ₜ* B) (g : A → ℂ)
      (hg : g ∈ bruhatCompactSupportSubmodule A) : g ∘ d.symm ∈ bruhatCompactSupportSubmodule B :=
    ⟨(mem_bruhatSmoothSubmodule_iff _).mpr (cutoff_smooth_pullback (d.symm : B →ₜ* A)
      ((mem_bruhatSmoothSubmodule_iff _).mp hg.1)),hg.2.comp_homeomorph d.symm.toHomeomorph⟩

/-- Changing group coordinates preserves compact support and Bruhat smoothness. -/
private theorem cutoff_compact_congr {X Y : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [LocallyCompactSpace Y] (e : X ≃ₜ* Y) (f : X → ℂ) :
    f ∘ e.symm ∈ bruhatCompactSupportSubmodule Y ↔ f ∈ bruhatCompactSupportSubmodule X := by
  refine ⟨fun h ↦ ?_,cutoff_compact_pullback e f⟩
  have ht : (f ∘ e.symm) ∘ e.symm.symm = f := funext fun x ↦ congrArg f (e.symm_apply_apply x)
  exact ht ▸ cutoff_compact_pullback e.symm _ h

/-- Compact smooth idelic tests are exactly the restrictions of their additive
Schwartz–Bruhat zero extensions. -/
private theorem cutoff_test_coordinates (h : Gₛ → ℂ) (hc : HasCompactSupport h) :
    h ∈ bruhatCompactSupportSubmodule Gₛ ↔
      ∃ f : Eₛ, (∀ g : Gₛ, f (Multiplicative.ofAdd g.val) = h g) ∧
        ∀ x : SAdeleRing F S, ¬IsUnit x → f (Multiplicative.ofAdd x) = 0 := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : S) : LocallyCompactSpace (v.val.adicCompletion F)ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  let (v : S) : TotallyDisconnectedSpace (v.val.adicCompletion F)ˣ :=
    ⟨isTotallyDisconnected_of_image (f := Units.val) Units.continuous_val.continuousOn
      (fun _ _ h ↦ Units.ext h) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let : T2Space CutFinAdd := inferInstanceAs (T2Space ((v : S) → v.val.adicCompletion F))
  let : LocallyCompactSpace CutFinAdd := inferInstanceAs (LocallyCompactSpace ((v : S) → v.val.adicCompletion F))
  let : TotallyDisconnectedSpace CutFinAdd := inferInstanceAs (TotallyDisconnectedSpace ((v : S) → v.val.adicCompletion F))
  let X := Multiplicative (SAdeleRing F S)
  let : LocallyCompactSpace X := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FinitePlaceProduct F S))
  let : T2Space X := inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  let inc (g : Gₛ) : X := Multiplicative.ofAdd g.val
  have hinj : Injective inc := fun _ _ h ↦ Units.ext h
  let f := Function.extend inc h (fun _ ↦ 0)
  have he (g) : f (inc g) = h g := hinj.extend_apply _ _ _
  have hz (x) (hx : x ∉ range inc) : f x = 0 := Function.extend_apply' _ _ _ hx
  obtain ⟨e,d,hd⟩ := cutoff_product_charts (F := F) (S := S)
  let j := Prod.map cutIncl cutFIncl
  have hp (u : CutArch × CutFin) : d (inc (e.symm u)) = j u := (hd _).trans (congrArg j (e.apply_symm_apply u))
  have hw : IsOpenEmbedding (cutFIncl : CutFin → CutFinAdd) :=
    IsOpenEmbedding.piMap (fun v : S ↦ Units.isOpenEmbedding_val (R := v.val.adicCompletion F))
  have hh := cutoff_product_coordinates (cutoff_arch_incl (F := F)) hw cutoff_arch_extend cutoff_arch_restrict
    (h ∘ e.symm) (f ∘ d.symm) (hc.comp_homeomorph e.symm.toHomeomorph)
    (fun u ↦ (congrArg (f ∘ d.symm) (hp u).symm).trans (by
      change f (d.symm (d _)) = h (e.symm u)
      rw [d.symm_apply_apply,he])) (fun x hx ↦ hz _ fun ⟨g,hg⟩ ↦ hx ⟨e g,(hd g).symm.trans
      ((congrArg d hg).trans (d.apply_symm_apply x))⟩)
  have hiff := (cutoff_compact_congr e h).symm.trans (hh.trans (cutoff_compact_congr d f))
  constructor
  · intro H
    exact ⟨⟨f,cutoff_compact_schwartz (hiff.mp H)⟩,he,fun x hx ↦ hz _ (fun ⟨g,hg⟩ ↦ hx ⟨g,hg⟩)⟩
  · rintro ⟨g,hg,hz'⟩
    have hv (x : X) : g x = f x := by
      by_cases h : x ∈ range inc
      · obtain ⟨u,rfl⟩ := h
        exact (hg u).trans (he u).symm
      · exact (hz' x.toAdd (fun ⟨u,hu⟩ ↦ h ⟨u,hu⟩)).trans (hz _ h).symm
    have H : HasCompactSupport f := (hc.image (show Continuous inc from continuous_ofAdd.comp (show Continuous (Units.val : Gₛ → SAdeleRing F S) from Units.continuous_val))).of_isClosed_subset
      isClosed_closure (cutoff_extension_support (show Continuous inc from continuous_ofAdd.comp (show Continuous (Units.val : Gₛ → SAdeleRing F S) from Units.continuous_val)) hc he hz)
    exact hiff.mpr ⟨(mem_bruhatSmoothSubmodule_iff _).mpr ((funext hv) ▸ schwartzBruhat_isBruhatSmooth g),H⟩

end

/-- Values on units and on their complement determine an additive test. -/
private theorem cutoff_ext (f h : Eₛ)
    (hu : ∀ g : Gₛ, f (Multiplicative.ofAdd g.val) = h (Multiplicative.ofAdd g.val))
    (hz : ∀ x : SAdeleRing F S, ¬IsUnit x → f (Multiplicative.ofAdd x) = h (Multiplicative.ofAdd x)) : f = h := by
  apply Subtype.ext
  funext x
  by_cases hx : IsUnit x.toAdd
  · obtain ⟨g,hg⟩ := hx
    exact congrArg (fun x ↦ f (Multiplicative.ofAdd x)) hg.symm |>.trans ((hu g).trans (congrArg (fun x ↦ h (Multiplicative.ofAdd x)) hg))
  · exact hz _ hx

private theorem cutoff_zero_extension :
    ∃ i : Testₛ →ₗ[ℂ] Eₛ, (∀ h (g : Gₛ), i h (Multiplicative.ofAdd g.val) = h.val g) ∧
      ∀ h (x : SAdeleRing F S), ¬IsUnit x → i h (Multiplicative.ofAdd x) = 0 := by
  choose e he hz using fun h : Testₛ ↦ (cutoff_test_coordinates h.val h.property.2).mp h.property
  refine ⟨⟨⟨e,fun h k ↦ cutoff_ext _ _ (fun g ↦ ?_) (fun x hx ↦ ?_)⟩,
      fun c h ↦ cutoff_ext _ _ (fun g ↦ ?_) (fun x hx ↦ ?_)⟩,he,hz⟩
  · exact (he (h+k) g).trans (congrArg₂ (·+·) (he h g).symm (he k g).symm)
  · change _ = e h _ + e k _
    rw [hz _ _ hx, hz _ _ hx, hz _ _ hx, add_zero]
  · exact (he (c • h) g).trans (congrArg (c • ·) (he h g).symm)
  · change _ = c • e h _
    rw [hz _ _ hx, hz _ _ hx, smul_zero]

/-- For a fixed compact localizer, multiplying the theta series and extending by zero
is continuous in the original additive topology. Its point evaluations are the
continuous S-unit sums, and the additive test space is strict LF. -/
private theorem cutoff_correction_operator (i : Testₛ →ₗ[ℂ] Eₛ)
    (hi : ∀ h (g : Gₛ), i h (Multiplicative.ofAdd g.val) = h.val g)
    (hz : ∀ h (x : SAdeleRing F S), ¬IsUnit x → i h (Multiplicative.ofAdd x) = 0)
    (β : Testₛ) : ∃ c : Eₛ →ₗ[ℂ] Testₛ, Continuous (i ∘ c) ∧
      ∀ f g, (c f).val g = β.val g * sLocalAdelicTheta F S f g := by
  let c : Eₛ →ₗ[ℂ] Testₛ :=
    { toFun := fun f ↦ ⟨_,cutoff_localized_theta β f⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun x ↦ by simp only [map_add, ContinuousMap.add_apply, mul_add]; rfl)
      map_smul' := fun a f ↦ Subtype.ext (funext fun x ↦ by
        simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact mul_left_comm _ _ _) }
  refine ⟨c,?_,fun _ _ ↦ rfl⟩
  let ev := (schwartzBruhatSubmodule (Multiplicative (SAdeleRing F S))).subtype
  let e : Eₛ →L[ℂ] (Multiplicative (SAdeleRing F S) → ℂ) :=
    ⟨ev, continuous_pi fun x ↦ continuous_sAdeleSchwartz_eval x.toAdd⟩
  apply cutoff_continuous_by_eval (sAdeleSchwartz_strictLF F S) e Subtype.val_injective (i.comp c)
  apply continuous_pi
  intro x
  by_cases hx : IsUnit x.toAdd
  · obtain ⟨g,hg⟩ := hx
    exact ((sLocalAdelicTheta_continuous_eval g).const_mul (β.val g)).congr fun f ↦
      (hi (c f) g).symm.trans (congrArg (fun z ↦ i (c f) (Multiplicative.ofAdd z)) hg)
  · exact continuous_const.congr fun f ↦ (hz (c f) _ hx).symm

/-- The additive topological support stays inside the ideles on the same
compact norm band. The continuous product modulus vanishes at every nonunit. -/
private theorem cutoff_tsupport_band (b : Eₛ) (B : TopologicalSpace.Compacts ℝ≥0ˣ)
    (r : Finset (S → ℝ≥0)) (hb : cutoff_supported_in_band b B r) :
    ∀ x ∈ tsupport b.val, ∃ g : Gₛ, Multiplicative.ofAdd g.val = x ∧ sIdeleNorm F S g ∈ B := by
  let m (x : Multiplicative (SAdeleRing F S)) := (∏ v : S, ‖x.toAdd.2 v‖) * mixedEmbedding.norm (mixedR x.toAdd.1)
  have hm : Continuous m := by
    simp only [m, cutoff_mixed_norm]
    change Continuous (fun x : SAdeleRing F S ↦ (∏ v : S, ‖x.2 v‖) * ∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult)
    fun_prop
  let n (u : ℝ≥0ˣ) := (u.val : ℝ)
  have hn : Continuous n := NNReal.continuous_coe.comp Units.continuous_val
  have hj : Injective n := fun x y h ↦ Units.ext (NNReal.eq h)
  have hs : tsupport b.val ⊆ m ⁻¹' (n '' (B : Set ℝ≥0ˣ)) := by
    apply closure_minimal _ ((B.isCompact.image hn).isClosed.preimage hm)
    intro x hx
    obtain ⟨g,hg,hB,-⟩ := hb x.toAdd hx
    exact ⟨_,hB,(cutoff_modulus_unit g).symm.trans (congrArg (fun z ↦ m (Multiplicative.ofAdd z)) hg)⟩
  intro x hx
  obtain ⟨u,hu,he⟩ := hs hx
  have hx' : IsUnit x.toAdd := by
    by_contra h
    exact (NNReal.coe_pos.mpr (Units.zero_lt u)).ne' (he.trans (cutoff_modulus_nonunit x.toAdd h))
  obtain ⟨g,hg⟩ := hx'
  have hg' : n u = n (sIdeleNorm F S g) := he.trans
    ((congrArg (fun z ↦ m (Multiplicative.ofAdd z)) hg.symm).trans (cutoff_modulus_unit g))
  exact ⟨g,hg,hj hg' ▸ hu⟩

/-- A smooth box cutoff in the Archimedean radii. On an idele each factor
depends only on the logarithm of its local norm. Dilation translates the upper
cutoffs in these logarithms. On a fixed shell and norm band their sum is bounded
below, so the upper cutoffs also bound each logarithm below. -/
private theorem cutoff_arch_box :
    ∃ φ : Mixed → ℝ, ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
      φ =ᶠ[𝓝 0] 1 ∧ ∀ x, φ x ∈ Icc 0 1 := by
  classical
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ (x : Mixed) := ∏ w : InfinitePlace F, χ (mixedEmbedding.normAtPlace w x ^ 2)
  refine ⟨φ,contDiff_prod (fun w _ ↦ χ.contDiff.comp (cutoff_local_modSq_temperate w).1),?_,?_,?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Mixed) 2)
    intro x hx
    have hnorm : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    obtain ⟨w,_,hw⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      (fun w : InfinitePlace F ↦ mixedEmbedding.normAtPlace w x)
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace,hw] at hnorm
    refine Finset.prod_eq_zero (Finset.mem_univ w) (χ.zero_of_le_dist ?_)
    change 2 ≤ dist (mixedEmbedding.normAtPlace w x ^ 2) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · filter_upwards [Metric.ball_mem_nhds (0 : Mixed) one_pos] with x hx
    apply Finset.prod_eq_one
    intro w _
    have hle := Finset.le_sup' (s := Finset.univ) (fun v : InfinitePlace F ↦ mixedEmbedding.normAtPlace v x) (Finset.mem_univ w)
    rw [← mixedEmbedding.norm_eq_sup'_normAtPlace] at hle
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    apply χ.one_of_mem_closedBall
    change dist (mixedEmbedding.normAtPlace w x ^ 2) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (mixedEmbedding.normAtPlace_nonneg _ _) (hle.trans hx'.le)
  · intro x
    exact ⟨Finset.prod_nonneg fun w _ ↦ χ.nonneg,Finset.prod_le_one₀
      (fun w _ ↦ χ.nonneg) (fun w _ ↦ χ.le_one)⟩

/-- Applying the same dilated box on every template converges in the additive
Schwartz–Bruhat topology. A nonzero scale gives compact support, with the
pointwise multiplier between zero and one on every lattice translate. -/
private theorem cutoff_arch_truncations {k : ℕ} (M : Fin k → ArchTest →L[ℂ] Eₛ)
    (hM : cutoff_shellTemplates M) (a : Fin k → ArchTest) (b : Eₛ)
    (ha : b = ∑ j, M j (a j)) (B : TopologicalSpace.Compacts ℝ≥0ˣ) (r : Finset (S → ℝ≥0))
    (hbr : cutoff_supported_in_band b B r) :
    ∃ f : ℝ → Eₛ, Tendsto f (𝓝 0) (𝓝 b) ∧ ∀ s ≠ 0, HasCompactSupport (f s).val ∧
      ∃ μ : SAdeleRing F S → ℝ, (∀ x, μ x ∈ Icc 0 1) ∧
        ∀ x, f s (Multiplicative.ofAdd x) = μ x • b (Multiplicative.ofAdd x) := by
  classical
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : T2Space (Multiplicative (SAdeleRing F S)) := inferInstanceAs
    (T2Space (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  obtain ⟨φ,hφ,hc,h1,h01⟩ := cutoff_arch_box (F := F)
  let f (s : ℝ) := ∑ j, M j (SchwartzMap.smulLeftCLM ℂ (fun x ↦ φ (s • x)) (a j))
  refine ⟨f,ha ▸ tendsto_finsetSum _ (fun j _ ↦ ((M j).continuous.tendsto _).comp
    (SchwartzMap.tendsto_smulLeftCLM_comp_smul hφ hc h1 (a j))),?_⟩
  intro s hs
  let μ (x : SAdeleRing F S) := φ (s • mixedR x.1)
  have hcs := hc.comp_smul hs
  have htemp := hcs.hasTemperateGrowth (hφ.comp (contDiff_const_smul _))
  obtain ⟨t,_,_,_,ht⟩ := hM
  have he (x : SAdeleRing F S) : f s (Multiplicative.ofAdd x) = μ x • b (Multiplicative.ofAdd x) := by
    let ev : Eₛ →ₗ[ℂ] ℂ := (LinearMap.proj (Multiplicative.ofAdd x)).comp (schwartzBruhatSubmodule _).subtype
    change ev (f s) = μ x • ev b
    rw [ha,map_sum ev (fun j ↦ M j (a j)),Finset.smul_sum]
    refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    change M j _ (Multiplicative.ofAdd x) = μ x • M j (a j) (Multiplicative.ofAdd x)
    rw [ht,ht,SchwartzMap.smulLeftCLM_apply_apply htemp,smul_mul_assoc]
  refine ⟨?_,μ,fun x ↦ h01 _,he⟩
  let A := mixedR ⁻¹' tsupport (fun x : Mixed ↦ φ (s • x))
  have hA : IsCompact A := (infiniteAdeleHomeomorphMixedSpace F).isCompact_preimage.mpr hcs
  let D (v : S) := Metric.closedBall (0 : v.val.adicCompletion F) (r.sup (fun q ↦ q v) : ℝ≥0)
  have hcD := isCompact_univ_pi (fun v : S ↦ isCompact_closedBall (0 : v.val.adicCompletion F) (r.sup fun q ↦ q v : ℝ≥0))
  apply HasCompactSupport.intro (hA.prod hcD)
  intro x hx
  change f s (Multiplicative.ofAdd x) = 0
  rw [he x]
  by_contra hh
  have hμ : μ x ≠ 0 := fun h ↦ hh (by rw [h,zero_smul])
  have hb : b (Multiplicative.ofAdd x) ≠ 0 := fun h ↦ hh (by rw [h,smul_zero])
  obtain ⟨_,_,_,hr⟩ := hbr x hb
  refine hx ⟨subset_tsupport _ hμ,fun v _ ↦ ?_⟩
  change x.2 v ∈ D v
  simpa [D,Metric.mem_closedBall] using (show ‖x.2 v‖ ≤ (r.sup (fun q ↦ q v) : ℝ≥0) from
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun q ↦ q v) hr))

/-- On compact lifts the norms of the uncut orbit terms form a uniformly
summable majorant for the omitted terms of every box cutoff. Subtracting their
sum from the zero periodization identifies the periodization of the compact
test with the theta series of its additive error. -/
private theorem cutoff_periodized_tail (b f : Eₛ) (hb : b ∈ Kₛ(S))
    (μ : SAdeleRing F S → ℝ) (hμ : ∀ x, μ x ∈ Icc 0 1)
    (hf : ∀ x, f (Multiplicative.ofAdd x) = μ x • b (Multiplicative.ofAdd x))
    (h : Testₛ) (hh : ∀ g : Gₛ, h.val g = f (Multiplicative.ofAdd g.val))
    (K : Set Gₛ) (hK : IsCompact K) : ∀ g ∈ K,
      sLocalAdelicTheta F S (f-b) g = (sIdeleTestPeriodization F S h).val (classₛ g) := by
  let z (γ : Γₛ) (g : Gₛ) := (sUnitEmbedding F S γ * g).val
  let term (a : Eₛ) (γ : Γₛ) (g : Gₛ) := a (Multiplicative.ofAdd (z γ g))
  have hdom : SummableUniformlyOn (fun γ g ↦ ‖term b γ g‖) K :=
    sLocalAdelicTheta_summableUniformlyOn_norm F S b K hK
  have hle (γ : Γₛ) (g : Gₛ) : ‖term (f-b) γ g‖ ≤ ‖term b γ g‖ := by
    change ‖f _ - b _‖ ≤ _
    rw [hf,show μ (z γ g) • b _ - b _ = (μ (z γ g)-1) • b (Multiplicative.ofAdd (z γ g)) by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hμ _).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hμ (z γ g)).1])
  intro g hg
  have hsum : Summable (fun γ ↦ term (f-b) γ g) :=
    (hdom.summable hg).of_norm_bounded (fun γ ↦ hle γ g)
  have hzero : HasSum (fun γ ↦ term b γ g) 0 := by
    have he := (sLocalAdelicTheta_hasSumUniformlyOn F S b K hK).hasSum hg
    rw [← show sLocalAdelicTheta F S b g = (0 : ℂ) from DFunLike.congr_fun (LinearMap.mem_ker.mp hb) g]
    exact he
  have he (γ : Γₛ) : h.val (sUnitEmbedding F S γ * g) = term (f-b) γ g + term b γ g :=
    (hh _).trans (sub_add_cancel _ _).symm
  have hP := (sIdeleTestPeriodization_hasSum F S h g).unique
    ((hsum.hasSum.add hzero).congr_fun he)
  exact (sLocalAdelicTheta_apply F S (f-b) g).trans ((add_zero _).symm.trans hP.symm)

/-- Paper: Theorem 6.2.1.2, pp. 288–289. On the fixed norm band, cut off the
logarithms of the Archimedean radii on all templates at the same scale. The
localized periodization of the error tends to zero in the original topology.
The weighted theta theorem supplies the estimates for invariant derivatives. -/
private theorem cutoff_arch_logs (i : Testₛ →ₗ[ℂ] Eₛ)
    (hi : ∀ h (g : Gₛ), i h (Multiplicative.ofAdd g.val) = h.val g)
    (hz : ∀ h (x : SAdeleRing F S), ¬IsUnit x → i h (Multiplicative.ofAdd x) = 0)
    {k : ℕ} (M : Fin k → ArchTest →L[ℂ] Eₛ) (hM : cutoff_shellTemplates M)
    (a : Fin k → ArchTest) (b : Eₛ) (ha : b = ∑ j, M j (a j)) (hb : b ∈ Kₛ(S))
    (B : TopologicalSpace.Compacts ℝ≥0ˣ) (r : Finset (S → ℝ≥0)) (hbr : cutoff_supported_in_band b B r)
    (β : Testₛ) (T : StrongDual ℂ Eₛ) (ε : ℝ) (hε : 0 < ε) : ∃ h c : Testₛ,
      Function.support h.val ⊆ sIdeleNorm F S ⁻¹' (B : Set ℝ≥0ˣ) ∧
      (∀ g, c.val g = β.val g * (sIdeleTestPeriodization F S h).val (classₛ g)) ∧
      ‖T (b - i h)‖ < ε ∧ ‖T (i c)‖ < ε := by
  obtain ⟨c,hc,he⟩ := cutoff_correction_operator i hi hz β
  obtain ⟨f,hlim,hf⟩ := cutoff_arch_truncations M hM a b ha B r hbr
  have h₁ : ∀ᶠ y : Eₛ in 𝓝 b, ‖T (b-y)‖ < ε := by
    apply ((T.continuous.comp (continuous_const.sub continuous_id)).norm.continuousAt.tendsto).eventually_lt_const
    change ‖T (b-b)‖ < ε
    simpa only [sub_self, map_zero, norm_zero] using hε
  have h₂ : ∀ᶠ y : Eₛ in 𝓝 b, ‖T (i (c (y-b)))‖ < ε := by
    apply ((T.continuous.comp (hc.comp (continuous_id.sub continuous_const))).norm.continuousAt.tendsto).eventually_lt_const
    change ‖T (i (c (b-b)))‖ < ε
    simpa only [sub_self,map_zero,norm_zero] using hε
  have hs₀ : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,h₁s,h₂s⟩ := (hs₀.and ((hlim.mono_left nhdsWithin_le_nhds).eventually (h₁.and h₂))).exists
  obtain ⟨hf,μ,hμ,hval⟩ := hf s hs
  let v (g : Gₛ) := Multiplicative.ofAdd g.val
  have hsub : tsupport (f s).val ⊆ tsupport b.val := by
    apply closure_mono
    intro x hx h
    apply hx
    change f s (Multiplicative.ofAdd x.toAdd) = 0
    rw [hval,show b (Multiplicative.ofAdd x.toAdd) = 0 from h,smul_zero]
  have hband := cutoff_tsupport_band b B r hbr
  have hvr : tsupport (f s).val ⊆ range v := fun x hx ↦
    (hband x (hsub hx)).elim fun g hg ↦ ⟨g,hg.1⟩
  have hv : IsInducing v := (sIdeleGroup_description F S).1
  have hcompact : HasCompactSupport ((f s).val ∘ v) :=
    HasCompactSupport.intro ((hv.isCompact_preimage_iff hvr).mpr hf) fun x hx ↦
      image_eq_zero_of_notMem_tsupport (f := (f s).val) hx
  have hfz (x : SAdeleRing F S) (hx : ¬IsUnit x) : f s (Multiplicative.ofAdd x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hvr h).elim fun g hg ↦ hx ⟨g,hg⟩
  let h : Testₛ := ⟨_,(cutoff_test_coordinates ((f s).val ∘ v) hcompact).mpr ⟨f s,fun _ ↦ rfl,hfz⟩⟩
  have hext : i h = f s := cutoff_ext _ _ (hi h) (fun x hx ↦ (hz h x hx).trans (hfz x hx).symm)
  have hper := cutoff_periodized_tail b (f s) hb μ hμ hval h (fun _ ↦ rfl) _ β.property.2
  refine ⟨h,c (f s-b),fun g hg ↦ ?_,fun g ↦ ?_,hext ▸ h₁s,h₂s⟩
  · obtain ⟨y,hy,hyB⟩ := hband (v g) (hsub (subset_tsupport _ hg))
    exact (Units.ext hy : y = g) ▸ hyB
  · rw [he]
    by_cases hβ : β.val g = 0
    · rw [hβ,zero_mul,zero_mul]
    · rw [hper g (subset_tsupport _ hβ)]

end

/-- Properness of the quotient norm and openness of the quotient map give
compact lifts covering a whole norm band. -/
private theorem cutoff_compact_lifts (B : TopologicalSpace.Compacts ℝ≥0ˣ) :
    ∃ K : Set Gₛ, IsCompact K ∧ (mₛ(S)) ⁻¹' (B : Set ℝ≥0ˣ) ⊆ classₛ '' K := by
  let q : Gₛ → Jₛ(S) := classₛ
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  choose C hC hCi using fun g : Gₛ ↦ exists_compact_mem_nhds g
  have hc := (isProperMap_sIdeleQuotientNorm F S).isCompact_preimage B.isCompact
  have hcover : (mₛ(S)) ⁻¹' (B : Set ℝ≥0ˣ) ⊆ ⋃ g, q '' interior (C g) := by
    intro x _
    obtain ⟨g, rfl⟩ := hq.surjective x
    exact Set.mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hCi g), rfl⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover _ (fun _ ↦ hq.isOpenMap _ isOpen_interior) hcover
  refine ⟨⋃ g ∈ s, C g, s.isCompact_biUnion fun g _ ↦ hC g, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, y, hy, rfl⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨y, Set.mem_iUnion₂.mpr ⟨g, hg, interior_subset hy⟩, rfl⟩

/-- Periodization of a test supported in a norm band stays in that band. -/
private theorem cutoff_periodization_support (h : Testₛ) (B : Set ℝ≥0ˣ)
    (hs : Function.support h.val ⊆ sIdeleNorm F S ⁻¹' B) :
    Function.support (sIdeleTestPeriodization F S h).val ⊆ (mₛ(S)) ⁻¹' B := by
  intro j hj
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ j
  by_contra hx
  apply hj
  have he (γ : Γₛ) : h.val (sUnitEmbedding F S γ * x) = 0 := by
    by_contra hn
    have hγ : classₛ (sUnitEmbedding F S γ) = 1 :=
      (sIdeleQuotient_mk_eq_one F S _).mpr ⟨γ, rfl⟩
    have hg := hs hn
    change mₛ(S) (classₛ (sUnitEmbedding F S γ * x)) ∈ B at hg
    rw [map_mul, hγ, one_mul] at hg
    exact hx hg
  exact (sIdeleTestPeriodization_hasSum F S h x).tsum_eq.symm.trans ((tsum_congr he).trans tsum_zero)

/-- Paper: Theorem 6.2.1.2, pp. 288–289. For a fixed weight and functional,
choose a Taylor order m and a continuous controlling seminorm. Take every finite
place difference and the Euler factors of orders zero through m at each infinite place.
After applying this product, a kernel test is approximable modulo differences by a compact
idelic test. Its periodization is supported in the image of a compact set of lifts. The
cutoff times the lifted periodization is small in the same seminorm. Both estimates use
zero extension to the original additive test space. -/
private theorem sLocalThetaKernel_eq_closure_cutoffEstimates
    (χ : PontryaginDual (J₁(S))) (T : StrongDual ℂ Eₛ) (hT : T ∈ Wₛ(χ)) :
    ∃ (i : Testₛ →ₗ[ℂ] Eₛ) (p : Seminorm ℂ Eₛ) (m : ℕ)
      (A : factorIndices(m) → (Eₛ →L[ℂ] Eₛ)),
      (∀ b (g : Gₛ), i b (Multiplicative.ofAdd g.val) = b.val g) ∧
      (∀ b (x : SAdeleRing F S), ¬ IsUnit x → i b (Multiplicative.ofAdd x) = 0) ∧
      Continuous p ∧ (∀ f, ‖T f‖ ≤ p f) ∧
      (∀ v, sLocalThetaKernel_eq_closure_factorAt (v.map id (fun wj ↦ (wj.1, wj.2.val))) (A v) ∧
        ∀ (g : Gₛ) (f : Eₛ), A v (Lₛ g f) = Lₛ g (A v f)) ∧
      ∀ f ∈ Kₛ(S), ∀ ε : ℝ, 0 < ε →
        ∃ d ∈ Vₛ(S), ∃ K : Set Gₛ, IsCompact K ∧
          ∀ β : Testₛ, (∀ x ∈ K, (sIdeleTestPeriodization F S β).val (classₛ x) = 1) →
            ∃ h c : Testₛ,
              Function.support (sIdeleTestPeriodization F S h).val ⊆ classₛ '' K ∧
              (∀ x, c.val x = β.val x * (sIdeleTestPeriodization F S h).val (classₛ x)) ∧
              p ((Finset.univ.toList.map A).foldr (fun B x ↦ B x) f - (d + i h)) < ε ∧ p (i c) < ε := by
  classical
  obtain ⟨η, P, hP, hPK, hPT⟩ := cutoff_finiteUnit_projection χ
  obtain ⟨A, hA⟩ := cutoff_regularizingFactors (F := F) (S := S)
  obtain ⟨k, M, hM, hred⟩ := cutoff_valuation_templates η A fun v ↦ (hA (.inl v)).1
  obtain ⟨I, C, hC⟩ := cutoff_uniform_order M T
  let m := 2 * I.sup Prod.snd + 3
  let a : factorIndices(m) → Endₛ := fun i ↦ A (i.map id fun wj ↦ (wj.1, wj.2.val))
  let l := (Finset.univ : Finset (factorIndices(m))).toList.map a
  let H := archFactors(A, m)
  let D := finFactors(A)
  have eprod : l.prod = H * D := cutoff_split_product A hA m
  have heq (g : Gₛ) (x : Eₛ) : l.prod (Lₛ g x) = Lₛ g (l.prod x) := by
    apply cutoff_prod_translate
    intro B hB
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hB
    exact (hA _).2
  have hH (g : Gₛ) (x : Eₛ) : H (Lₛ g x) = Lₛ g (H x) := by
    apply cutoff_prod_translate
    intro B hB
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hB
    exact (hA _).2
  have hweight : T.comp l.prod ∈ Wₛ(χ) := by
    intro g hg f
    change T (l.prod (Lₛ g f)) = _
    rw [heq]
    exact hT g hg _
  have hD (x : Eₛ) (hx : x ∈ Kₛ(S)) : D x ∈ Kₛ(S) := by
    change ((Finset.univ : Finset S).toList.map (fun v ↦ A (.inl v))).prod x ∈ Kₛ(S)
    generalize (Finset.univ : Finset S).toList = vs
    induction vs with
    | nil => exact hx
    | cons v vs ih => exact cutoff_finite_kernel v _ (hA (.inl v)).1 _ ih
  obtain ⟨i, hi, hz⟩ := cutoff_zero_extension (F := F) (S := S)
  let p := (normSeminorm ℂ ℂ).comp T.toLinearMap
  refine ⟨i, p, m, a, hi, hz, continuous_norm.comp T.continuous, fun _ ↦ le_rfl, fun v ↦ hA _, ?_⟩
  intro f hf ε hε
  obtain ⟨u, hu⟩ := hred (P f) (hP f)
  let y := ∑ j, M j (u j)
  have hy : y ∈ Kₛ(S) := by
    have hd := sLocalThetaDifferenceSpan_le_ker (F := F) (S := S) hu
    exact (sub_sub_cancel (D (P f)) y) ▸ (Kₛ(S)).sub_mem (hD _ (hPK f hf)) hd
  obtain ⟨b, hb, B, r, ⟨bcoeff,hbcoeff⟩, hbr, happrox⟩ := cutoff_norm_band M hM T I C hC m (by dsimp [m]; omega)
    A (fun w j ↦ hA _) u hy (ε / 2) (half_pos hε)
  obtain ⟨K, hK, hcover⟩ := cutoff_compact_lifts (F := F) (S := S) B
  let d := H (D (P f) - y)
  refine ⟨d, cutoff_map_differences H hH hu, K, hK, fun β _ ↦ ?_⟩
  obtain ⟨h,c,hs,he,hn₁,hn₂⟩ := cutoff_arch_logs i hi hz M hM bcoeff b hbcoeff hb B r hbr β T (ε / 2) (half_pos hε)
  refine ⟨h, c, (cutoff_periodization_support _ _ hs).trans hcover, he, ?_, hn₂.trans (half_lt_self hε)⟩
  change ‖T (l.foldr (fun B x ↦ B x) f - (d + i h))‖ < ε
  have heP : T (l.prod (P f)) = T (l.prod f) := hPT _ hweight f
  rw [← cutoff_prod_apply, map_sub, ← heP, eprod]
  change ‖T (H (D (P f))) - T (H (D (P f) - y) + i h)‖ < ε
  rw [map_sub H, map_add T, map_sub T]
  rw [show T (H (D (P f))) - (T (H (D (P f))) - T (H y) + T (i h)) =
    T (H y - b) + T (b - i h) by rw [map_sub, map_sub]; abel]
  exact (norm_add_le ..).trans_lt ((add_lt_add happrox hn₁).trans_eq (add_halves ε))

end


/-- Paper: Theorem 6.2.1.2, pp. 288–289. After regularization, the value on each
kernel test can be approximated, in a seminorm controlling the fixed-weight
functional, by an algebraic difference plus the zero extension of a compact
idelic test of zero periodization. The finite-place and Euler factors commute
with translation. The order of regularization may depend on the functional. -/
private theorem sLocalThetaKernel_eq_closure_approximation
    (χ : PontryaginDual (J₁(S))) (T : StrongDual ℂ Eₛ) (hT : T ∈ Wₛ(χ)) :
    ∃ (i : Testₛ →ₗ[ℂ] Eₛ) (p : Seminorm ℂ Eₛ) (factors : List (Eₛ →L[ℂ] Eₛ)),
      (∀ b (g : Gₛ), i b (Multiplicative.ofAdd g.val) = b.val g) ∧
      (∀ (u : Γₛ) b, i (sIdeleTestTranslate F S (sUnitEmbedding F S u) b) =
        Lₛ (sUnitEmbedding F S u) (i b)) ∧
      Continuous p ∧ (∀ f, ‖T f‖ ≤ p f) ∧
      (∀ B ∈ factors, regularizingFactor B ∧
        ∀ (g : Gₛ) (f : Eₛ), B (Lₛ g f) = Lₛ g (B f)) ∧
      ∀ f ∈ Kₛ(S), ∀ ε : ℝ, 0 < ε →
        ∃ d ∈ Vₛ(S), ∃ b ∈ (sIdeleTestPeriodization F S).ker,
          p (factors.foldr (fun B x ↦ B x) f - (d + i b)) < ε := by
  obtain ⟨i, p, m, A, hi, hz, hp, hT', hfac, hest⟩ :=
    sLocalThetaKernel_eq_closure_cutoffEstimates χ T hT
  let factors := (Finset.univ : Finset (factorIndices(m))).toList.map A
  refine ⟨i, p, factors, hi, (fun u ↦ sLocalThetaKernel_eq_closure_extendTranslate i hi hz _),
    hp, hT', ?_, ?_⟩
  · intro B hB
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hB
    exact ⟨⟨_, (hfac v).1⟩, (hfac v).2⟩
  intro f hf ε hε
  obtain ⟨d, hd, K, hK, htest⟩ := hest f hf (ε/2) (half_pos hε)
  obtain ⟨β, hβ⟩ := sIdeleTest_exists_cutoff F S K hK
  obtain ⟨h, c, hs, hc, h₁, h₂⟩ := htest β hβ
  refine ⟨d, hd, h - c, sLocalThetaKernel_eq_closure_correct h β c K hs hβ hc, ?_⟩
  let v := factors.foldr (fun B x ↦ B x) f
  change p (v - (d + i (h - c))) < ε
  rw [map_sub i, show v - (d + (i h - i c)) = (v - (d + i h)) + i c by abel]
  exact (map_add_le_add p _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- The approximation and compact-test kernel identity make the regularized
functional vanish on every kernel test. -/
private theorem sLocalThetaKernel_eq_closure_regularize
    (χ : PontryaginDual (J₁(S))) (T : StrongDual ℂ Eₛ) (hT : T ∈ Wₛ(χ)) :
    ∃ factors : List (Eₛ →L[ℂ] Eₛ),
      (∀ B ∈ factors, regularizingFactor B ∧
        ∀ (g : Gₛ) (f : Eₛ), B (Lₛ g f) = Lₛ g (B f)) ∧
      Kₛ(S) ≤ (factors.foldl (fun (U : StrongDual ℂ Eₛ) B ↦ U.comp B) T).ker := by
  obtain ⟨i, p, factors, -, hi, -, hp, hfac, happrox⟩ :=
    sLocalThetaKernel_eq_closure_approximation χ T hT
  have hV : Vₛ(S) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, x⟩, rfl⟩
    have he : classₛ (diagₛ(S) u) = 1 := (sIdeleQuotient_mk_eq_one F S _).mpr ⟨u, rfl⟩
    have hm : classₛ (diagₛ(S) u) ∈ J₁(S) := he ▸ (J₁(S)).one_mem
    have hh : (⟨classₛ (diagₛ(S) u), hm⟩ : J₁(S)) = 1 := Subtype.ext he
    change T (x - Lₛ _ x) = 0
    rw [map_sub, hT _ hm x, hh, map_one, Circle.coe_one, one_mul, sub_self]
  refine ⟨factors, hfac, fun f hf ↦ ?_⟩
  have hfold (bs : List (Eₛ →L[ℂ] Eₛ)) (U : StrongDual ℂ Eₛ) :
      (bs.foldl (fun (D : StrongDual ℂ Eₛ) B ↦ D.comp B) U) f =
        U (bs.foldr (fun B x ↦ B x) f) := by
    induction bs generalizing U with
    | nil => rfl
    | cons B bs ih => exact ih (U.comp B)
  change (factors.foldl (fun (U : StrongDual ℂ Eₛ) B ↦ U.comp B) T) f = 0
  rw [hfold]
  by_contra hn
  obtain ⟨d, hd, b, hb, he⟩ := happrox f hf _ (norm_pos_iff.mpr hn)
  have hle := (hp _).trans_lt he
  rw [map_sub, map_add, show T d = 0 from hV hd,
    show T (i b) = 0 from hV (sLocalThetaKernel_eq_closure_compactTests i hi hb),
    add_zero, sub_zero] at hle
  exact (lt_irrefl _ hle)

end

/-- A fixed-weight functional vanishing on the ordinary kernel factors through
the homogeneous quotient. On the ordinary quotient it kills the twisted
relations of Proposition 4.2.3.2 and hence their closed span. -/
private theorem sLocalThetaKernel_eq_closure_homogeneousLift
    (χ : PontryaginDual (J₁(S))) (T : StrongDual ℂ Eₛ) (hT : T ∈ Wₛ(χ)) (hK : Kₛ(S) ≤ T.ker) :
    ∃ l : StrongDual ℂ (Eₛ ⧸ Kₛω(S, χ)), ∀ f, l ((Kₛω(S, χ)).mkQ f) = T f := by
  let l := (Kₛ(S)).liftQL T hK
  let r (p : J₁(S) × Θₛ(S)) := p.2 - star (χ p.1 : ℂ) • ρₛ(S) p.1.val p.2
  let D := (Submodule.span ℂ (Set.range r)).topologicalClosure
  have hD : D ≤ l.ker := by
    apply Submodule.topologicalClosure_minimal _ _ l.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, x⟩, rfl⟩
    obtain ⟨f, rfl⟩ := (Kₛ(S)).mkQ_surjective x
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective k.val
    have hm : classₛ u ∈ J₁(S) := by
      rw [show classₛ u = k.val from hu]
      exact k.property
    have hk : (⟨classₛ u, hm⟩ : J₁(S)) = k := Subtype.ext hu
    have hr := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2 u f
    rw [hu] at hr
    change l ((Kₛ(S)).mkQ f - star (χ k : ℂ) • ρₛ(S) k.val ((Kₛ(S)).mkQ f)) = 0
    have hr' : ρₛ(S) k.val ((Kₛ(S)).mkQ f) = (Kₛ(S)).mkQ (Lₛ u f) := hr
    rw [hr', map_sub, map_smul]
    change T f - star (χ k : ℂ) * T (Lₛ u f) = 0
    rw [hT u hm, hk, ← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Circle.normSq_coe, Complex.ofReal_one, one_mul, sub_self]
  obtain ⟨e, he⟩ := sLocalHomogeneousThetaSpace_equiv_coinvariants (F := F) (S := S) χ
  refine ⟨(D.liftQL l hD).comp e.toContinuousLinearMap, fun f ↦ ?_⟩
  change D.liftQL l hD (e (Submodule.Quotient.mk f)) = _
  rw [he]
  rfl

local notation "expUnit" => Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
local notation "placeSection(" w ")" =>
  (Units.map (adeleProjection F S).toMonoidHom).comp (singlePlaceIdeleNormSection F w)

/-- Projecting the one-place section to the S-ideles preserves its modulus. -/
private theorem sLocalThetaKernel_eq_closure_placeSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleNorm F S (placeSection(w) t) = t := by
  let u := singlePlaceIdeleNormSection F w t
  let A := integralAdelesOutside F S
  have hmem (y : ℝ≥0ˣ) : (singlePlaceIdeleNormSection F w y).val ∈ A := by
    simp only [A, integralAdelesOutside, Subring.mem_iInf]
    intro v _
    exact (v.adicCompletionIntegers F).one_mem
  have hu : u ∈ A.toSubmonoid.units :=
    ⟨hmem t, by change u⁻¹.val ∈ A; simpa only [u, ← map_inv] using hmem t⁻¹⟩
  let g := A.toSubmonoid.unitsEquivUnitsType ⟨u, hu⟩
  exact ((sIdeleNorm_spec F S).1 g).symm.trans (singlePlaceIdeleNormSection_rightInverse F w t)

/-- A uniformizer acting at a single finite place has modulus less than one. -/
private theorem sLocalThetaKernel_eq_closure_uniformizer [DecidableEq S] (v : S)
    (π : (v.val.adicCompletion F)ˣ)
    (hπ : (Valued.v : Valuation (v.val.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer π.val) :
    sIdeleNorm F S (MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v π))) < 1 := by
  let a : Gₛ := MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v π))
  let ev : (Gₛ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval a))
  change ev (sIdeleNorm F S) < (1 : ℝ)
  simp only [sIdeleNorm, map_mul, map_prod, map_pow]
  change (∏ w : InfinitePlace F, ‖(1 : w.Completion)‖ ^ w.mult) *
    (∏ u : S, ‖((Pi.mulSingle v π : (w : S) → (w.val.adicCompletion F)ˣ) u).val‖) < (1 : ℝ)
  simp only [norm_one, one_pow, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single_of_mem v (Finset.mem_univ _), Pi.mulSingle_eq_same,
    norm_uniformizer_adicCompletion v.val _ hπ]
  · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val)
  · intro u _ hu
    simp only [Pi.mulSingle_eq_of_ne hu, Units.val_one, norm_one]

section

open Set
open scoped ENNReal

/-- Sampling lines for the Schwartz–Bergman topology can avoid one prescribed real part. -/
private theorem sLocalThetaKernel_eq_closure_lines (I : Set ℝ) (ho : IsOpen I)
    (hi : OrdConnected I) (hn : I.Nonempty) (r : ℝ) :
    ∃ a : ℕ → I, (∀ n, (a n : ℝ) ≠ r) ∧
      ∀ x : I, (∃ n, (a n : ℝ) < x) ∧ ∃ n, (x : ℝ) < a n := by
  classical
  obtain ⟨u, hu, hbr⟩ := exists_rational_schwartzBergman_sampling I ho hi hn
  have left (x : I) : ∃ n, (u n : ℝ) ≠ r ∧ (u n : ℝ) < x := by
    obtain ⟨n, hl⟩ := (hbr x x.property).1
    by_cases h : (u n : ℝ) = r
    · obtain ⟨m, hm⟩ := (hbr _ (hu n)).1
      exact ⟨m, hm.ne.trans_eq h, hm.trans hl⟩
    · exact ⟨n, h, hl⟩
  obtain ⟨m, hm, -⟩ := left ⟨_, hu 0⟩
  let a (n : ℕ) : I := if (u n : ℝ) = r then ⟨_, hu m⟩ else ⟨_, hu n⟩
  refine ⟨a, fun n ↦ by dsimp [a]; split <;> assumption, fun x ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨n, h, hl⟩ := left x
    exact ⟨n, by simpa only [a, ite_eq_right h] using hl⟩
  · obtain ⟨n, hr⟩ := (hbr x x.property).2
    by_cases h : (u n : ℝ) = r
    · obtain ⟨j, hj⟩ := (hbr _ (hu n)).2
      exact ⟨j, by simpa only [a, ite_eq_right (hj.ne'.trans_eq h)] using hr.trans hj⟩
    · exact ⟨n, by simpa only [a, ite_eq_right h] using hr⟩

/-- Division is continuous on the image when the multiplier is bounded below on each
of a family of vertical lines reaching both ends of the interval. -/
private theorem sLocalThetaKernel_eq_closure_divideCoordinate
    {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (I : Set ℝ) (ho : IsOpen I) (hi : OrdConnected I) (hn : I.Nonempty)
    (Z Y : X →ₗ[ℂ] SchwartzBergman I) (hY : Continuous Y) (m : ℂ → ℂ) (r : ℝ)
    (hm : ∀ a : ℝ, a ≠ r → ∃ d > (0 : ℝ), ∀ z : ℂ, z.re = a → d ≤ ‖m z‖)
    (hmul : ∀ x z, z.re ∈ I → (Y x).val z = m z * (Z x).val z) : Continuous Z := by
  obtain ⟨a, hgood, hbr⟩ := sLocalThetaKernel_eq_closure_lines I ho hi hn r
  obtain ⟨hmem, P, hP, hval⟩ := schwartzBergman_lp_generates I ho hi hn a hbr 2
    (by norm_num) (by norm_num)
  apply hP.continuous_of_continuous_comp Z
  rintro ⟨n,k⟩
  obtain ⟨d, hd, hbound⟩ := hm _ (hgood n)
  let c : ℝ≥0 := ⟨d⁻¹, (inv_pos.mpr hd).le⟩
  apply Seminorm.continuous_of_le (q := c • (P (n,k)).comp Y)
    (((hP.continuous_seminorm (n,k)).comp hY).const_smul c)
  intro x
  let u := weightedVerticalTrace (a n) k (Z x).val
  let v := weightedVerticalTrace (a n) k (Y x).val
  have hp (f : SchwartzBergman I) :
      P (n,k) f = (eLpNorm (weightedVerticalTrace (a n) k f.val) 2 volume).toReal := by
    exact (ENNReal.toReal_ofReal (apply_nonneg _ _)).symm.trans
      (congrArg ENNReal.toReal (hval (n,k) f))
  change P (n,k) (Z x) ≤ d⁻¹ * P (n,k) (Y x)
  rw [hp, hp]
  have hle (t : ℝ) : ‖u t‖ ≤ ‖(d⁻¹ • v) t‖ := by
    let z : ℂ := ((a n : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hre : z.re = (a n : ℝ) := by simp [z]
    change ‖z ^ k * (Z x).val z‖ ≤ ‖d⁻¹ • (z ^ k * (Y x).val z)‖
    rw [hmul x z (hre ▸ (a n).property), norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le,
      ← mul_left_comm, norm_mul (m z)]
    exact (le_inv_mul_iff₀ hd).mpr
      (mul_le_mul_of_nonneg_right (hbound z hre) (norm_nonneg _))
  have hb := ENNReal.toReal_mono ((hmem (n,k) (Y x)).const_smul d⁻¹).eLpNorm_ne_top
    (eLpNorm_mono (hmem (n,k) (Z x)).aestronglyMeasurable hle)
  simpa only [eLpNorm_const_smul, ENNReal.toReal_mul, show ‖d⁻¹‖ₑ.toReal = d⁻¹ from Real.norm_of_nonneg (inv_pos.mpr hd).le] using hb

local notation "B⁺" => SchwartzBergman (Ioi (0 : ℝ))
local notation "B⁻" => SchwartzBergman (Iio (1 : ℝ))

/-- Test the induced topology using linear coordinates into a third space. -/
private theorem sLocalThetaKernel_eq_closure_inducing
    {X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    [tx : TopologicalSpace X] [ty : TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ta : TopologicalSpace A] (C : X →ₗ[ℂ] Y) (hc : Continuous C) (Z : X → A)
    (hz : IsInducing Z)
    (h : ∀ (t : TopologicalSpace X), @IsTopologicalAddGroup X t _ →
      Continuous[t, ty] C → Continuous[t, ta] Z) : IsInducing C := by
  constructor
  refine le_antisymm hc.le_induced ?_
  have hcont := h (TopologicalSpace.induced C ty) (isTopologicalAddGroup_induced C)
    continuous_induced_dom
  exact LE.le.trans_eq hcont.le_induced hz.eq_induced.symm

/-- A multiplier on both zeta coordinates, bounded below off one real part on
individual vertical lines, induces a closed embedding of the Fréchet quotient.
The induced topology is controlled by both sets of weighted line seminorms. -/
private theorem sLocalThetaKernel_eq_closure_coordinateEmbedding
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (K : Submodule ℂ E) (hF : IsFrechetTVS (E ⧸ K)) (B : E →L[ℂ] E)
    (Z : (E ⧸ K) →ₗ[ℂ] B⁺ × B⁻) (hZ : IsEmbedding Z) (m : ℂ → ℂ) (r : ℝ)
    (hm : ∀ a : ℝ, a ≠ r → ∃ d > (0 : ℝ), ∀ z : ℂ, z.re = a → d ≤ ‖m z‖)
    (hplus : ∀ f z, 0 < z.re → (Z (K.mkQ (B f))).1.val z = m z * (Z (K.mkQ f)).1.val z)
    (hminus : ∀ f z, z.re < 1 → (Z (K.mkQ (B f))).2.val z = m z * (Z (K.mkQ f)).2.val z) :
    ∃ C : (E ⧸ K) →L[ℂ] (E ⧸ K), IsClosedEmbedding C ∧ ∀ f, C (K.mkQ f) = K.mkQ (B f) := by
  obtain ⟨hadd, _, hmetr, hcomp⟩ := hF
  let : UniformSpace (E ⧸ K) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (E ⧸ K) := isUniformAddGroup_of_addCommGroup
  let D := K.mkQL.comp B
  have hK : K ≤ D.ker := by
    intro x hx
    have he : Z (K.mkQ x) = 0 := (congrArg Z ((Submodule.Quotient.mk_eq_zero K).mpr hx)).trans Z.map_zero
    apply hZ.injective
    rw [map_zero]
    apply Prod.ext <;> apply Subtype.ext <;> funext z
    · by_cases h : 0 < z.re
      · exact (hplus x z h).trans (by rw [he]; exact mul_zero _)
      · exact (Z (K.mkQ (B x))).1.property.1 h
    · by_cases h : z.re < 1
      · exact (hminus x z h).trans (by rw [he]; exact mul_zero _)
      · exact (Z (K.mkQ (B x))).2.property.1 h
  let C := K.liftQL D hK
  refine ⟨C, ?_, fun _ ↦ rfl⟩
  have hC : IsInducing C := by
    let Zp := (LinearMap.fst ℂ B⁺ B⁻).comp Z
    let Zm := (LinearMap.snd ℂ B⁺ B⁻).comp Z
    let U := C.toLinearMap
    have hp₀ : Continuous Zp := continuous_fst.comp hZ.continuous
    have hn₀ : Continuous Zm := continuous_snd.comp hZ.continuous
    have hplus' (x : E ⧸ K) (z : ℂ) (hz : 0 < z.re) :
        (Zp (U x)).val z = m z * (Zp x).val z := by
      obtain ⟨f, rfl⟩ := K.mkQ_surjective x
      exact hplus f z hz
    have hminus' (x : E ⧸ K) (z : ℂ) (hz : z.re < 1) :
        (Zm (U x)).val z = m z * (Zm x).val z := by
      obtain ⟨f, rfl⟩ := K.mkQ_surjective x
      exact hminus f z hz
    apply sLocalThetaKernel_eq_closure_inducing U C.continuous Z hZ.isInducing
    intro t hgroup hU
    have hp : Continuous[t, _] (Zp.comp U) :=
      @Continuous.comp _ _ _ t (QuotientModule.Quotient.topologicalSpace K) _ (⇑U) (⇑Zp) hp₀ hU
    have hn : Continuous[t, _] (Zm.comp U) :=
      @Continuous.comp _ _ _ t (QuotientModule.Quotient.topologicalSpace K) _ (⇑U) (⇑Zm) hn₀ hU
    change Continuous (fun x ↦ (Zp x, Zm x))
    apply Continuous.prodMk
    · exact sLocalThetaKernel_eq_closure_divideCoordinate _ isOpen_Ioi ordConnected_Ioi ⟨1, one_pos⟩
        Zp _ hp m r hm hplus'
    · exact sLocalThetaKernel_eq_closure_divideCoordinate _ isOpen_Iio ordConnected_Iio ⟨0, zero_lt_one⟩
        Zm _ hn m r hm hminus'
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := C.toLinearMap.toAddMonoidHom)
    hC.isEmbedding).isClosedEmbedding

end

section

open Set

local notation "χ₁(" η ")" => ((η : PontryaginDual (Jₛ(S))).comp
  (⟨(mₛ(S)).ker.subtype, continuous_subtype_val⟩ : J₁(S) →ₜ* Jₛ(S)))
local notation "χₛ(" η ", " z ")" => quasiCharacterNormTwist (mₛ(S))
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp η) z

/-- In the chart of a unitary lift, each factor has the same multiplier on all
scalar evaluations at a given parameter. For an Euler factor choose the lift
trivial on that place's norm section. This removes the imaginary shift from the
affine multiplier. Both symbols are bounded below on lines off one real part. -/
private theorem sLocalThetaKernel_eq_closure_symbol
    (ω : PontryaginDual (J₁(S))) (B : Eₛ →L[ℂ] Eₛ) (hB : regularizingFactor B) :
    ∃ η : PontryaginDual (Jₛ(S)), χ₁(η) = ω ∧ ∃ (r : ℝ) (m : ℂ → ℂ),
      (∀ a : ℝ, a ≠ r → ∃ d > (0 : ℝ), ∀ z : ℂ, z.re = a → d ≤ ‖m z‖) ∧
      ∀ (z : ℂ) (T : StrongDual ℂ Eₛ),
        (∀ g f, T (Lₛ g f) = χₛ(η, z) (classₛ g) * T f) →
        ∀ f, T (B f) = m z * T f := by
  classical
  rcases hB with ⟨v | ⟨w, j⟩, hB⟩
  · obtain ⟨π, hπ, hB⟩ := hB
    obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
    obtain ⟨η, ⟨hη, -⟩, -⟩ := existsUnique_sLocalNormSectionCharacter τ hτ ω
    let g : Gₛ := MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v π))
    let b : ℝ := (sIdeleNorm F S g).val
    have hb : b < 1 := sLocalThetaKernel_eq_closure_uniformizer v π hπ
    have hb₀ : 0 < b := NNReal.coe_pos.mpr (Units.zero_lt _)
    refine ⟨η, hη, 0, fun z ↦ 1 - χₛ(η, z) (classₛ g), ?_, ?_⟩
    · intro a ha
      have hne : b ^ a ≠ 1 := fun h ↦ ha ((Real.rpow_right_inj hb₀ hb.ne).mp
        (h.trans (Real.rpow_zero b).symm))
      refine ⟨|1 - b ^ a|, abs_pos.mpr (sub_ne_zero.mpr hne.symm), fun z hz ↦ ?_⟩
      have hn : ‖χₛ(η, z) (classₛ g)‖ = b ^ a := by
        change ‖(η (classₛ g) : ℂ) * (b : ℂ) ^ z‖ = _
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hb₀, hz]
      simpa only [norm_one, hn] using abs_norm_sub_norm_le (1 : ℂ) (χₛ(η, z) (classₛ g))
    · intro z T hT f
      rw [hB, map_sub, hT, sub_mul, one_mul]
  · let b : ℝ≥0ˣ →* Gₛ := placeSection(w)
    let τ : ℝ≥0ˣ →ₜ* Jₛ(S) := ⟨(classₛ).comp b, continuous_quotient_mk'.comp
      (((continuous_adeleProjection F S).units_map _).comp (singlePlaceIdeleNormSection_continuous F w))⟩
    obtain ⟨η, ⟨he, hη⟩, -⟩ := existsUnique_sLocalNormSectionCharacter τ
      (sLocalThetaKernel_eq_closure_placeSection w) ω
    let k : ℝ := (j : ℝ) / w.mult
    refine ⟨η, he, -k, fun z ↦ z + (k : ℂ), ?_, ?_⟩
    · intro a ha
      refine ⟨|a + k|, abs_pos.mpr (fun h ↦ ha (eq_neg_of_add_eq_zero_left h)), fun z hz ↦ ?_⟩
      simpa only [Complex.add_re, Complex.ofReal_re, hz] using Complex.abs_re_le_norm (z + (k : ℂ))
    · intro z T hT f
      have ht (t : ℝ) : χₛ(η, z) (classₛ (b (expUnit t))) = Complex.exp (z * t) := by
        let u : ℝ≥0ˣ := expUnit t
        change (η (τ u) : ℂ) * ((((sIdeleNorm F S (b u)).val : ℝ) : ℂ) ^ z) = _
        rw [hη u, Circle.coe_one, one_mul, sLocalThetaKernel_eq_closure_placeSection w u]
        change (Real.exp t : ℂ) ^ z = _
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'),
          ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
      have hd := hB T f
      change HasDerivAt (fun t : ℝ ↦ T (Lₛ (b (expUnit t)) f)) (T (B f) - _ * T f) 0 at hd
      have hv : HasDerivAt (fun t : ℝ ↦ Complex.exp (z * t) * T f) (z * T f) 0 := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul z).cexp.mul_const (T f))
      have h := hd.unique (hv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
        (hT _ f).trans (congrArg (· * T f) (ht t))))
      have hk : (k : ℂ) = (j : ℂ) / w.mult := by push_cast [k]; rfl
      rw [add_mul, hk]
      linear_combination h

/-- Evaluation along a vertical Schwartz trace is a continuous linear functional. -/
private def sLocalThetaKernel_eq_closure_eval (I : Set ℝ) (ho : IsOpen I)
    (hi : OrdConnected I) (hn : I.Nonempty) (z : ℂ) (hz : z.re ∈ I) :
    StrongDual ℂ (SchwartzBergman I) where
  toFun f := f.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    obtain ⟨T, hT, hE⟩ := schwartzBergman_schwartzLine_topology I ho hi hn
    let a : I := ⟨z.re, hz⟩
    have hc : Continuous (fun f : SchwartzBergman I ↦ T f a z.im) :=
      (continuous_eval_const (F := BoundedContinuousFunction ℝ ℂ) z.im).comp
        ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ).continuous.comp
          ((continuous_apply a).comp hE.continuous))
    exact hc.congr fun f ↦ (hT f a z.im).trans (by
      simp only [weightedVerticalTrace, a, pow_zero, one_mul, Complex.re_add_im])

end

/-- Paper: Theorem 6.2.1.2, p. 289. On the homogeneous quotient a single
regularizing factor is a topological embedding with closed range. In the zeta
pair its multiplier is affine for an Euler factor and periodic for a finite
difference. Division on the vanishing subspace must control both half-planes. -/
private theorem sLocalThetaKernel_eq_closure_closedDivision
    (χ : PontryaginDual (J₁(S))) (B : Eₛ →L[ℂ] Eₛ) (hB : regularizingFactor B) :
    let q := (Kₛω(S, χ)).mkQ
    ∃ C : (Eₛ ⧸ Kₛω(S, χ)) →L[ℂ] (Eₛ ⧸ Kₛω(S, χ)), IsClosedEmbedding C ∧
      ∀ f, C (q f) = q (B f) := by
  obtain ⟨η, rfl, r, m, hm, h⟩ := sLocalThetaKernel_eq_closure_symbol χ B hB
  let Z := sLocalZetaPair (F := F) (S := S) η
  let ZL := (⟨Z, (sLocalZetaPair_isClosedEmbedding η).continuous⟩ :
    SLocalHomogeneousThetaSpace F S _ →L[ℂ] _).comp (LinearMap.ker (sLocalHomogeneousAdelicTheta F S _)).mkQL
  refine sLocalThetaKernel_eq_closure_coordinateEmbedding _ (sLocalHomogeneousThetaSpace_frechet _)
    B Z (sLocalZetaPair_isClosedEmbedding η).isEmbedding m r hm ?_ ?_
  · intro f z hz
    let T := (sLocalThetaKernel_eq_closure_eval _ isOpen_Ioi Set.ordConnected_Ioi ⟨1, one_pos⟩ z hz).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp ZL)
    exact h z T (fun g x ↦ (sLocalZetaPair_translate η g x).1 hz) f
  · intro f z hz
    let T := (sLocalThetaKernel_eq_closure_eval _ isOpen_Iio Set.ordConnected_Iio ⟨0, zero_lt_one⟩ z hz).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp ZL)
    exact h z T (fun g x ↦ (sLocalZetaPair_translate η g x).2 hz) f

/-- Extend the functional composed with the inverse on the range of an embedding. -/
private theorem sLocalThetaKernel_eq_closure_extend {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [PolynormableSpace ℂ X] (C : X →L[ℂ] X) (hC : IsEmbedding C)
    (l : StrongDual ℂ X) : ∃ v : StrongDual ℂ X, ∀ x, v (C x) = l x := by
  let e := LinearEquiv.ofInjective C.toLinearMap hC.injective
  have he : IsEmbedding e := hC.codRestrict _ _
  let E := ContinuousLinearEquiv.ofIsHomeomorph e
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he, e.surjective⟩)
  obtain ⟨v, hv⟩ := StrongDual.exists_extension C.toLinearMap.range (l.comp E.symm.toContinuousLinearMap)
  exact ⟨v, fun x ↦ (hv (e x)).trans (congrArg l (E.symm_apply_apply x))⟩

/-- Closed division on the isotype makes the transpose onto on distributions of
that weight annihilating the ordinary theta kernel. -/
private theorem sLocalThetaKernel_eq_closure_division
    (χ : PontryaginDual (J₁(S))) (B : Eₛ →L[ℂ] Eₛ) (hB : regularizingFactor B)
    (V : StrongDual ℂ Eₛ) (hV : V ∈ Wₛ(χ)) (hK : Kₛ(S) ≤ V.ker) :
    ∃ U ∈ Wₛ(χ), Kₛ(S) ≤ U.ker ∧ U.comp B = V := by
  obtain ⟨l, hl⟩ := sLocalThetaKernel_eq_closure_homogeneousLift χ V hV hK
  obtain ⟨C, hC, hc⟩ := sLocalThetaKernel_eq_closure_closedDivision χ B hB
  let : PolynormableSpace ℂ (Eₛ ⧸ Kₛω(S, χ)) := polynormableSpace_quotient _
  obtain ⟨v, hv⟩ := sLocalThetaKernel_eq_closure_extend C hC.isEmbedding l
  let q := (Kₛω(S, χ)).mkQL
  refine ⟨v.comp q, ?_, ?_, ?_⟩
  · intro g hg f
    let k : J₁(S) := ⟨classₛ g, hg⟩
    have he := sLocalHomogeneousTheta_unitTranslate χ k g rfl f
    have hq : q (Lₛ g f) = q ((χ k : ℂ) • f) :=
      (Submodule.Quotient.eq _).mpr
        (LinearMap.sub_mem_ker_iff.mpr (he.trans (map_smul _ _ _).symm))
    change v (q (Lₛ g f)) = (χ k : ℂ) * v (q f)
    rw [hq, map_smul, map_smul, smul_eq_mul]
  · intro f hf
    obtain ⟨P, -, hP⟩ := exists_sLocalThetaToHomogeneousProduct (F := F) (S := S)
    have h0 : (Kₛ(S)).mkQ f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf
    have hzero : q f = 0 := (hP f χ).symm.trans (by rw [h0, map_zero]; rfl)
    exact (congrArg v hzero).trans v.map_zero
  · ext f
    change v ((Kₛω(S, χ)).mkQ (B f)) = V f
    rw [← hc, hv, hl]

section

/-- The radial equation in the kernel of an Euler factor has exponential solutions. -/
private theorem sLocalThetaKernel_eq_closure_radial
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : StrongDual ℂ E) (L : ℝ → E →ₗ[ℂ] E)
    (hzero : L 0 = LinearMap.id) (hadd : ∀ s t x, L (s + t) x = L s (L t x))
    (c : ℂ) (hd : ∀ x, HasDerivAt (fun t : ℝ ↦ T (L t x)) (-c * T x) 0)
    (t : ℝ) (x : E) :
    T (L t x) = Complex.exp (-c * t) * T x := by
  let u (s : ℝ) := T (L s x)
  have hu (s : ℝ) : HasDerivAt u (-c * u s) s := by
    have h : HasDerivAt (fun r : ℝ ↦ T (L r (L s x))) (-c * u s) (s - s) := by
      simpa only [sub_self] using hd (L s x)
    exact (h.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by simp only [u, ← hadd, sub_add_cancel])
  have hconst (s : ℝ) : HasDerivAt (fun r : ℝ ↦ Complex.exp (c * r) * u r) 0 s := by
    have he := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c).cexp
    convert (he.mul (hu s)) using 1
    · rfl
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
      ring
  have heq := is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
    (fun s ↦ (hconst s).deriv) t 0
  change Complex.exp (c * t) * u t = Complex.exp (c * (0 : ℝ)) * T (L 0 x) at heq
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hzero, LinearMap.id_apply] at heq
  rw [neg_mul, Complex.exp_neg, ← heq, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

/-- An invariant distribution whose every translate is scalar transforms by a
continuous quasi-character of the quotient, obtained from any nonzero matrix coefficient. -/
private theorem sLocalThetaKernel_eq_closure_eigenline
    {G J E : Type*} [CommGroup G] [CommGroup J] [TopologicalSpace G] [TopologicalSpace J]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (q : G →* J) (hq : IsOpenQuotientMap q) (ρ : Representation ℂ G E)
    (hc : Continuous fun p : G × E ↦ ρ p.1 p.2) (T : StrongDual ℂ E)
    (hT : ∀ g ∈ q.ker, ∀ f, T (ρ g f) = T f) (f : E) (hf : T f ≠ 0)
    (he : ∀ g, ∃ z : ℂ, ∀ x, T (ρ g x) = z * T x) :
    ∃ c : QuasiCharacter J, ∀ g x, T (ρ g x) = c (q g) * T x := by
  obtain ⟨A, hcA, hA⟩ := sLocalThetaKernel_eq_closure_orbit q hq ρ hc T hT
  let w (j : J) := A j f / T f
  have hw (g : G) (x : E) : T (ρ g x) = w (q g) * T x := by
    obtain ⟨z, hz⟩ := he g
    rw [hz x, show w (q g) = z by simp only [w, hA, hz]; exact mul_div_cancel_right₀ _ hf]
  refine ⟨{ toFun := w
            map_one' := ?_
            map_mul' := ?_
            continuous_toFun := (hcA.comp (continuous_id.prodMk continuous_const)).div_const _ }, hw⟩
  · change A 1 f / T f = 1
    rw [← q.map_one, hA, map_one]
    exact div_self hf
  · intro i j
    obtain ⟨u, rfl⟩ := hq.surjective i
    obtain ⟨v, rfl⟩ := hq.surjective j
    apply mul_right_cancel₀ hf
    rw [← map_mul, ← hw, map_mul, mul_apply_eq_comp, hw u, hw v, mul_assoc]

end

/-- Paper: Theorem 6.2.1.2, p. 289. The kernel of an individual transposed
factor in the fixed norm-one weight annihilates the theta kernel. For an Euler
factor the radial equation gives one full eigendistribution. For a finite
difference the Fourier coefficients of the twisted periodic radial orbit are
full eigendistributions. -/
private theorem sLocalThetaKernel_eq_closure_factorKernel
    (χ : PontryaginDual (J₁(S))) (B : Eₛ →L[ℂ] Eₛ) (hB : regularizingFactor B)
    (U : StrongDual ℂ Eₛ) (hU : U ∈ Wₛ(χ)) (hz : U.comp B = 0) :
    Kₛ(S) ≤ U.ker := by
  classical
  intro f hf
  by_contra hn
  have hΓ (g : Gₛ) (hg : g ∈ (classₛ).ker) (x : Eₛ) : U (unitTranslateEnd g x) = U x := by
    have hh : classₛ g ∈ J₁(S) := hg ▸ (J₁(S)).one_mem
    have he : (⟨classₛ g, hh⟩ : J₁(S)) = 1 := Subtype.ext hg
    change U (Lₛ g x) = U x
    simpa only [he, map_one, Circle.coe_one, one_mul] using hU g hh x
  have detect (c : QuasiCharacter (Jₛ(S))) (V : StrongDual ℂ Eₛ)
      (he : ∀ g x, V (unitTranslateEnd g x) = c (classₛ g) * V x) : V f = 0 := by
    obtain ⟨D, hD⟩ := (sLocalEigendistribution_descends c V he).exists
    rw [← hD]
    change D ((Kₛ(S)).mkQ f) = 0
    rw [show (Kₛ(S)).mkQ f = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hf, map_zero]
  rcases hB with ⟨v | ⟨w, j⟩, hB⟩
  · obtain ⟨π, hπ, hB⟩ := hB
    let a : Gₛ := MulEquiv.prodUnits.symm (1, MulEquiv.piUnits.symm (Pi.mulSingle v π))
    have ha : (mₛ(S)) (classₛ a) < 1 := sLocalThetaKernel_eq_closure_uniformizer v π hπ
    have hper (x : Eₛ) : U (unitTranslateEnd a x) = U x := by
      have h : U (B x) = 0 := DFunLike.congr_fun hz x
      rw [hB, map_sub, sub_eq_zero] at h
      exact h.symm
    have hper' (x : Eₛ) : U (unitTranslateEnd a⁻¹ x) = U x := by
      have h := hper (unitTranslateEnd a⁻¹ x)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
      exact h.symm
    have ha' : 1 < (mₛ(S)) (classₛ a⁻¹) := by
      rw [map_inv, map_inv, one_lt_inv']; exact ha
    obtain ⟨c, V, hV, he⟩ := sLocalThetaKernel_eq_closure_periodic classₛ
      QuotientGroup.isOpenQuotientMap_mk (mₛ(S)) (isProperMap_sIdeleQuotientNorm F S)
      unitTranslateEnd continuous_sAdeleSchwartz_unitTranslate U hΓ a⁻¹ ha' hper' f hn
    exact hV (detect c V he)
  · let b : ℝ≥0ˣ →* Gₛ := placeSection(w)
    let L (t : ℝ) := unitTranslateEnd (b (expUnit t))
    let c := (j : ℂ) / w.mult
    have h0 : expUnit (0 : ℝ) = 1 := Units.ext (NNReal.coe_inj.mp Real.exp_zero)
    have hadd (s t : ℝ) : expUnit (s + t) = expUnit s * expUnit t :=
      Units.ext (NNReal.coe_inj.mp (Real.exp_add s t))
    have L0 : L 0 = LinearMap.id :=
      (congrArg unitTranslateEnd ((congrArg b h0).trans b.map_one)).trans unitTranslateEnd.map_one
    have Ladd (s t : ℝ) (y : Eₛ) : L (s+t) y = L s (L t y) := by
      have h := (congrArg b (hadd s t)).trans (b.map_mul _ _)
      exact LinearMap.congr_fun ((congrArg unitTranslateEnd h).trans (unitTranslateEnd.map_mul _ _)) y
    have hrad (t : ℝ) (x : Eₛ) : U (L t x) = Complex.exp (-c * t) * U x := by
      refine sLocalThetaKernel_eq_closure_radial U L L0 Ladd c ?_ t x
      intro y
      have hzy : U (B y) = 0 := DFunLike.congr_fun hz y
      have hd := hB U y
      change HasDerivAt (fun t : ℝ ↦ U (L t y)) (U (B y) - c * U y) 0 at hd
      simpa only [hzy, zero_sub, neg_mul] using hd
    have he (g : Gₛ) : ∃ z : ℂ, ∀ x : Eₛ, U (unitTranslateEnd g x) = z * U x := by
      let n := sIdeleNorm F S g
      let t := (expUnit).symm n
      let k := g / b n
      have hk : classₛ k ∈ J₁(S) := by
        change sIdeleNorm F S (g / b n) = 1
        rw [map_div, sLocalThetaKernel_eq_closure_placeSection, div_self']
      refine ⟨(χ ⟨classₛ k, hk⟩ : ℂ) * Complex.exp (-c * t), fun x ↦ ?_⟩
      have hm : k * b (expUnit t) = g :=
        (congrArg (fun z ↦ k * b z) ((expUnit).apply_symm_apply n)).trans (div_mul_cancel _ _)
      calc
        U (unitTranslateEnd g x) = U (Lₛ k (L t x)) := by
          rw [← hm, map_mul]; rfl
        _ = (χ ⟨classₛ k, hk⟩ : ℂ) * U (L t x) := hU k hk _
        _ = _ := by rw [hrad, mul_assoc]
    obtain ⟨z, hz⟩ := sLocalThetaKernel_eq_closure_eigenline classₛ
      QuotientGroup.isOpenQuotientMap_mk unitTranslateEnd continuous_sAdeleSchwartz_unitTranslate
      U hΓ f hn he
    exact hn (detect z U hz)

/-- Remove the regularizing factors one by one within the fixed weight. -/
private theorem sLocalThetaKernel_eq_closure_fixedWeight
    (χ : PontryaginDual (J₁(S))) (T : StrongDual ℂ Eₛ) (hT : T ∈ Wₛ(χ)) :
    Kₛ(S) ≤ T.ker := by
  obtain ⟨factors, hfac, hK⟩ := sLocalThetaKernel_eq_closure_regularize χ T hT
  induction factors generalizing T with
  | nil => exact hK
  | cons B bs ih =>
    obtain ⟨hB, hcomm⟩ := hfac B List.mem_cons_self
    have hTB : T.comp B ∈ Wₛ(χ) := by
      intro g hg f
      change T (B (Lₛ g f)) = _
      rw [hcomm]
      exact hT g hg (B f)
    have h := ih (T.comp B) hTB (fun C hC ↦ hfac C (List.mem_cons_of_mem _ hC)) hK
    obtain ⟨U, hU, hUK, he⟩ := sLocalThetaKernel_eq_closure_division χ B hB (T.comp B) hTB h
    have hdiff := sLocalThetaKernel_eq_closure_factorKernel χ B hB (T - U)
      ((Wₛ(χ)).sub_mem hT hU) (by rw [ContinuousLinearMap.sub_comp, he, sub_self])
    intro f hf
    have hz : T f - U f = 0 := hdiff hf
    exact (sub_eq_zero.mp hz).trans (hUK hf)

/-- Paper: Remark 4.2.3.4, p. 165.
In the Schwartz–Bruhat topology the closed span of the S-unit differences is the
S-local theta kernel. -/
theorem sLocalThetaKernel_eq_closure :
    (Vₛ(S)).topologicalClosure = Kₛ(S) := by
  refine le_antisymm ((Vₛ(S)).topologicalClosure_minimal sLocalThetaDifferenceSpan_le_ker
    sLocalAdelicTheta_ker_isClosed) ?_
  intro f hf
  by_contra hn
  let : Module ℝ Eₛ := Module.restrictScalars ℝ ℂ Eₛ
  let : IsScalarTower ℝ ℂ Eₛ := IsScalarTower.restrictScalars ℝ ℂ Eₛ
  let : LocallyConvexSpace ℝ Eₛ := (PolynormableSpace.withSeminorms ℂ Eₛ).toLocallyConvexSpace
  obtain ⟨T, hTf, hTV⟩ := exists_dual_eq_zero_on_submodule_of_notMem
    (Vₛ(S)).topologicalClosure (Vₛ(S)).isClosed_topologicalClosure hn
  have hT (g : Gₛ) (hg : g ∈ (classₛ).ker) (x : Eₛ) : T (unitTranslateEnd g x) = T x := by
    obtain ⟨u, rfl⟩ := (sIdeleQuotient_mk_eq_one F S g).mp hg
    have hz := hTV _ ((Vₛ(S)).le_topologicalClosure (Submodule.subset_span
      (Set.mem_range_self (u, x))))
    exact (sub_eq_zero.mp ((map_sub T _ _).symm.trans hz)).symm
  let : CompactSpace (J₁(S)) := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  obtain ⟨χ, U, hUf, hU⟩ := sLocalThetaKernel_eq_closure_character classₛ
    QuotientGroup.isOpenQuotientMap_mk (J₁(S)) unitTranslateEnd
    continuous_sAdeleSchwartz_unitTranslate T hT f hTf
  exact hUf (sLocalThetaKernel_eq_closure_fixedWeight χ U hU hf)

/-- Insertion takes an S-unit difference to the corresponding principal difference. -/
private theorem sAdeleSchwartzToGlobal_map_translationSpan
    (S' : Finset (HeightOneSpectrum (𝓞 F))) :
    (Vₛ(S')).map (sAdeleSchwartzToGlobal F S') ≤ V𝔽 := by
  rw [Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨⟨u, g⟩, rfl⟩, rfl⟩
  let uF : Fˣ := Units.map ((S' : Set (HeightOneSpectrum (𝓞 F))).integer F).val.toMonoidHom u
  let uInt : (integralAdelesOutside F S')ˣ :=
    Units.map (integralAdeleDiagonal F S').toMonoidHom u
  have hEq : integralIdeleInsertion F S' uInt = diag𝔽 uF := Units.ext rfl
  have hProj : Units.map (adeleProjection F S').toMonoidHom (diag𝔽 uF) = diagₛ(S') u :=
    Units.ext rfl
  rw [SetLike.mem_coe, map_sub, ← hProj,
    sAdeleSchwartzToGlobal_unitTranslate ⟨uInt, hEq⟩ g]
  exact Submodule.subset_span ⟨(uF, sAdeleSchwartzToGlobal F S' g), rfl⟩

/-- Paper: Remark 4.2.3.4, p. 165.
In the Schwartz–Bruhat topology the closed span of the principal differences is the
global theta kernel. -/
theorem globalThetaKernel_eq_closure :
    (V𝔽).topologicalClosure = K𝔽 := by
  refine le_antisymm ((V𝔽).topologicalClosure_minimal globalThetaDifferenceSpan_le_ker
    (adelicTheta_ker_isClosed (F := F))) ?_
  · intro f hf
    obtain ⟨S', f', rfl⟩ := sAdeleSchwartzToGlobal_exhaustive F f
    have hf' : f' ∈ Kₛ(S') := sLocalThetaToGlobal_reflects_kernel (F := F) (S := S') hf
    rw [← sLocalThetaKernel_eq_closure (F := F) (S := S')] at hf'
    have hmap := (Vₛ(S')).topologicalClosure_map
      (⟨sAdeleSchwartzToGlobal F S', (sAdeleSchwartzToGlobal_isEmbedding F S').continuous⟩ :
        ℬₛ(S') →L[ℂ] ℬ𝔽)
    exact Submodule.topologicalClosure_mono (sAdeleSchwartzToGlobal_map_translationSpan S')
      (hmap ⟨f', hf', rfl⟩)

section

/-- Pull back the closed span of quotient relations along the open quotient map.
The original relations already contain the ordinary kernel in their closure. -/
private theorem homogeneousThetaKernel_eq_closure_of_quotient
    {E A G : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (K H : Submodule ℂ E) (π : A → G) (hπ : Surjective π)
    (r : A × E → E) (s : G × (E ⧸ K) → E ⧸ K)
    (hrel : ∀ a f, K.mkQ (r (a, f)) = s (π a, K.mkQ f))
    (hK : K ≤ (Submodule.span ℂ (Set.range r)).topologicalClosure)
    (he : let D := (Submodule.span ℂ (Set.range s)).topologicalClosure
      ∃ e : (E ⧸ H) ≃L[ℂ] ((E ⧸ K) ⧸ D), ∀ f, e (H.mkQ f) = D.mkQ (K.mkQ f)) :
    (Submodule.span ℂ (Set.range r)).topologicalClosure = H := by
  let W := Submodule.span ℂ (Set.range r)
  let V := Submodule.span ℂ (Set.range s)
  have hmap : W.map K.mkQ = V := by
    change (Submodule.span ℂ (Set.range r)).map K.mkQ = Submodule.span ℂ (Set.range s)
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext w
    constructor
    · rintro ⟨⟨a, f⟩, rfl⟩
      exact ⟨(π a, K.mkQ f), (hrel a f).symm⟩
    · rintro ⟨⟨g, x⟩, rfl⟩
      obtain ⟨a, rfl⟩ := hπ g
      obtain ⟨f, rfl⟩ := K.mkQ_surjective x
      exact ⟨(a, f), hrel a f⟩
  have hsup : (K ⊔ W).topologicalClosure = W.topologicalClosure :=
    le_antisymm ((K ⊔ W).topologicalClosure_minimal
      (sup_le hK W.le_topologicalClosure) W.isClosed_topologicalClosure)
      (Submodule.topologicalClosure_mono le_sup_right)
  have hclosure : V.topologicalClosure.comap K.mkQ = W.topologicalClosure := by
    apply SetLike.coe_injective
    change K.mkQ ⁻¹' closure (V : Set (E ⧸ K)) = closure (W : Set E)
    rw [K.isOpenMap_mkQ.preimage_closure_eq_closure_preimage K.mkQL.continuous, ← hmap]
    change ((W.map K.mkQ).comap K.mkQ).topologicalClosure.carrier = _
    rw [Submodule.comap_map_mkQ, hsup]
    rfl
  obtain ⟨e, he⟩ := he
  rw [← hclosure]
  ext f
  change K.mkQ f ∈ V.topologicalClosure ↔ f ∈ H
  rw [← Submodule.Quotient.mk_eq_zero V.topologicalClosure, ← Submodule.Quotient.mk_eq_zero H]
  exact ⟨fun h ↦ e.injective ((he f).trans (h.trans e.map_zero.symm)),
    fun h ↦ (he f).symm.trans ((congrArg e h).trans e.map_zero)⟩

end

/-- Paper: Remark 4.2.3.4, p. 165.
In the original topology on S-adelic tests the twisted differences of all norm-one
S-ideles have closed span equal to the homogeneous theta kernel. -/
theorem sLocalHomogeneousThetaKernel_eq_closure (χ : PontryaginDual (J₁(S))) :
    let A := {a : (SAdeleRing F S)ˣ // (QuotientGroup.mk a : Jₛ(S)) ∈ J₁(S)}
    let rel := fun (p : A × ℬₛ(S)) ↦
      p.2 - star (χ ⟨QuotientGroup.mk p.1.val, p.1.property⟩ : ℂ) •
        schwartzBruhatUnitTranslate p.1.val p.2
    (Submodule.span ℂ (Set.range rel)).topologicalClosure = Kₛω(S, χ) := by
  intro A rel
  let π (a : A) : J₁(S) := ⟨QuotientGroup.mk a.val, a.property⟩
  have hπ : Surjective π := by
    rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨⟨a, hg⟩, rfl⟩
  let s (p : J₁(S) × Θₛ(S)) :=
    p.2 - star (χ p.1 : ℂ) • ρₛ(S) p.1.val p.2
  refine homogeneousThetaKernel_eq_closure_of_quotient (Kₛ(S)) (Kₛω(S, χ)) π hπ rel s ?_ ?_
    (sLocalHomogeneousThetaSpace_equiv_coinvariants (F := F) (S := S) χ)
  · intro a f
    change (Kₛ(S)).mkQ (f - star (χ (π a) : ℂ) • schwartzBruhatUnitTranslate a.val f) = s _
    rw [map_sub, map_smul]
    exact congrArg (fun z : Θₛ(S) ↦ (Kₛ(S)).mkQ f - star (χ (π a) : ℂ) • z)
      ((existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2 a.val f).symm
  · rw [← sLocalThetaKernel_eq_closure (F := F) (S := S)]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, f⟩, rfl⟩
    have hu : (QuotientGroup.mk (diagₛ(S) u) : Jₛ(S)) = 1 :=
      (sIdeleQuotient_mk_eq_one F S _).mpr ⟨u, rfl⟩
    let a : A := ⟨diagₛ(S) u, by change mₛ(S) (QuotientGroup.mk _) = 1; rw [hu, map_one]⟩
    have ha : π a = 1 := Subtype.ext hu
    apply Submodule.subset_span
    refine ⟨(a, f), ?_⟩
    change f - star (χ (π a) : ℂ) • schwartzBruhatUnitTranslate (diagₛ(S) u) f = _
    rw [ha, map_one, Circle.coe_one, star_one, one_smul]

/-- Paper: Remark 4.2.3.4, p. 165.
In the original topology on adelic tests the twisted differences of all norm-one
ideles have closed span equal to the homogeneous theta kernel. -/
theorem globalHomogeneousThetaKernel_eq_closure (ω : PontryaginDual C₁) :
    let A := {a : IdeleGroup (𝓞 F) F // (QuotientGroup.mk a : C𝔽) ∈ C₁}
    let rel := fun (p : A × ℬ𝔽) ↦
      p.2 - star (ω ⟨QuotientGroup.mk p.1.val, p.1.property⟩ : ℂ) •
        schwartzBruhatUnitTranslate p.1.val p.2
    (Submodule.span ℂ (Set.range rel)).topologicalClosure = K𝔽ω(ω) := by
  intro A rel
  let π (a : A) : C₁ := ⟨QuotientGroup.mk a.val, a.property⟩
  have hπ : Surjective π := by
    rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨⟨a, hg⟩, rfl⟩
  let s (p : C₁ × Θ𝔽) :=
    p.2 - star (ω p.1 : ℂ) • ρ𝔽 p.1.val p.2
  refine homogeneousThetaKernel_eq_closure_of_quotient (K𝔽) (K𝔽ω(ω)) π hπ rel s ?_ ?_
    (globalHomogeneousThetaSpace_equiv_coinvariants (F := F) ω)
  · intro a f
    change (K𝔽).mkQ (f - star (ω (π a) : ℂ) • schwartzBruhatUnitTranslate a.val f) = s _
    rw [map_sub, map_smul]
    exact congrArg (fun z : Θ𝔽 ↦ (K𝔽).mkQ f - star (ω (π a) : ℂ) • z)
      ((existsUnique_globalThetaAction (F := F)).exists.choose_spec.2 a.val f).symm
  · rw [← globalThetaKernel_eq_closure (F := F)]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, f⟩, rfl⟩
    have hu : (QuotientGroup.mk (diag𝔽 u) : C𝔽) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩
    let a : A := ⟨diag𝔽 u, by change m𝔽 (QuotientGroup.mk _) = 1; rw [hu, map_one]⟩
    have ha : π a = 1 := Subtype.ext hu
    apply Submodule.subset_span
    refine ⟨(a, f), ?_⟩
    change f - star (ω (π a) : ℂ) • schwartzBruhatUnitTranslate (diag𝔽 u) f = _
    rw [ha, map_one, Circle.coe_one, star_one, one_smul]

end RiemannMasullo
