module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2b_KernelClosure

/-! # Arithmetic invariance of the theta transpose ranges

The range identifications in Theorems 4.5.3.2 and 4.5.3.4 use the
closure-of-differences identities of Remark 4.2.3.4.
-/

@[expose] public noncomputable section

open Function IsDedekindDomain NumberField Set Topology
open scoped NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "ℬ(" R ")" => SchwartzBruhat (Multiplicative R)
local notation "Aₛ" => SAdeleRing F S
local notation "Jₛ" => SIdeleQuotient F S
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "m𝔽" => ideleClassNorm F
local notation "Kₛ" => LinearMap.ker (sLocalAdelicTheta F S)
local notation "K𝔽" => LinearMap.ker (adelicThetaLinearMap F)
local notation "Kₛω(" ω ")" => LinearMap.ker (sLocalHomogeneousAdelicTheta F S ω)
local notation "K𝔽ω(" ω ")" => LinearMap.ker (homogeneousAdelicThetaLinearMap F ω)
local notation "D(" V ")" => StrongDual ℂ V
local notation "pull(" K ")" =>
  ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ (Submodule.mkQL K)

/-- A functional descends to a quotient exactly when it annihilates the kernel. -/
private theorem mem_range_thetaTranspose_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (K : Submodule ℂ E) (T : StrongDual ℂ E) :
    T ∈ Set.range (pull(K)) ↔ ∀ f ∈ K, T f = 0 := by
  change T ∈ range (fun l : StrongDual ℂ (E ⧸ K) ↦ l.comp K.mkQL) ↔ _
  rw [range_transpose_mkQL, mem_iInter]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h f ↦ h f.val f.property⟩

/-- A continuous functional annihilating all generators annihilates their closed span. -/
private theorem thetaTranspose_vanishes_on_closedSpan {E I : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (T : StrongDual ℂ E) (r : I → E) (h : ∀ i, T (r i) = 0) :
    ∀ f ∈ (Submodule.span ℂ (Set.range r)).topologicalClosure, T f = 0 := by
  have hs : Submodule.span ℂ (Set.range r) ≤ T.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact fun f hf ↦ closure_minimal hs T.isClosed_ker hf

/-- Quotient pullback preserves a scalar relation between the images of tests. -/
private theorem thetaTranspose_apply_eq_mul_of_map_eq {E Y : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [AddCommGroup Y] [Module ℂ Y]
    (q : E →ₗ[ℂ] Y) (T : StrongDual ℂ (E ⧸ q.ker)) (c : ℂ) {f g : E}
    (h : q f = c • q g) :
    pull(q.ker) T f = c * pull(q.ker) T g := by
  have he : (Submodule.Quotient.mk f : E ⧸ q.ker) = Submodule.Quotient.mk (c • g) :=
    (Submodule.Quotient.eq q.ker).mpr
      (LinearMap.sub_mem_ker_iff.mpr (h.trans (map_smul q c g).symm))
  change T (Submodule.Quotient.mk f) = c * T (Submodule.Quotient.mk g)
  rw [he, Submodule.Quotient.mk_smul, map_smul, smul_eq_mul]

/-- A unitary eigenfunctional kills the conjugate-weighted translation difference. -/
private theorem thetaTranspose_apply_twistedDifference {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : StrongDual ℂ E) (a : Circle) {f g : E} (h : T g = (a : ℂ) * T f) :
    T (f - star (a : ℂ) • g) = 0 := by
  have ha : star (a : ℂ) * (a : ℂ) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
      Complex.ofReal_one]
  rw [map_sub, map_smul, smul_eq_mul, h, ← mul_assoc, ha, one_mul, sub_self]

/-- Paper: Theorem 4.5.3.2(1), p. 235.
A distribution lies in the homogeneous transpose range exactly when it has the given
weight on all lifts of norm-one classes. Lifts of the identity give arithmetic invariance. -/
theorem sLocalHomogeneousThetaTranspose_homogeneous (ω : PontryaginDual (mₛ).ker)
    (T : D(ℬ(Aₛ))) :
    T ∈ Set.range (pull(Kₛω(ω))) ↔
      ∀ (g : (mₛ).ker) (u : Aₛˣ), (QuotientGroup.mk u : Jₛ) = g.val →
        ∀ f : ℬ(Aₛ), T (schwartzBruhatUnitTranslate u f) = (ω g : ℂ) * T f := by
  constructor
  · rintro ⟨T, rfl⟩ g u hu f
    with_reducible_and_instances
      exact thetaTranspose_apply_eq_mul_of_map_eq (E := ℬ(Aₛ)) (sLocalHomogeneousAdelicTheta F S ω)
        T (ω g : ℂ) (sLocalHomogeneousTheta_unitTranslate ω g u hu f)
  · intro h
    apply (mem_range_thetaTranspose_iff (Kₛω(ω)) T).mpr
    rw [← sLocalHomogeneousThetaKernel_eq_closure ω]
    refine thetaTranspose_vanishes_on_closedSpan T _ ?_
    rintro ⟨u, f⟩
    let g : (mₛ).ker := ⟨QuotientGroup.mk u.val, u.property⟩
    exact thetaTranspose_apply_twistedDifference T (ω g) (h g u.val rfl f)

/-- Paper: Theorem 4.5.3.2(2), p. 235.
The range of the transpose consists exactly of the arithmetic-invariant distributions. -/
theorem sLocalThetaTranspose_invariant (T : D(ℬ(Aₛ))) :
    T ∈ Set.range (pull(Kₛ)) ↔
      ∀ u : Aₛˣ, (QuotientGroup.mk u : Jₛ) = 1 →
        ∀ f : ℬ(Aₛ), T (schwartzBruhatUnitTranslate u f) = T f := by
  constructor
  · rintro ⟨T, rfl⟩ u hu f
    obtain ⟨γ, rfl⟩ := (sIdeleQuotient_mk_eq_one F S u).mp hu
    have hd := sLocalThetaDifferenceSpan_le_ker (F := F) (S := S)
      (Submodule.subset_span (Set.mem_range_self (γ, f)))
    exact (thetaTranspose_apply_eq_mul_of_map_eq (E := ℬ(Aₛ)) (sLocalAdelicTheta F S) T 1
      ((LinearMap.sub_mem_ker_iff.mp hd).symm.trans (one_smul ℂ _).symm)).trans (one_mul _)
  · intro h
    apply (mem_range_thetaTranspose_iff (Kₛ) T).mpr
    rw [← sLocalThetaKernel_eq_closure]
    refine thetaTranspose_vanishes_on_closedSpan T _ ?_
    rintro ⟨u, f⟩
    have hu : (QuotientGroup.mk ((sUnitEmbedding F S) u) : Jₛ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        ⟨Units.map (integralAdeleDiagonal F S).toMonoidHom u, ⟨u, rfl⟩, Units.ext rfl⟩
    exact (map_sub T _ _).trans (sub_eq_zero.mpr (h ((sUnitEmbedding F S) u) hu f).symm)

/-- Global theta of a unit translate is theta at the inversely translated idele class. -/
private theorem globalTheta_unitTranslate_apply (g : IdeleGroup (𝓞 F) F) (f : ℬ(𝔸[F]))
    (a : C𝔽) :
    adelicTheta (schwartzBruhatUnitTranslate g f) a = adelicTheta f ((QuotientGroup.mk g)⁻¹ * a) := by
  induction a using QuotientGroup.induction_on with | H x => ?_
  change _ = adelicTheta f (QuotientGroup.mk (g⁻¹ * x))
  rw [adelicTheta_mk (schwartzBruhatUnitTranslate g f) x, adelicTheta_mk f (g⁻¹ * x)]
  exact tsum_congr fun t ↦ congrArg (fun y ↦ f (Multiplicative.ofAdd y))
    (mul_left_comm g.inv (algebraMap F 𝔸[F] (t : F)) x.val)

/-- The homogeneous global theta transform multiplies by `ω g` under a unit translate
representing `g`. -/
private theorem homogeneousTheta_unitTranslate (ω : PontryaginDual (m𝔽).ker) (g : (m𝔽).ker)
    (u : IdeleGroup (𝓞 F) F) (hu : QuotientGroup.mk u = g.val) (f : ℬ(𝔸[F])) :
    homogeneousAdelicThetaLinearMap F ω (schwartzBruhatUnitTranslate u f) =
      (ω g : ℂ) • homogeneousAdelicThetaLinearMap F ω f := by
  refine ContinuousMap.ext fun x ↦ ?_
  refine Eq.trans ?_ ((homogeneousAdelicTheta_homogeneous ω f g x).trans
    ((ContinuousMap.smul_apply (ω g : ℂ) (homogeneousAdelicThetaLinearMap F ω f) x).trans
      (smul_eq_mul _ _)).symm)
  change homogeneousAdelicTheta ω (schwartzBruhatUnitTranslate u f) x =
    homogeneousAdelicTheta ω f (g.val⁻¹ * x)
  refine congrArg (MeasureTheory.integral _) (funext fun h ↦ ?_)
  refine congrArg (· * (ω h : ℂ)) ((globalTheta_unitTranslate_apply u f _).trans ?_)
  rw [hu, mul_left_comm]

/-- Paper: Theorem 4.5.3.4(1), p. 238.
A distribution lies in the homogeneous transpose range exactly when it has the given
weight on all lifts of norm-one classes. Lifts of the identity give arithmetic invariance. -/
theorem globalHomogeneousThetaTranspose_homogeneous (ω : PontryaginDual (m𝔽).ker)
    (T : D(ℬ(𝔸[F]))) :
    T ∈ Set.range (pull(K𝔽ω(ω))) ↔
      ∀ (g : (m𝔽).ker) (u : IdeleGroup (𝓞 F) F), (QuotientGroup.mk u : C𝔽) = g.val →
        ∀ f : ℬ(𝔸[F]), T (schwartzBruhatUnitTranslate u f) = (ω g : ℂ) * T f := by
  constructor
  · rintro ⟨T, rfl⟩ g u hu f
    with_reducible_and_instances
      exact thetaTranspose_apply_eq_mul_of_map_eq (E := ℬ(𝔸[F])) (homogeneousAdelicThetaLinearMap F ω)
        T (ω g : ℂ) (homogeneousTheta_unitTranslate ω g u hu f)
  · intro h
    apply (mem_range_thetaTranspose_iff (K𝔽ω(ω)) T).mpr
    rw [← globalHomogeneousThetaKernel_eq_closure ω]
    refine thetaTranspose_vanishes_on_closedSpan T _ ?_
    rintro ⟨u, f⟩
    let g : (m𝔽).ker := ⟨QuotientGroup.mk u.val, u.property⟩
    exact thetaTranspose_apply_twistedDifference T (ω g) (h g u.val rfl f)

/-- Global theta is invariant under translation by a principal-class unit. -/
private theorem globalTheta_unitTranslate_of_mk_eq_one (u : IdeleGroup (𝓞 F) F)
    (hu : (QuotientGroup.mk u : C𝔽) = 1) (f : ℬ(𝔸[F])) :
    adelicThetaLinearMap F (schwartzBruhatUnitTranslate u f) = adelicThetaLinearMap F f := by
  refine ContinuousMap.ext fun a ↦ ?_
  change adelicTheta (schwartzBruhatUnitTranslate u f) a = adelicTheta f a
  refine (globalTheta_unitTranslate_apply u f a).trans ?_
  have ha : (QuotientGroup.mk u : C𝔽)⁻¹ * a = a := by rw [hu, inv_one, one_mul]
  exact congrArg (adelicTheta f) ha

/-- Paper: Theorem 4.5.3.4(2), p. 238.
The range of the transpose consists exactly of the arithmetic-invariant distributions. -/
theorem globalThetaTranspose_invariant (T : D(ℬ(𝔸[F]))) :
    T ∈ Set.range (pull(K𝔽)) ↔
      ∀ u : IdeleGroup (𝓞 F) F, (QuotientGroup.mk u : C𝔽) = 1 →
        ∀ f : ℬ(𝔸[F]), T (schwartzBruhatUnitTranslate u f) = T f := by
  constructor
  · rintro ⟨T, rfl⟩ u hu f
    have he := globalTheta_unitTranslate_of_mk_eq_one u hu f
    with_reducible_and_instances
      exact (thetaTranspose_apply_eq_mul_of_map_eq (E := ℬ(𝔸[F])) (adelicThetaLinearMap F) T 1
        (he.trans (one_smul ℂ _).symm)).trans (one_mul _)
  · intro h
    apply (mem_range_thetaTranspose_iff (K𝔽) T).mpr
    rw [← globalThetaKernel_eq_closure]
    refine thetaTranspose_vanishes_on_closedSpan T _ ?_
    rintro ⟨u, f⟩
    have hu : (QuotientGroup.mk ((Units.map (algebraMap F 𝔸[F]).toMonoidHom) u) : C𝔽) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩
    exact (map_sub T _ _).trans (sub_eq_zero.mpr (h ((Units.map (algebraMap F 𝔸[F]).toMonoidHom) u) hu f).symm)

end RiemannMasullo
