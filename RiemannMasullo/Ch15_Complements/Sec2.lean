module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.FieldTheory.Finite.Extension
import RiemannMasullo.ForMathlib.NumberTheory.WeilBound.EtaleChart
import RiemannMasullo.ForMathlib.AlgebraicGeometry.CurvePoints

/-!
# §15.2. The case of global function fields of positive characteristic

The Euler product (15.2.0.1) runs over all closed points of a smooth projective
geometrically connected curve over a finite field. Pages 613–615 compare the
poles of its finite partial products and the multiplicities of its zeta zeros.
-/

@[expose] public section

namespace RiemannMasullo

open AlgebraicGeometry CategoryTheory

universe u

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}

/-- Paper: (15.2.0.1), p. 625. The local factor at a closed point, in the
complex parameter on the covering plane. -/
noncomputable def curveZetaEulerFactor (x : closedPoints X) (s : ℂ) : ℂ :=
  (1 - (Nat.card (X.residueField x.val) : ℂ) ^ (-s))⁻¹

/-- Paper: (15.2.0.1), p. 625. On the half-plane of absolute convergence,
the zeta function is the product of the local factors over all closed points. -/
noncomputable def curveZetaEulerProduct (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (s : {s : ℂ // 1 < s.re}) : ℂ :=
  ∏' x : closedPoints X, curveZetaEulerFactor x s.val

/-- Paper: §15.2, p. 625. The residue field at a closed point has cardinality
`q^deg(x)`, where the degree is taken for the field map induced by the curve's
structure morphism. See Stichtenoth, *Algebraic Function Fields and Codes*,
2nd ed., §1.1 for the degree of a place. -/
theorem curveZeta_residueField_card (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (x : closedPoints X) :
    letI := (Spec.preimage (X.fromSpecResidueField x.val ≫ f)).hom.toAlgebra
    Nat.card (X.residueField x.val) = Nat.card k ^ Module.finrank k (X.residueField x.val) := by
  let φ := Spec.preimage (X.fromSpecResidueField x.val ≫ f)
  let := φ.hom.toAlgebra
  have hclosed : IsClosed ({x.val} : Set X) := x.property
  have : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp hclosed
  have hfiniteType : LocallyOfFiniteType (Spec.map φ) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType k (X.residueField x.val) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hfiniteType
  have : Module.Finite k (X.residueField x.val) := finite_of_finite_type_of_isJacobsonRing k _
  exact Module.natCard_eq_pow_finrank (K := k) (V := X.residueField x.val)

/-- The residue field of a closed point of a curve over a finite field is a finite extension
of the base field, so its cardinality is a positive power of `Nat.card k`. -/
private theorem closedPoint_residueField_card_pow (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] {x : X} (hx : x ∈ closedPoints X) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.card (X.residueField x) = Nat.card k ^ m := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth (f := f) (n := 1)
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hclosed : IsClosed ({x} : Set X) := hx
  have h1 : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    (isClosed_singleton_iff_locallyOfFiniteType (X := X)).mp hclosed
  have h2 : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.homEquiv.symm.surjective (X.fromSpecResidueField x ≫ f)
  have h2' : LocallyOfFiniteType (Spec.homEquiv.symm φ) := hφ ▸ h2
  have h3 : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp h2'
  algebraize [φ.hom]
  haveI : Algebra.FiniteType k (X.residueField x) := h3
  haveI : Module.Finite k (X.residueField x) :=
    finite_of_finite_type_of_isJacobsonRing k (X.residueField x)
  haveI : Finite (X.residueField x) := Module.finite_of_finite k (M := X.residueField x)
  have hcard : Nat.card (X.residueField x) = Nat.card k ^ Module.finrank k (X.residueField x) :=
    Module.natCard_eq_pow_finrank (K := k) (V := X.residueField x)
  refine ⟨Module.finrank k (X.residueField x), ?_, hcard⟩
  haveI : Fintype k := Fintype.ofFinite k
  haveI : Fintype (X.residueField x) := Fintype.ofFinite _
  have hq : 2 ≤ Nat.card k := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hc : 2 ≤ Nat.card (X.residueField x) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  by_contra hlt
  have h0 : Module.finrank k (X.residueField x) = 0 := by omega
  rw [h0, pow_zero] at hcard
  omega

section

open Polynomial

/-- A ring hom out of a finite field is determined by the image of a generator of the unit
group, which is a root of `X ^ q - X`; so there are at most `q` of them. -/
private theorem curveZetaEulerFactor_card_ringHom_finiteField_le {K F : Type*} [Field K]
    [Finite K] [Field F] :
    Nat.card (K →+* F) ≤ Nat.card K := by
  classical
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  set q := Fintype.card K with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set P : F[X] := X ^ q - X with hP
  have hPdeg : P.natDegree = q := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt (by simp [hq1]), natDegree_X_pow]
  have hP0 : P ≠ 0 := fun h ↦ by
    rw [h, natDegree_zero] at hPdeg
    omega
  let e : (K →+* F) → {x : F // x ∈ P.roots.toFinset} := fun φ ↦ ⟨φ (γ : K), by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP, eval_sub, eval_pow, eval_X,
      ← map_pow, hq, FiniteField.pow_card, sub_self]⟩
  have he : Function.Injective e := by
    intro φ ψ h
    have h1 : φ (γ : K) = ψ (γ : K) := congrArg Subtype.val h
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨n, hn⟩ := hγ (Units.mk0 x hx)
      have hn' : (γ ^ n : Kˣ) = Units.mk0 x hx := hn
      have : x = ((γ ^ n : Kˣ) : K) := by rw [hn']; rfl
      rw [this, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, h1]
  calc Nat.card (K →+* F) ≤ Nat.card {x : F // x ∈ P.roots.toFinset} :=
        Nat.card_le_card_of_injective e he
    _ = P.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = Nat.card K := by rw [hPdeg, hq, Nat.card_eq_fintype_card]

/-- Ring homs from a polynomial ring in at most one variable over a finite field into a field
with `Q` elements number at most `#K * Q`. -/
private theorem curveZetaEulerFactor_card_ringHom_mvPolynomial_le {K F : Type*} [Field K]
    [Finite K] [Field F]
    [Finite F] {s : ℕ} (hs : s ≤ 1) :
    Finite (MvPolynomial (Fin s) K →+* F) ∧
      Nat.card (MvPolynomial (Fin s) K →+* F) ≤ Nat.card K * Nat.card F := by
  have hinj : Function.Injective (fun ψ : MvPolynomial (Fin s) K →+* F ↦
      (ψ.comp MvPolynomial.C, fun i ↦ ψ (MvPolynomial.X i))) := by
    intro ψ χ h
    simp only [Prod.mk.injEq, funext_iff] at h
    exact MvPolynomial.ringHom_ext (fun c ↦ by simpa using congrArg (· c) h.1) h.2
  have : Finite (K →+* F) := Finite.of_injective _ DFunLike.coe_injective
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  calc Nat.card (MvPolynomial (Fin s) K →+* F)
      ≤ Nat.card ((K →+* F) × (Fin s → F)) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.card (K →+* F) * Nat.card F ^ s := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    _ ≤ Nat.card K * Nat.card F := by
        gcongr
        · exact curveZetaEulerFactor_card_ringHom_finiteField_le
        · have : 0 < Nat.card F := Nat.card_pos
          interval_cases s <;> simp; omega

/-- Ring homs from a finite-type algebra over a finite field that is integral over a polynomial
ring in at most one variable into a finite field with `Q` elements number `O(Q)`. -/
private theorem curveZetaEulerFactor_card_ringHom_le_of_isIntegral {K S : Type*} [Field K]
    [Finite K] [CommRing S]
    [Algebra K S] [Algebra.FiniteType K S] {s : ℕ} (hs : s ≤ 1)
    (g : MvPolynomial (Fin s) K →ₐ[K] S) (hg : g.IsIntegral) :
    ∃ C : ℕ, ∀ (F : Type*) [Field F] [Finite F],
      Finite (S →+* F) ∧ Nat.card (S →+* F) ≤ C * Nat.card F := by
  classical
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := K) (A := S)
  choose p hpm hp using fun a : G ↦ hg (a : S)
  refine ⟨Nat.card K * ∏ a : G, (p a).natDegree, fun F _ _ ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := curveZetaEulerFactor_card_ringHom_mvPolynomial_le (K := K) (F := F) hs
  let M := MvPolynomial (Fin s) K
  let R : (M →+* F) → G → Finset F := fun ψ a ↦ ((p a).map ψ).roots.toFinset
  let T := Σ ψ : (M →+* F), (Π a : G, {x : F // x ∈ R ψ a})
  let e : (S →+* F) → T :=
    fun φ ↦ ⟨φ.comp g.toRingHom, fun a ↦ ⟨φ a, by
      have hne : (p a).map (φ.comp g.toRingHom) ≠ 0 := ((hpm a).map _).ne_zero
      simp only [R, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_map]
      rw [← hom_eval₂, hp a, map_zero]⟩⟩
  have he : Function.Injective e := by
    intro φ ψ h
    have h1 : φ.comp g.toRingHom = ψ.comp g.toRingHom := congrArg Sigma.fst h
    have h2 : ∀ a : G, φ a = ψ a := fun a ↦ congrArg (fun σ : T ↦ (σ.2 a).val) h
    have hK : ∀ c : K, φ (algebraMap K S c) = ψ (algebraMap K S c) := by
      intro c
      have := congrArg (fun χ : M →+* F ↦ χ (MvPolynomial.C c)) h1
      simpa [M] using this
    have key : ∀ x ∈ Algebra.adjoin K (G : Set S), φ x = ψ x := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact h2 ⟨x, hx⟩
      | algebraMap c => exact hK c
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    exact RingHom.ext fun x ↦ key x (hG ▸ Algebra.mem_top)
  let : Fintype (M →+* F) := Fintype.ofFinite _
  refine ⟨Finite.of_injective e he, ?_⟩
  have hR : ∀ ψ a, (R ψ a).card ≤ (p a).natDegree := fun ψ a ↦
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((hpm a).natDegree_map ψ).le)
  calc Nat.card (S →+* F) ≤ Nat.card T := Nat.card_le_card_of_injective e he
    _ = ∑ ψ : M →+* F, ∏ a : G, (R ψ a).card := by
        simp only [T, Nat.card_sigma, Nat.card_pi, Nat.card_eq_finsetCard]
    _ ≤ ∑ _ψ : M →+* F, ∏ a : G, (p a).natDegree :=
        Finset.sum_le_sum fun ψ _ ↦ Finset.prod_le_prod fun a _ ↦ hR ψ a
    _ = Nat.card (M →+* F) * ∏ a : G, (p a).natDegree := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    _ ≤ Nat.card K * Nat.card F * ∏ a : G, (p a).natDegree := by gcongr
    _ = _ := by ring

/-- A quasi-finite algebra has Krull dimension at most that of the base. -/
private theorem curveZetaEulerFactor_ringKrullDim_le_of_quasiFinite {R S : Type*} [CommRing R]
    [CommRing S]
    [Algebra R S] [Algebra.QuasiFinite R S] : ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (fun q : PrimeSpectrum S ↦ PrimeSpectrum.comap (algebraMap R S) q) fun a b hab ↦ ?_
  have hle : a.asIdeal ≤ b.asIdeal := hab.le
  refine lt_of_le_of_ne (show a.asIdeal.comap (algebraMap R S) ≤ b.asIdeal.comap _ from
    Ideal.comap_mono hle) fun h ↦ hab.ne ?_
  ext1
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) a.asIdeal b.asIdeal hle
    (congrArg PrimeSpectrum.asIdeal h)

/-- An injective integral extension has Krull dimension at least that of the base. -/
private theorem curveZetaEulerFactor_ringKrullDim_le_of_isIntegral_of_injective {R S : Type*}
    [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (h : Function.Injective (algebraMap R S)) : ringKrullDim R ≤ ringKrullDim S := by
  refine iSup_le fun l ↦ ?_
  obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
    (⊥ : Ideal S) (by
      intro x hx
      have : algebraMap R S x = 0 := hx
      rw [h (this.trans (map_zero _).symm)]
      exact zero_mem _)
  have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

/-- A standard smooth algebra of relative dimension one over a field has Krull dimension at
most one: it is etale, hence quasi-finite, over a polynomial ring in one variable. -/
private theorem curveZetaEulerFactor_ringKrullDim_le_one_of_isStandardSmoothOfRelativeDimension_one
    {K S : Type*}
    [Field K] [CommRing S] [Algebra K S] [Algebra.IsStandardSmoothOfRelativeDimension 1 K S] :
    ringKrullDim S ≤ 1 := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K S
  algebraize [g.toRingHom]
  have h1 :=
    curveZetaEulerFactor_ringKrullDim_le_of_quasiFinite (R := MvPolynomial (Fin 1) K) (S := S)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    at h1
  simpa using h1

/-- Ring homs from a standard smooth algebra of relative dimension one over a finite field into
a finite field with `Q` elements number `O(Q)`. -/
private theorem curveZetaEulerFactor_card_ringHom_le_of_isStandardSmoothOfRelativeDimension_one
    {K S : Type*}
    [Field K] [Finite K] [CommRing S] [Algebra K S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K S] :
    ∃ C : ℕ, ∀ (F : Type*) [Field F] [Finite F],
      Finite (S →+* F) ∧ Nat.card (S →+* F) ≤ C * Nat.card F := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · refine ⟨0, fun F _ _ ↦ ?_⟩
    have : IsEmpty (S →+* F) := ⟨fun φ ↦ one_ne_zero (φ.map_one.symm.trans
        (by rw [Subsingleton.elim (1 : S) 0, map_zero]))⟩
    exact ⟨inferInstance, by simp⟩
  have : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg K S
  have hdim :=
    curveZetaEulerFactor_ringKrullDim_le_one_of_isStandardSmoothOfRelativeDimension_one
      (K := K) (S := S)
  algebraize [g.toRingHom]
  have h2 := curveZetaEulerFactor_ringKrullDim_le_of_isIntegral_of_injective
    (R := MvPolynomial (Fin s) K) (S := S)
    hginj
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    at h2
  have hs : s ≤ 1 := by
    have := h2.trans hdim
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at this
    exact_mod_cast this
  exact curveZetaEulerFactor_card_ringHom_le_of_isIntegral hs g hgint

end

/-- On an affine open `U`, a morphism from the spectrum of a field `K` into `U` is determined by
the ring hom `Γ(X, U) → K` it induces. -/
private theorem curveZetaEulerFactor_specHom_affineOpen_injective (U : X.Opens)
    (hU : IsAffineOpen U) (K : Type u) [Field K] :
    ∃ e : (Spec (.of K) ⟶ ↑U) → (Γ(X, U) →+* K), Function.Injective e :=
  ⟨fun φ ↦ (Spec.homEquiv (φ ≫ hU.isoSpec.hom)).hom, fun φ ψ h ↦ by
    have h2 := Spec.homEquiv.injective (CommRingCat.Hom.ext h)
    have := congrArg (fun t ↦ t ≫ hU.isoSpec.inv) h2
    simpa [Category.assoc] using this⟩

/-- On a standard smooth chart of relative dimension one over the base field, the ring homs
from the sections into a finite field with `Q` elements number `O(Q)`. -/
private theorem curveZetaEulerFactor_card_ringHom_chart (f : X ⟶ Spec (.of k))
    {U : (Spec (.of k)).Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (hU : U = ⊤)
    (hf : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension 1) :
    ∃ C : ℕ, ∀ (K : Type u) [Field K] [Finite K],
      Finite (Γ(X, V) →+* K) ∧ Nat.card (Γ(X, V) →+* K) ≤ C * Nat.card K := by
  subst hU
  let φ : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have hfield : IsField Γ(Spec (.of k), ⊤) := φ.toMulEquiv.isField (Field.toIsField k)
  let : Field Γ(Spec (.of k), ⊤) := hfield.toField
  have : Finite Γ(Spec (.of k), ⊤) := Finite.of_injective φ φ.injective
  algebraize [(f.appLE ⊤ V e).hom]
  obtain ⟨C, hC⟩ :=
    curveZetaEulerFactor_card_ringHom_le_of_isStandardSmoothOfRelativeDimension_one
      (K := Γ(Spec (.of k), ⊤)) (S := Γ(X, V))
  exact ⟨C, fun K _ _ ↦ hC K⟩

/-- A smooth quasi-compact curve over a finite field has `O(Q)` points with values in a finite
field with `Q` elements. -/
private theorem curveZetaEulerFactor_card_specHom_le (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [QuasiCompact f] :
    ∃ C : ℕ, ∀ (K : Type u) [Field K] [Finite K],
      Finite (Spec (.of K) ⟶ X) ∧ Nat.card (Spec (.of K) ⟶ X) ≤ C * Nat.card K := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hpick : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ C : ℕ,
      ∀ (K : Type u) [Field K] [Finite K],
        Finite (Γ(X, V) →+* K) ∧ Nat.card (Γ(X, V) →+* K) ≤ C * Nat.card K := by
    intro x
    obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
    have hUtop : U = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      rw [Subsingleton.elim y (f x)]
      exact e hx
    exact ⟨V, hV, hx, curveZetaEulerFactor_card_ringHom_chart f e hUtop hf⟩
  choose V hV hxV C hC using hpick
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (s := Set.univ)
    (U := fun x : X => (V x : Set X)) (fun x => (V x).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hxV y⟩)
  have hcover : ∀ y : X, ∃ x : X, x ∈ t ∧ y ∈ V x := by
    intro y
    have h := ht (Set.mem_univ y)
    simpa using h
  refine ⟨∑ i ∈ t, C i, fun K _ _ ↦ ?_⟩
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have key : ∀ h : Spec (.of K) ⟶ X,
      ∃ (i : t) (h' : Spec (.of K) ⟶ ↑(V (i : X))), h' ≫ (V (i : X)).ι = h := by
    intro h
    obtain ⟨x, hx, hmem⟩ := hcover (h pt)
    have hrange : Set.range ⇑h ⊆ Set.range ⇑(V x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro y ⟨z, rfl⟩
      rw [Subsingleton.elim z pt]
      exact hmem
    exact ⟨⟨x, hx⟩, IsOpenImmersion.lift (V x).ι h hrange,
      IsOpenImmersion.lift_fac (V x).ι h hrange⟩
  let F : (Spec (.of K) ⟶ X) → Σ i : t, (Spec (.of K) ⟶ ↑(V (i : X))) :=
    fun h => ⟨(key h).choose, (key h).choose_spec.choose⟩
  have Ffac : ∀ h, (F h).2 ≫ (V ((F h).1 : X)).ι = h :=
    fun h => (key h).choose_spec.choose_spec
  have hF : Function.Injective F := by
    intro a b hab
    have h1 := Ffac a
    have h2 := Ffac b
    rw [hab] at h1
    exact h1.symm.trans h2
  choose E hE using fun i : t ↦ curveZetaEulerFactor_specHom_affineOpen_injective
    (V (i : X)) (hV i) K
  have hG : Function.Injective (@Sigma.map t t (fun i ↦ Spec (.of K) ⟶ ↑(V (i : X)))
      (fun i ↦ Γ(X, V (i : X)) →+* K) id E ∘ F) :=
    (Function.Injective.sigma_map (fun _ _ h ↦ h) hE).comp hF
  have : ∀ i : t, Finite (Γ(X, V (i : X)) →+* K) := fun i ↦ (hC i K).1
  refine ⟨Finite.of_injective _ hG, ?_⟩
  calc Nat.card (Spec (.of K) ⟶ X)
      ≤ Nat.card (Σ i : t, (Γ(X, V (i : X)) →+* K)) := Nat.card_le_card_of_injective _ hG
    _ = ∑ i : t, Nat.card (Γ(X, V (i : X)) →+* K) := Nat.card_sigma
    _ ≤ ∑ i : t, C i * Nat.card K := Finset.sum_le_sum fun i _ ↦ (hC i K).2
    _ = (∑ i ∈ t, C i) * Nat.card K := by
        rw [Finset.sum_coe_sort t (fun i ↦ C i * Nat.card K), Finset.sum_mul]

/-- The closed points of degree `m` of a smooth proper curve over `k` number `O(q ^ m)`. -/
private theorem curveZetaEulerFactor_closedPointsOfDegree_le (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] :
    ∃ C : ℕ, ∀ m : ℕ,
      {x : X | x ∈ closedPoints X ∧ Nat.card (X.residueField x) = Nat.card k ^ m}.Finite ∧
      {x : X | x ∈ closedPoints X ∧ Nat.card (X.residueField x) = Nat.card k ^ m}.ncard ≤
        C * Nat.card k ^ m := by
  obtain ⟨C, hC⟩ := curveZetaEulerFactor_card_specHom_le f
  refine ⟨C, fun m ↦ ?_⟩
  set S : Set X := {x : X | x ∈ closedPoints X ∧
    Nat.card (X.residueField x) = Nat.card k ^ m} with hSdef
  rcases S.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · rw [hempty]
    simp
  · obtain ⟨-, hx₀card⟩ := hx₀
    have hK0 : Nat.card (X.residueField x₀) ≠ 0 := by
      rw [hx₀card]
      exact pow_ne_zero _ (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
    have : Finite (X.residueField x₀) := (Nat.card_ne_zero.mp hK0).2
    have : Fintype (X.residueField x₀) := Fintype.ofFinite _
    obtain ⟨hfin, hcard⟩ := hC (X.residueField x₀)
    let pt : ↥(Spec (.of (↥(X.residueField x₀)))) := default
    have hsub : S ⊆ Set.range (fun h : Spec (.of (↥(X.residueField x₀))) ⟶ X => h pt) := by
      rintro x ⟨-, hxcard⟩
      have hx0 : Nat.card (X.residueField x) ≠ 0 := by
        rw [hxcard]
        exact pow_ne_zero _ (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
      have : Finite (X.residueField x) := (Nat.card_ne_zero.mp hx0).2
      have : Fintype (X.residueField x) := Fintype.ofFinite _
      have hc : Fintype.card (X.residueField x) = Fintype.card (X.residueField x₀) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hxcard, hx₀card]
      let e : (X.residueField x) ≃+* (X.residueField x₀) := FiniteField.ringEquivOfCardEq hc
      refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecResidueField x, ?_⟩
      exact Scheme.fromSpecResidueField_apply x _
    refine ⟨(Set.finite_range _).subset hsub, ?_⟩
    calc S.ncard ≤ (Set.range (fun h : Spec (.of (↥(X.residueField x₀))) ⟶ X => h pt)).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ Nat.card (Spec (.of (↥(X.residueField x₀))) ⟶ X) := by
          rw [← Set.image_univ, ← Set.ncard_univ]
          exact Set.ncard_image_le Set.finite_univ
      _ ≤ C * Nat.card (X.residueField x₀) := hcard
      _ = C * Nat.card k ^ m := by rw [hx₀card]

/-- A sum `∑ r ^ deg x` converges when the fibres of `deg` have `O(q ^ m)` elements and
`q r < 1`. -/
private theorem curveZetaEulerFactor_summable_pow_deg {ι : Type*} (deg : ι → ℕ) (C q r : ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hqr : q * r < 1)
    (hcard : ∀ (T : Finset ι) (m : ℕ), ((T.filter (deg · = m)).card : ℝ) ≤ C * q ^ m) :
    Summable (fun x ↦ r ^ deg x) := by
  classical
  have hgeo : Summable (fun m : ℕ ↦ (q * r) ^ m) :=
    summable_geometric_of_lt_one (by positivity) hqr
  refine summable_of_sum_le (c := C * ∑' m : ℕ, (q * r) ^ m) (fun _ ↦ by positivity) fun T ↦ ?_
  rw [Finset.sum_comp (fun m ↦ r ^ m) deg]
  have hC : 0 ≤ C := by
    have := hcard ∅ 0
    simpa using this
  calc ∑ m ∈ T.image deg, (T.filter (deg · = m)).card • r ^ m
      ≤ ∑ m ∈ T.image deg, C * (q * r) ^ m := Finset.sum_le_sum fun m _ ↦ by
        rw [nsmul_eq_mul, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcard T m) (by positivity)
    _ = C * ∑ m ∈ T.image deg, (q * r) ^ m := by rw [Finset.mul_sum]
    _ ≤ C * ∑' m : ℕ, (q * r) ^ m :=
        mul_le_mul_of_nonneg_left (hgeo.sum_le_tsum _ fun _ _ ↦ by positivity) hC

/-- `‖(1 - u)⁻¹ - 1‖ ≤ 2 ‖u‖` when `‖u‖ ≤ 1/2`. -/
private theorem curveZetaEulerFactor_norm_inv_one_sub_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u)⁻¹ - 1‖ ≤ 2 * ‖u‖ := by
  have h1 : 1 / 2 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    simp only [norm_one] at this
    linarith
  have hne : (1 - u) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  rw [show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp; ring, norm_div,
    div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg u]

/-- Paper: (15.2.0.1), p. 625. The product converges absolutely on its
half-plane of definition. -/
theorem summable_curveZetaEulerFactor_sub_one (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (s : {s : ℂ // 1 < s.re}) :
    Summable (fun x : closedPoints X ↦ ‖curveZetaEulerFactor x s.val - 1‖) := by
  obtain ⟨C, hC⟩ := curveZetaEulerFactor_closedPointsOfDegree_le f
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  set q : ℝ := (Nat.card k : ℝ) with hqdef
  have hq2 : (2 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set σ := s.val.re with hσdef
  have hσ : 1 < σ := s.2
  choose deg hdeg1 hdeg using fun x : closedPoints X ↦ closedPoint_residueField_card_pow f x.2
  set r : ℝ := q ^ (-σ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hqr : q * r < 1 := by
    have : q * r = q ^ (1 - σ) := by
      rw [hrdef, Real.rpow_sub hq0, Real.rpow_one, Real.rpow_neg hq0.le, div_eq_mul_inv]
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hsum : Summable (fun x : closedPoints X ↦ r ^ deg x) := by
    refine curveZetaEulerFactor_summable_pow_deg deg C q r hr0 hq0.le hqr fun T m ↦ ?_
    obtain ⟨hfin, hle⟩ := hC m
    have h1 : (T.filter (deg · = m)).card ≤ {x : X | x ∈ closedPoints X ∧
        Nat.card (X.residueField x) = Nat.card k ^ m}.ncard := by
      rw [← Finset.card_map (Function.Embedding.subtype _), ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ hfin
      intro y hy
      simp only [Finset.coe_map, Function.Embedding.subtype_apply, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter] at hy
      obtain ⟨x, ⟨-, hxm⟩, rfl⟩ := hy
      exact ⟨x.2, hxm ▸ hdeg x⟩
    have h2 : ((T.filter (deg · = m)).card : ℝ) ≤ ((C * Nat.card k ^ m : ℕ) : ℝ) := by
      exact_mod_cast h1.trans hle
    simpa [hqdef] using h2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hsum.mul_left 2)
  have hN : (Nat.card (X.residueField x.val) : ℝ) = q ^ deg x := by
    rw [hdeg x, hqdef]
    push_cast
    rfl
  have hNpos : 0 < Nat.card (X.residueField x.val) := by
    rw [hdeg x]
    positivity
  have hnorm : ‖(Nat.card (X.residueField x.val) : ℂ) ^ (-s.val)‖ = r ^ deg x := by
    rw [Complex.norm_natCast_cpow_of_pos hNpos, Complex.neg_re, hN, hrdef,
      ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hq0.le, mul_comm]
  have hhalf : r ^ deg x ≤ 1 / 2 := by
    have hr1 : r ≤ 1 / 2 := by
      rw [hrdef]
      calc q ^ (-σ) ≤ q ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = q⁻¹ := Real.rpow_neg_one q
        _ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hq2
    calc r ^ deg x ≤ r ^ 1 :=
          pow_le_pow_of_le_one hr0 (hr1.trans (by norm_num)) (hdeg1 x)
      _ ≤ 1 / 2 := by rw [pow_one]; exact hr1
  show ‖(1 - (Nat.card (X.residueField x.val) : ℂ) ^ (-s.val))⁻¹ - 1‖ ≤ 2 * r ^ deg x
  rw [← hnorm]
  exact curveZetaEulerFactor_norm_inv_one_sub_sub_one_le (hnorm ▸ hhalf)

/-- Paper: (15.2.0.1), p. 625. On `Re(s) > 1` the finite products over closed
points converge to the zeta Euler product. -/
theorem hasProd_curveZetaEulerProduct (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (s : {s : ℂ // 1 < s.re}) :
    HasProd (fun x : closedPoints X ↦ curveZetaEulerFactor x s.val)
      (curveZetaEulerProduct f s) := by
  have h := Complex.multipliable_one_add_of_summable
    (summable_curveZetaEulerFactor_sub_one f s).of_norm
  simp only [add_sub_cancel] at h
  exact h.hasProd

/-- The order of `exp w - 1` at a point where `exp w = 1` is `1`. -/
private lemma meromorphicOrderAt_exp_sub_one (w : ℂ) (hw : Complex.exp w = 1) :
    meromorphicOrderAt (fun s : ℂ => Complex.exp s - 1) w = 1 := by
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := fun x : ℂ => x)
    (g := fun s : ℂ => Complex.exp s - 1) (x := w)
    (analyticAt_cexp.sub analyticAt_const) (by simp [Complex.deriv_exp, hw])
  simp only [Function.comp_def] at hcomp
  rw [hcomp, show Complex.exp w - 1 = 0 from by rw [hw]; ring]
  exact meromorphicOrderAt_id (𝕜 := ℂ)

/-- The order of `1 - exp w` at a point where `exp w = 1` is `1`. -/
private lemma meromorphicOrderAt_one_sub_exp (w : ℂ) (hw : Complex.exp w = 1) :
    meromorphicOrderAt (fun s : ℂ => 1 - Complex.exp s) w = 1 := by
  have h := meromorphicOrderAt_exp_sub_one w hw
  have hneg : meromorphicOrderAt (fun s : ℂ => -(Complex.exp s - 1)) w = 1 := by
    rw [← meromorphicOrderAt_fun_neg (f := fun s : ℂ => Complex.exp s - 1) (x := w)]
    exact h
  rw [show (fun s : ℂ => 1 - Complex.exp s) = fun s : ℂ => -(Complex.exp s - 1) from by
    funext s; ring]
  exact hneg

/-- The reciprocal local factor `(1 - exp w)⁻¹` has a simple pole at `w`. -/
private lemma meromorphicOrderAt_one_sub_exp_inv (w : ℂ) (hw : Complex.exp w = 1) :
    meromorphicOrderAt (fun s : ℂ => (1 - Complex.exp s)⁻¹) w = -1 := by
  have h := meromorphicOrderAt_one_sub_exp w hw
  have hfun : (fun s : ℂ => (1 - Complex.exp s)⁻¹) = (fun s : ℂ => 1 - Complex.exp s)⁻¹ := rfl
  rw [hfun, meromorphicOrderAt_inv, h]

/-- Composing with the affine substitution `s ↦ -(s * L)` (`L ≠ 0`) transports the pole. -/
private lemma meromorphicOrderAt_one_sub_exp_inv_affine (L : ℝ) (hL : L ≠ 0) (z : ℂ)
    (hz : Complex.exp (-(z * (L : ℂ))) = 1) :
    meromorphicOrderAt (fun s : ℂ => (1 - Complex.exp (-(s * (L : ℂ))))⁻¹) z = -1 := by
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ)
    (f := fun s : ℂ => (1 - Complex.exp s)⁻¹) (g := fun s : ℂ => -(s * (L : ℂ))) (x := z)
    (by fun_prop) (by simp [hL])
  simp only [Function.comp_def] at h
  rw [h]
  exact meromorphicOrderAt_one_sub_exp_inv _ hz

/-- The complex power of a positive natural number, written through the exponential. -/
private lemma natCast_cpow_eq_exp (c : ℕ) (hc : c ≠ 0) (z : ℂ) :
    (c : ℂ) ^ (-z) = Complex.exp (-(z * (Real.log c : ℂ))) := by
  have hc0 : (c : ℂ) ≠ 0 := by simpa using hc
  rw [Complex.cpow_def_of_ne_zero hc0, Complex.natCast_log]
  ring_nf

/-- A single local factor `(1 - c ^ (-s))⁻¹` with `c ≥ 2` has a simple pole at every `z`
where `c ^ (-z) = 1`. -/
private lemma meromorphicOrderAt_cpow_factor (c : ℕ) (hc : 2 ≤ c) (z : ℂ)
    (hz : (c : ℂ) ^ (-z) = 1) :
    meromorphicOrderAt (fun s : ℂ => (1 - (c : ℂ) ^ (-s))⁻¹) z = -1 := by
  have hc0 : c ≠ 0 := by omega
  have hL : Real.log c ≠ 0 := by
    have h1 : (1 : ℝ) < c := by exact_mod_cast hc
    exact ne_of_gt (Real.log_pos h1)
  have hz' : Complex.exp (-(z * (Real.log c : ℂ))) = 1 := by
    rw [← natCast_cpow_eq_exp c hc0 z]
    exact hz
  have hfun : (fun s : ℂ => (1 - (c : ℂ) ^ (-s))⁻¹) =
      fun s : ℂ => (1 - Complex.exp (-(s * (Real.log c : ℂ))))⁻¹ := by
    funext s
    rw [natCast_cpow_eq_exp c hc0 s]
  rw [hfun]
  exact meromorphicOrderAt_one_sub_exp_inv_affine _ hL z hz'

section ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Paper: §15.2, p. 625. Projective space over the constant field, with its
structure morphism. The line is the target of the curve maps in this section. -/
noncomputable def curveZetaProjectiveSpace (k : Type u) [Field k] (n : ℕ) :
    Over (Spec (.of k)) :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0))))

/-- The last homogeneous coordinate maps to one, so these coordinates generate the unit ideal. -/
theorem curveZetaAffineChartPoint_map_irrelevant (k : Type u) [Field k] {R : Type u}
    [CommRing R] [Algebra k R] {n : ℕ} (a : Fin n → R) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    let coords := MvPolynomial.eval₂Hom (algebraMap k R) (Fin.snoc a 1)
    let g := (Scheme.ΓSpecIso (.of R)).inv.hom.comp coords
    (HomogeneousIdeal.irrelevant A).toIdeal.map g = ⊤ := by
  intro A coords g
  apply (Ideal.eq_top_iff_one _).2
  have h := HomogeneousIdeal.mem_irrelevant_of_mem A (by decide : 0 < 1)
    (MvPolynomial.isHomogeneous_X k (Fin.last n))
  have hm := Ideal.mem_map_of_mem g h
  simpa [g, coords, A] using hm

/-- The standard affine chart point with homogeneous coordinates
`[a₀ : … : aₙ₋₁ : 1]`, over any algebra of the constant field. -/
noncomputable def curveZetaAffineChartPoint (k : Type u) [Field k] {R : Type u}
    [CommRing R] [Algebra k R] {n : ℕ} (a : Fin n → R) :
    Spec (.of R) ⟶ (curveZetaProjectiveSpace k n).left :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let coords := MvPolynomial.eval₂Hom (algebraMap k R) (Fin.snoc a 1)
  Proj.fromOfGlobalSections A ((Scheme.ΓSpecIso (.of R)).inv.hom.comp coords)
    (curveZetaAffineChartPoint_map_irrelevant k a)

/-- The two homogeneous coordinates generate the homogeneous coordinate ring over degree zero. -/
private theorem curveZetaProjectiveLine_card_adjoin (k : Type u) [Field k] :
    let A := MvPolynomial.homogeneousSubmodule (Fin 2) k
    Algebra.adjoin (A 0) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) = ⊤ := by
  intro A
  let : IsScalarTower k (A 0) (MvPolynomial (Fin 2) k) :=
    IsScalarTower.of_algebraMap_eq' rfl
  apply Subalgebra.restrictScalars_injective k
  rw [Subalgebra.restrictScalars_top, ← top_le_iff, ← MvPolynomial.adjoin_range_X]
  exact Algebra.adjoin_le fun _ hx ↦ Algebra.subset_adjoin hx

open HomogeneousLocalization in
/-- In the chart with the `i`th coordinate invertible, the other coordinate ratio
determines a unique evaluation over the base field. -/
private theorem curveZetaProjectiveLine_card_eval (k : Type u) [Field k]
    (i j : Fin 2) (hij : i ≠ j) (a : k) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 2) k
    let x : Fin 2 → MvPolynomial (Fin 2) k := MvPolynomial.X
    let hx : ∀ l, x l ∈ A 1 := MvPolynomial.isHomogeneous_X k
    let c := (algebraMap (A 0) (Away A (x i))).comp (algebraMap k (A 0))
    ∃! r : Away A (x i) →+* k,
      r.comp c = RingHom.id k ∧ r (Away.isLocalizationElem (hx i) (hx j)) = a := by
  classical
  intro A x hx c
  let coordinates : Fin 2 → k := fun l ↦ if l = i then 1 else a
  let g := MvPolynomial.eval₂Hom (RingHom.id k) coordinates
  have hgi : g (x i) = 1 := by simp [g, x, coordinates]
  have hunit : IsUnit (g (x i)) := hgi ▸ isUnit_one
  let R := Away A (x i)
  let S := Localization.Away (x i)
  let lift : S →+* k := IsLocalization.Away.lift (x i) hunit
  let r : R →+* k := lift.comp (algebraMap R S)
  have hlift (p : MvPolynomial (Fin 2) k) : lift (algebraMap _ S p) = g p :=
    IsLocalization.Away.lift_eq (x i) hunit p
  have hconst : r.comp c = RingHom.id k := by
    ext b
    change lift (Localization.mk (MvPolynomial.C b) 1) = b
    rw [Localization.mk_eq_mk', IsLocalization.mk'_one, hlift]
    simp [g]
  let t : Fin 2 → R := fun l ↦ Away.isLocalizationElem (hx i) (hx l)
  let d : Submonoid.powers (x i) := ⟨x i, Submonoid.mem_powers _⟩
  have htval (l : Fin 2) : (t l).val = Localization.mk (x l) d := by
    simp [t, d, Away.val_mk]
  have ht_eval (l : Fin 2) : r (t l) = coordinates l := by
    change lift ((t l).val) = coordinates l
    rw [htval, Localization.mk_eq_mk']
    have h := congrArg lift (IsLocalization.mk'_spec S (x l) d)
    rw [map_mul] at h
    change lift (IsLocalization.mk' S (x l) _) * lift (algebraMap _ S (x i)) =
      lift (algebraMap _ S (x l)) at h
    rw [hlift, hlift, hgi, mul_one] at h
    simpa [g, x] using h
  refine ⟨r, ⟨hconst, ?_⟩, ?_⟩
  · simpa [coordinates, hij.symm] using ht_eval j
  intro s ⟨hs, hsj⟩
  have ht (l : Fin 2) : s (t l) = r (t l) := by
    by_cases hli : l = i
    · subst l
      have hti : t i = 1 := by
        apply (val_injective _)
        rw [htval, val_one]
        exact Localization.mk_self d
      rw [hti, map_one, map_one]
    · have htwo : ∀ l i j : Fin 2, i ≠ j → l ≠ i → l = j := by decide
      have hlj := htwo l i j hij hli
      subst l
      rw [hsj, ht_eval]
      simp [coordinates, hij.symm]
  have hcoeff (b : A 0) : s (algebraMap (A 0) R b) = r (algebraMap (A 0) R b) := by
    have hb : (b : MvPolynomial (Fin 2) k) ∈ (1 : Submodule k (MvPolynomial (Fin 2) k)) := by
      simpa only [A, MvPolynomial.homogeneousSubmodule_zero] using b.2
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hb
    have hab : algebraMap k (A 0) a = b := Subtype.ext ha
    rw [← hab]
    exact (RingHom.congr_fun hs a).trans (RingHom.congr_fun hconst a).symm
  ext z
  have hz : z ∈ Submodule.span (A 0) { Away.mk A (hx i) n (∏ l, x l ^ b l)
      (h ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun l _ ↦ hx l) |
        (n : ℕ) (b : Fin 2 → ℕ) (h : ∑ l, b l • (1 : ℕ) = n • 1) } := by
    rw [Away.span_mk_prod_pow_eq_top (hx i) x (curveZetaProjectiveLine_card_adjoin k)
      (fun _ ↦ 1) hx]
    trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, b, hb, rfl⟩ := hz
    have hprod : (∏ l, t l ^ b l) = Away.mk A (hx i) n (∏ l, x l ^ b l)
        (hb ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun l _ ↦ hx l) := by
      apply (val_injective _)
      change (algebraMap R S) (∏ l, t l ^ b l) = _
      have hval (z : R) : (algebraMap R S) z = z.val := rfl
      simp only [map_prod, map_pow]
      simp only [hval, htval, Away.val_mk]
      have hp (l : Fin 2) : Localization.mk (x l) d ^ b l =
          Localization.mk (x l ^ b l) (d ^ b l) := Localization.mk_pow _ _ _
      simp_rw [hp]
      rw [Localization.mk_prod]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Finset.prod_pow_eq_pow_sum]
      rw [show ∑ l, b l = n from by simpa using hb]
    rw [← hprod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [map_pow, map_pow, ht]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ heq₁ heq₂ => rw [map_add, map_add, heq₁, heq₂]
  | smul b z _ heq => rw [Algebra.smul_def, map_mul, map_mul, hcoeff, heq]

open HomogeneousLocalization in
/-- The rational points in either standard chart are parametrized by its coordinate ratio.
A point is also in the other chart exactly when that ratio is nonzero. -/
private theorem curveZetaProjectiveLine_card_chart (k : Type u) [Field k]
    (i j : Fin 2) (hij : i ≠ j) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 2) k
    let x : Fin 2 → MvPolynomial (Fin 2) k := MvPolynomial.X
    let L := curveZetaProjectiveSpace k 1
    let P := {p : Spec (.of k) ⟶ L.left // p ≫ L.hom = 𝟙 _}
    let chart (l : Fin 2) (p : P) := p.val default ∈ Proj.basicOpen A (x l)
    ∃ e : k ≃ {p : P // chart i p}, ∀ a, chart j (e a).val ↔ a ≠ 0 := by
  classical
  intro A x L P chart
  let hx : ∀ l, x l ∈ A 1 := MvPolynomial.isHomogeneous_X k
  let R := Away A (x i)
  let c : k →+* R := (algebraMap (A 0) R).comp (algebraMap k (A 0))
  let t : R := Away.isLocalizationElem (hx i) (hx j)
  let E := {r : R →+* k // r.comp c = RingHom.id k}
  let ratio (r : E) : k := r.val t
  have hratio : Function.Bijective ratio := by
    constructor
    · intro r s hrs
      obtain ⟨v, -, huniq⟩ := curveZetaProjectiveLine_card_eval k i j hij (ratio s)
      exact Subtype.ext ((huniq r.val ⟨r.property, hrs⟩).trans
        (huniq s.val ⟨s.property, rfl⟩).symm)
    · intro a
      obtain ⟨r, ⟨hr, hra⟩, -⟩ := curveZetaProjectiveLine_card_eval k i j hij a
      exact ⟨⟨r, hr⟩, hra⟩
  let ι := Proj.awayι A (x i) (hx i) Nat.one_pos
  let base : Proj A ⟶ Spec (.of k) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
  have hι : ι ≫ base = Spec.map (CommRingCat.ofHom c) := by
    dsimp only [base]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hbase (r : R →+* k) :
      (Spec.map (CommRingCat.ofHom r) ≫ ι) ≫ base = 𝟙 _ ↔ r.comp c = RingHom.id k := by
    rw [Category.assoc, hι, ← Spec.map_comp, ← Spec.map_id, Spec.map_injective.eq_iff]
    exact ⟨congrArg CommRingCat.Hom.hom, congrArg CommRingCat.ofHom⟩
  let point (r : E) : {p : P // chart i p} :=
    ⟨⟨Spec.map (CommRingCat.ofHom r.val) ≫ ι, (hbase r.val).mpr r.property⟩, by
      change (Spec.map (CommRingCat.ofHom r.val) ≫ ι) default ∈ Proj.basicOpen A (x i)
      rw [Scheme.Hom.comp_apply, ← Proj.opensRange_awayι A _ (hx i) Nat.one_pos]
      exact ⟨_, rfl⟩⟩
  have hpoint : Function.Bijective point := by
    constructor
    · intro r s hrs
      have h : Spec.map (CommRingCat.ofHom r.val) ≫ ι =
          Spec.map (CommRingCat.ofHom s.val) ≫ ι := congrArg (fun p ↦ p.val.val) hrs
      exact Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono ι).mp h)))
    · intro p
      have hrange : Set.range p.val.val ⊆ Set.range ι := by
        rintro _ ⟨q, rfl⟩
        rw [Subsingleton.elim q default]
        change p.val.val default ∈ ι.opensRange
        rw [Proj.opensRange_awayι A _ (hx i) Nat.one_pos]
        exact p.property
      let q := IsOpenImmersion.lift ι p.val.val hrange
      let r := (Spec.preimage q).hom
      have hr : Spec.map (CommRingCat.ofHom r) ≫ ι = p.val.val :=
        (congrArg (· ≫ ι) (Spec.map_preimage q)).trans (IsOpenImmersion.lift_fac ..)
      exact ⟨⟨r, (hbase r).mp (hr ▸ p.val.property)⟩, Subtype.ext (Subtype.ext hr)⟩
  have hmem (r : E) : chart j (point r).val ↔ ratio r ≠ 0 := by
    change (Spec.map (CommRingCat.ofHom r.val) ≫ ι) default ∈ Proj.basicOpen A (x j) ↔ _
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
      Proj.awayι_preimage_basicOpen A (hx i) Nat.one_pos (hx j) Nat.one_pos]
    rw [Spec.map_apply]
    change r.val t ∉ (⊥ : Ideal k) ↔ r.val t ≠ 0
    exact not_congr Ideal.mem_bot
  let e := Equiv.ofBijective ratio hratio
  refine ⟨e.symm.trans (Equiv.ofBijective point hpoint), fun a ↦ ?_⟩
  change chart j (point (e.symm a)).val ↔ a ≠ 0
  rw [hmem, show ratio (e.symm a) = a from e.apply_symm_apply a]

/-- Classical input: Hartshorne, *Algebraic Geometry*, II, Theorem 7.1 (projective coordinates).
The point count of the projective line checks the scheme used as the target
of the maps in §15.2. It has one more rational point than the cardinality of the base field. -/
theorem curveZetaProjectiveLine_card (k : Type u) [Field k] [Finite k] :
    let L := curveZetaProjectiveSpace k 1
    Nat.card {p : Spec (.of k) ⟶ L.left // p ≫ L.hom = 𝟙 _} = Nat.card k + 1 := by
  classical
  intro L
  let A := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let x : Fin 2 → MvPolynomial (Fin 2) k := MvPolynomial.X
  let P := {p : Spec (.of k) ⟶ L.left // p ≫ L.hom = 𝟙 _}
  let chart (i : Fin 2) (p : P) := p.val default ∈ Proj.basicOpen A (x i)
  have hcover (p : P) : chart 0 p ∨ chart 1 p := by
    have h := Proj.iSup_basicOpen_eq_top' A x
      (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X k i⟩)
      (curveZetaProjectiveLine_card_adjoin k)
    apply (Fin.exists_fin_two (p := fun i ↦ chart i p)).mp
    exact TopologicalSpace.Opens.mem_iSup.mp
      (show p.val default ∈ ⨆ i, Proj.basicOpen A (x i) from by rw [h]; trivial)
  obtain ⟨e₀, he₀⟩ := curveZetaProjectiveLine_card_chart k 0 1 (by decide)
  obtain ⟨e₁, _⟩ := curveZetaProjectiveLine_card_chart k 1 0 (by decide)
  have hinfty : ¬ chart 1 (e₀ 0).val := fun h ↦ (he₀ 0).mp h rfl
  let einfty : PUnit.{1} ≃ {p : P // ¬ chart 1 p} :=
    Equiv.ofBijective (fun _ ↦ ⟨(e₀ 0).val, hinfty⟩) ⟨fun _ _ _ ↦ Subsingleton.elim _ _, by
      intro p
      let a := e₀.symm ⟨p.val, (hcover p.val).resolve_right p.property⟩
      have ha : (e₀ a).val = p.val := congrArg Subtype.val (e₀.apply_symm_apply _)
      have ha0 : a = 0 := by
        by_contra h
        exact p.property (ha ▸ (he₀ a).mpr h)
      refine ⟨PUnit.unit, Subtype.ext ?_⟩
      simpa only [ha0] using ha⟩
  let e : Option k ≃ P :=
    (Equiv.optionEquivSumPUnit k).trans ((Equiv.sumCongr e₁ einfty).trans (Equiv.sumCompl (chart 1)))
  have := Fintype.ofFinite k
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

open MvPolynomial HomogeneousLocalization in
/-- The coordinate ring of a standard chart of the projective line is a polynomial ring
in the other coordinate divided by the chart coordinate. The isomorphism is over `k`. -/
private theorem curveZetaProjectiveLine_curve_chart (k : Type u) [Field k] (i : Fin 2) :
    let A := homogeneousSubmodule (Fin 2) k
    let B := Away A (MvPolynomial.X i)
    ∃ e : CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) k) ≅ CommRingCat.of B,
      e.hom.hom.comp C = (fromZeroRingHom A _).comp (algebraMap k (A 0)) := by
  classical
  intro A B
  let P := MvPolynomial (Fin 2) k
  let Q := MvPolynomial (ULift.{u} (Fin 1)) k
  let L := Localization.Away (X i : P)
  let D := A 0
  let a : k →+* B := (fromZeroRingHom A _).comp (algebraMap k D)
  let g₀ : B →+* L := algebraMap B L
  let g₁ : P →+* L := algebraMap P L
  have hC (r : k) : g₀ (a r) = g₁ (C r) := by
    change Localization.mk (C r : P) 1 = g₁ (C r)
    exact Localization.mk_one_eq_algebraMap _
  have hi : i.rev ≠ i := by fin_cases i <;> decide
  have hj (j : Fin 2) (h : j ≠ i) : j = i.rev := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hXi : X i ∈ A 1 := isHomogeneous_X k i
  have hXrev : X i.rev ∈ A (1 • 1) := isHomogeneous_X k i.rev
  -- Dehomogenize by setting the chart coordinate to one.
  let t : Fin 2 → Q := fun j ↦ if j = i then 1 else X (ULift.up 0)
  let q₀ : P →+* Q := eval₂Hom C t
  have hqX (j : Fin 2) : q₀ (X j) = t j := eval₂Hom_X' C t j
  have hqC (r : k) : q₀ (C r) = C r := eval₂Hom_C C t r
  have hqi : q₀ (X i) = 1 := (hqX i).trans (ite_eq_left rfl)
  let q₁ : L →+* Q := Localization.awayLift q₀ (X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [hqi]⟩)
  let q : B →+* Q := q₁.comp g₀
  have hq_mk (n : ℕ) (p : P) (hp : p ∈ A (n • 1)) :
      q (Away.mk A hXi n p hp) = q₀ p := by
    change q₁ (Localization.mk p ⟨(X i : P) ^ n, n, rfl⟩) = q₀ p
    simpa only [one_pow, mul_one] using
      Localization.awayLift_mk q₀ (X i) p 1 (by simp [hqi]) n
  let z : B := Away.mk A hXi 1 (X i.rev) hXrev
  let g : Q →+* B := eval₂Hom a (fun _ ↦ z)
  have hgC (r : k) : g (C r) = a r := eval₂Hom_C a _ r
  have hgX (j : ULift.{u} (Fin 1)) : g (X j) = z := eval₂Hom_X' a _ j
  refine ⟨(RingEquiv.ofBijective g ⟨?_, ?_⟩).toCommRingCatIso, ?_⟩
  · apply Function.LeftInverse.injective (g := q)
    have h : q.comp g = RingHom.id Q := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change q (g (C r)) = C r
        rw [hgC r]
        change q₁ (g₀ (a r)) = C r
        rw [hC r]
        exact (IsLocalization.Away.lift_eq (X i) _ (C r)).trans (hqC r)
      · intro j
        change q (g (X j)) = X j
        rw [hgX j]
        exact (hq_mk 1 _ hXrev).trans ((hqX i.rev).trans (by
          rw [show t i.rev = X (ULift.up 0) from ite_eq_right hi, Subsingleton.elim j (ULift.up 0)]))
    exact fun p ↦ DFunLike.congr_fun h p
  · -- In the ordinary localization, homogeneity recovers a fraction from its dehomogenization.
    intro b
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective A hXi b
    refine ⟨q₀ p, val_injective _ ?_⟩
    let s : L := g₁ (X i)
    let v : L := IsLocalization.Away.invSelf (X i : P)
    have hsv : s * v = 1 := IsLocalization.Away.mul_invSelf _
    have hv : g₀ z = g₁ (X i.rev) * v := by
      change Localization.mk (X i.rev : P)
        (⟨(X i : P) ^ 1, 1, rfl⟩ : Submonoid.powers (X i : P)) = _
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      have hden : (⟨(X i : P) ^ 1, 1, rfl⟩ : Submonoid.powers (X i : P)) =
          ⟨X i, Submonoid.mem_powers _⟩ := Subtype.ext (pow_one _)
      rw [hden]
      rfl
    let w : Fin 2 → L := fun j ↦ v * g₁ (X j)
    have he :
        (g₀.comp g).comp q₀ = eval₂Hom (g₁.comp C) w := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, RingHom.comp_apply, hqC r, hgC r,
          eval₂Hom_C, RingHom.comp_apply]
        exact hC r
      · intro j
        change g₀ (g (q₀ (X j))) = eval₂Hom (g₁.comp C) w (X j)
        rw [hqX j, eval₂Hom_X' _ w j]
        by_cases h : j = i
        · subst j
          rw [show t i = 1 from ite_eq_left rfl, map_one, map_one]
          change 1 = v * s
          rw [mul_comm, hsv]
        · rw [show t j = X (ULift.up 0) from ite_eq_right h, hgX, hv, hj j h]
          exact mul_comm _ _
    have hp' : (MvPolynomial.map (g₁.comp C) p).IsHomogeneous n := by
      have h : p ∈ A n := by simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using hp
      exact (show p.IsHomogeneous n from h).map _
    have hs : s • w = fun j ↦ g₁ (X j) := by
      funext j
      change s * (v * g₁ (X j)) = _
      rw [← mul_assoc, hsv, one_mul]
    have he' : eval₂Hom (g₁.comp C) (s • w) = g₁ := by
      rw [hs]
      apply MvPolynomial.ringHom_ext <;> simp
    have hm := hp'.eval_smul s w
    simp only [eval_map] at hm
    change eval₂Hom (g₁.comp C) (s • w) p = s ^ n * eval₂Hom (g₁.comp C) w p at hm
    rw [he'] at hm
    apply (IsUnit.pow n (isUnit_iff_exists_inv.mpr ⟨v, hsv⟩)).mul_left_cancel
    change s ^ n * g₀ (g (q₀ p)) = s ^ n * (Away.mk A hXi n p hp).val
    rw [show g₀ (g (q₀ p)) = eval₂Hom (g₁.comp C) w p from DFunLike.congr_fun he p, ← hm,
      Away.val_mk, mul_comm, ← map_pow g₁]
    rw [Localization.mk_eq_mk']
    exact (IsLocalization.mk'_spec L (M := Submonoid.powers (X i : P)) p
      ⟨(X i : P) ^ n, n, rfl⟩).symm
  · apply RingHom.ext
    intro r
    exact hgC r

open AlgebraicGeometry.AffineSpace CategoryTheory.Limits MvPolynomial HomogeneousLocalization in
/-- Classical input: Hartshorne, *Algebraic Geometry*, II, §§2, 4 and III, §10.
The projective line in the Artin factorization is a smooth proper
geometrically connected curve of relative dimension one. -/
theorem curveZetaProjectiveLine_curve (k : Type u) [Field k] :
    let f := (curveZetaProjectiveSpace k 1).hom
    SmoothOfRelativeDimension 1 f ∧ IsProper f ∧ GeometricallyConnected f := by
  classical
  let P := MvPolynomial (Fin 2) k
  let A := homogeneousSubmodule (Fin 2) k
  let a : k →+* A 0 := algebraMap k (A 0)
  let S := Spec (CommRingCat.of k)
  let f : Proj A ⟶ S := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom a)
  change SmoothOfRelativeDimension 1 f ∧ IsProper f ∧ GeometricallyConnected f
  have ht : IsScalarTower k (A 0) P := IsScalarTower.of_algebraMap_eq' rfl
  have hgen : Algebra.adjoin (A 0) (Set.range (X : Fin 2 → P)) = ⊤ := by
    have h : Algebra.adjoin k (Set.range (X : Fin 2 → P)) ≤
        (Algebra.adjoin (A 0) (Set.range (X : Fin 2 → P))).restrictScalars k :=
      Algebra.adjoin_le_iff.mpr Algebra.subset_adjoin
    rw [MvPolynomial.adjoin_range_X] at h
    exact top_unique fun x hx ↦ h (show x ∈ (⊤ : Subalgebra k P) from trivial)
  have hX (i : Fin 2) : X i ∈ A 1 := isHomogeneous_X k i
  let U (i : Fin 2) := Proj.basicOpen A (X i)
  have hU : ⨆ i, U i = ⊤ :=
    Proj.iSup_basicOpen_eq_top' A X (fun i ↦ ⟨1, hX i⟩) hgen
  let p := 𝔸(ULift.{u} (Fin 1); S) ↘ S
  have hChart (i : Fin 2) : ∃ e : (U i).toScheme ≅ 𝔸(ULift.{u} (Fin 1); S),
      (U i).ι ≫ f = e.hom ≫ p := by
    obtain ⟨e, he⟩ := curveZetaProjectiveLine_curve_chart k i
    let b := Proj.basicOpenIsoSpec A (X i) (hX i) (by decide : 0 < 1)
    let c := SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)
    let d := b ≪≫ asIso (Spec.map e.hom) ≪≫ c.symm
    refine ⟨d, ?_⟩
    change (U i).ι ≫ f = (b.hom ≫ Spec.map e.hom ≫ c.inv) ≫ p
    rw [Category.assoc, Category.assoc, SpecIso_inv_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_hom (e.hom), ← CommRingCat.ofHom_comp, he,
      CommRingCat.ofHom_comp, Spec.map_comp]
    change (U i).ι ≫ (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom a)) = _
    have hι : b.hom ≫ Proj.awayι A (X i) (hX i) (by decide : 0 < 1) = (U i).ι :=
      b.hom_inv_id_assoc _
    rw [← hι]
    simp only [Category.assoc, Proj.awayι_toSpecZero_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension.{u} 1)
        (f := f) ((Proj A).openCoverOfIsOpenCover U hU)).mpr fun i ↦ ?_
    obtain ⟨e, he⟩ := hChart i
    change SmoothOfRelativeDimension 1 ((U i).ι ≫ f)
    have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [he, MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{u} 1)]
    change SmoothOfRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); S) ↘ S)
    exact smoothOfRelativeDimension_fin 1
  · have ha : Function.Bijective a := by
      constructor
      · intro r s hrs
        exact MvPolynomial.C_injective (Fin 2) k (congrArg Subtype.val hrs)
      · intro x
        have hx : (x : P).IsHomogeneous 0 := x.property
        refine ⟨(x : P).coeff 0, Subtype.ext ?_⟩
        change C ((x : P).coeff 0) = (x : P)
        exact (totalDegree_eq_zero_iff_eq_C.mp
          ((totalDegree_zero_iff_isHomogeneous _).mpr hx)).symm
    have : IsIso (CommRingCat.ofHom a) := (RingEquiv.ofBijective a ha).toCommRingCatIso.isIso_hom
    have : Algebra.FiniteType (A 0) P :=
      Algebra.FiniteType.of_restrictScalars_finiteType k (A 0) P
    change IsProper (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom a))
    infer_instance
  · constructor
    intro K _ y Z fst snd h
    let V (i : Fin 2) := fst ⁻¹ᵁ U i
    have hV (i : Fin 2) : ConnectedSpace (V i).toScheme := by
      obtain ⟨e, he⟩ := hChart i
      have h₁ : IsPullback (fst ∣_ U i) ((V i).ι ≫ snd) ((U i).ι ≫ f) y :=
        (isPullback_morphismRestrict fst (U i)).paste_vert h
      rw [he] at h₁
      have h₂ : IsPullback ((fst ∣_ U i) ≫ e.hom) ((V i).ι ≫ snd) p y :=
        h₁.of_iso (.refl _) e (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)
      have hp : GeometricallyIrreducible p := inferInstanceAs
        (GeometricallyIrreducible (𝔸(ULift.{u} (Fin 1); S) ↘ S))
      have : IrreducibleSpace (V i).toScheme := hp.geometrically_irreducibleSpace y _ _ h₂
      infer_instance
    -- The zero homogeneous prime lies in every chart and lifts to the base change.
    have hx : ∀ i : Fin 2, (X i : P) ∉ (⊥ : HomogeneousIdeal A) := by
      intro i hi
      have hi' : X i ∈ (⊥ : HomogeneousIdeal A).toIdeal :=
        HomogeneousIdeal.mem_iff.mpr hi
      rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hi'
      exact X_ne_zero i hi'
    let x : Proj A := ⟨⊥, by
      rw [HomogeneousIdeal.toIdeal_bot]
      exact Ideal.isPrime_bot, fun hbot ↦
        hx 0 (hbot (HomogeneousIdeal.mem_irrelevant_of_mem A (by decide : 0 < 1) (hX 0)))⟩
    have : Surjective y := inferInstance
    have : Surjective fst := MorphismProperty.of_isPullback h.flip ‹Surjective y›
    obtain ⟨z, hz⟩ := fst.surjective x
    have hUnion : ⋃ i : Fin 2, (V i : Set Z) = Set.univ := by
      rw [← TopologicalSpace.Opens.coe_iSup, fst.iSup_preimage_eq_top hU,
        TopologicalSpace.Opens.coe_top]
    have hz' (i : Fin 2) : z ∈ (V i : Set Z) := by
      change fst z ∈ U i
      rw [hz]
      exact hx i
    rw [connectedSpace_iff_univ, ← hUnion]
    refine ⟨⟨z, Set.mem_iUnion.mpr ⟨0, hz' 0⟩⟩, isPreconnected_iUnion
      ⟨z, Set.mem_iInter.mpr hz'⟩ fun i ↦ ?_⟩
    exact isPreconnected_iff_preconnectedSpace.mpr (hV i).toPreconnectedSpace

end ProjectiveSpace

/-- A smooth proper geometrically connected curve over its constant field is integral. -/
theorem curveZeta_integral (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] : IsIntegral X := by
  let := GeometricallyConnected.connectedSpace_of_subsingleton f
  exact isIntegral_of_smoothOfRelativeDimension_one f

/-- Classical input: Hartshorne, *Algebraic Geometry*, II, §2 (standard affine charts of Proj).
Paper: §15.2, p. 625. The point `[t : 1]` identifies the generic field
of the projective line with the rational function field in the coordinate `t`. -/
theorem curveZetaProjectiveLine_functionField (k : Type u) [Field k] [Finite k] :
    let L := curveZetaProjectiveSpace k 1
    let c := curveZetaProjectiveLine_curve k
    letI := c.1
    letI := c.2.1
    letI := c.2.2
    letI := curveZeta_integral L.hom
    ∃ e : L.left.functionField ≅ CommRingCat.of (RatFunc k),
      Spec.map e.hom ≫ L.left.fromSpecStalk (genericPoint L.left) =
        curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ RatFunc.X) := by
  sorry

section MapsToLine

variable (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
  [GeometricallyConnected f] (π : X ⟶ (curveZetaProjectiveSpace k 1).left)

/-- Every strict specialization on the projective line starts at its generic point. -/
private theorem curveZeta_toLine_surjective_specializes {K : Type u} [Field K]
    [IrreducibleSpace (curveZetaProjectiveSpace K 1).left]
    {x y : (curveZetaProjectiveSpace K 1).left} (hxy : x ⤳ y) :
    x = genericPoint (curveZetaProjectiveSpace K 1).left ∨ x = y := by
  let A := MvPolynomial.homogeneousSubmodule (Fin 2) K
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let U (i : Fin 2) : (curveZetaProjectiveSpace K 1).left.Opens :=
    Proj.basicOpen A (MvPolynomial.X i)
  have hX (i : Fin 2) : MvPolynomial.X i ∈ A 1 := MvPolynomial.isHomogeneous_X K i
  have hcover : ⨆ i, U i = ⊤ :=
    Proj.iSup_basicOpen_eq_top' A MvPolynomial.X (fun i ↦ ⟨1, hX i⟩)
      (curveZetaProjectiveLine_card_adjoin K)
  obtain ⟨i, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ i, U i from hcover.symm ▸ trivial)
  let η := genericPoint (curveZetaProjectiveSpace K 1).left
  have hx : x ∈ U i := hxy.mem_open (U i).isOpen hy
  have hη : η ∈ U i := (genericPoint_specializes x).mem_open (U i).isOpen hx
  obtain ⟨e, -⟩ := curveZetaProjectiveLine_curve_chart K i
  let chart : U i ≃ₜ PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) K) :=
    Scheme.homeoOfIso
      (Proj.basicOpenIsoSpec A (MvPolynomial.X i) (hX i) Nat.one_pos ≪≫ asIso (Spec.map e.hom))
  let η' := chart ⟨η, hη⟩
  let x' := chart ⟨x, hx⟩
  let y' := chart ⟨y, hy⟩
  have hηx : η' ≤ x' := (PrimeSpectrum.le_iff_specializes _ _).2
    (((subtype_specializes_iff ⟨η, hη⟩ ⟨x, hx⟩).2 (genericPoint_specializes x)).map
      chart.continuous)
  have hxy' : x' ≤ y' := (PrimeSpectrum.le_iff_specializes _ _).2
    (((subtype_specializes_iff ⟨x, hx⟩ ⟨y, hy⟩).2 hxy).map chart.continuous)
  have hdim : ringKrullDim (MvPolynomial (ULift.{u} (Fin 1)) K) ≤ 1 := by
    simp [ringKrullDim_eq_zero_of_field]
  rcases Order.krullDim_le_one_iff.mp hdim x' with hmin | hmax
  · exact Or.inl (congrArg Subtype.val (chart.injective (hmin.eq_of_le hηx).symm))
  · exact Or.inr (congrArg Subtype.val (chart.injective (hmax.eq_of_ge hxy').symm))

/-- Paper: §15.2, p. 625. A nonconstant map of the curve to the projective
line over its constant field is surjective. -/
theorem curveZeta_toLine_surjective (hover : π ≫ (curveZetaProjectiveSpace k 1).hom = f)
    (hnc : ∃ x y : X, π x ≠ π y) : Surjective π := by
  let L := curveZetaProjectiveSpace k 1
  have hL := curveZetaProjectiveLine_curve k
  have : SmoothOfRelativeDimension 1 L.hom := hL.1
  have : IsProper L.hom := hL.2.1
  have : GeometricallyConnected L.hom := hL.2.2
  have : IsIntegral L.left := curveZeta_integral L.hom
  have : IsIntegral X := curveZeta_integral f
  have : IsProper (π ≫ L.hom) := hover ▸ ‹IsProper f›
  have : IsProper π := IsProper.of_comp π L.hom
  have hη : π (genericPoint X) = genericPoint L.left := by
    by_contra h
    have heq (z : X) : π (genericPoint X) = π z :=
      (curveZeta_toLine_surjective_specializes
        ((genericPoint_specializes z).map π.continuous)).resolve_left h
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((heq x).symm.trans (heq y))
  have hclosed : IsClosed (Set.range π) := (Scheme.Hom.isClosedMap π).isClosed_range
  refine ⟨Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset ?_)⟩
  exact ((genericPoint_spec L.left).mem_closed_set_iff hclosed).mp ⟨genericPoint X, hη⟩

/-- Standard smooth affine charts of a curve over a field have Krull dimension at most one. -/
private theorem curveZeta_toLine_finite_affine_dim {K : Type u} [Field K] {C : Scheme.{u}}
    (g : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 g] (x : C) :
    ∃ V : C.Opens, IsAffineOpen V ∧ x ∈ V ∧ ringKrullDim Γ(C, V) ≤ 1 := by
  obtain ⟨U, -, V, hV, hx, e, hg⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := g) x
  have hU : U = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [Subsingleton.elim y (g x)]
    exact e hx
  subst U
  refine ⟨V, hV, hx, ?_⟩
  let φ : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let : Field Γ(Spec (.of K), ⊤) := (φ.toMulEquiv.isField (Field.toIsField K)).toField
  algebraize [(g.appLE ⊤ V e).hom]
  exact curveZetaEulerFactor_ringKrullDim_le_one_of_isStandardSmoothOfRelativeDimension_one
    (K := Γ(Spec (.of K), ⊤)) (S := Γ(C, V))

/-- Paper: §15.2, p. 625. A nonconstant map of the curve to the projective
line over its constant field is finite. -/
theorem curveZeta_toLine_finite (hover : π ≫ (curveZetaProjectiveSpace k 1).hom = f)
    (hnc : ∃ x y : X, π x ≠ π y) : IsFinite π := by
  let p := (curveZetaProjectiveSpace k 1).hom
  have : IsProper p := (curveZetaProjectiveLine_curve k).2.1
  have : IsProper (π ≫ p) := by
    rw [show π ≫ p = f from hover]
    infer_instance
  have : IsProper π := IsProper.of_comp π p
  have : IsIntegral X := curveZeta_integral f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hfinite {Z : Set X} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) : Z.Finite := by
    let V : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
    have hV : (V : Set X).Nonempty := Set.nonempty_compl.mpr hne
    have hVfin : (Zᶜ)ᶜ.Finite :=
      finite_compl_of_ringKrullDim_le_one (curveZeta_toLine_finite_affine_dim f) hV
    simpa only [compl_compl] using hVfin
  have : LocallyQuasiFinite π := LocallyQuasiFinite.of_finite_preimage_singleton π fun y ↦ by
    by_cases hη : π ⁻¹' {y} ⊆ {genericPoint X}
    · exact (Set.finite_singleton _).subset hη
    obtain ⟨x, hx, hxη⟩ := Set.not_subset.mp hη
    -- The closure of a nongeneric point is finite; its closed points are dense.
    have hxcl : IsClosed ({x} : Set X) := by
      have hne : closure ({x} : Set X) ≠ Set.univ :=
        fun h ↦ hxη ((genericPoint_spec X).eq h).symm
      let S := closure ({x} : Set X) ∩ closedPoints X
      have hS : IsClosed S := by
        have hSfin : S.Finite := (hfinite isClosed_closure hne).subset Set.inter_subset_left
        rw [← S.biUnion_of_singleton]
        exact hSfin.isClosed_biUnion fun z hz ↦ hz.2
      have hS_eq : S = closure ({x} : Set X) :=
        hS.closure_eq.symm.trans (closure_inter_closedPoints isClosed_closure)
      have hxS : x ∈ S := hS_eq.symm ▸ subset_closure (Set.mem_singleton x)
      exact hxS.2
    have hxy : π x = y := hx
    have hy : IsClosed ({y} : Set (curveZetaProjectiveSpace k 1).left) := by
      simpa only [Set.image_singleton, hxy] using π.isClosedMap {x} hxcl
    refine hfinite (hy.preimage π.continuous) fun h ↦ ?_
    have heq (z : X) : π z = y := by
      have hz : z ∈ π ⁻¹' {y} := h.symm ▸ Set.mem_univ z
      exact hz
    obtain ⟨a, b, hab⟩ := hnc
    exact hab ((heq a).trans (heq b).symm)
  exact IsFinite.of_isProper_of_locallyQuasiFinite π

open MvPolynomial HomogeneousLocalization in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every point of the projective line lies in an open chart isomorphic to the affine line. -/
private theorem curveZeta_toLine_flat_chart (k : Type u) [Field k]
    (y : (curveZetaProjectiveSpace k 1).left) :
    ∃ ι : Spec (.of (Polynomial k)) ⟶ (curveZetaProjectiveSpace k 1).left,
      IsOpenImmersion ι ∧ y ∈ Set.range ι := by
  let A := homogeneousSubmodule (Fin 2) k
  let x : Fin 2 → MvPolynomial (Fin 2) k := MvPolynomial.X
  have hx (i : Fin 2) : x i ∈ A 1 := isHomogeneous_X k i
  have hcover := Proj.iSup_basicOpen_eq_top' A x
    (fun i ↦ ⟨1, hx i⟩) (curveZetaProjectiveLine_card_adjoin k)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ i, Proj.basicOpen A (x i) from by rw [hcover]; trivial)
  obtain ⟨e, _⟩ := curveZetaProjectiveLine_curve_chart k i
  let b := Proj.awayι A (x i) (hx i) Nat.one_pos
  let a := (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).toRingEquiv
  let g := Spec.map (e.inv ≫ a.toCommRingCatIso.hom)
  have : IsIso g := inferInstanceAs (IsIso (Spec.map (e.inv ≫ a.toCommRingCatIso.hom)))
  have hg : IsOpenImmersion g := IsOpenImmersion.of_isIso g
  have hb : IsOpenImmersion b :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι A (x i) (hx i) Nat.one_pos))
  refine ⟨g ≫ b, MorphismProperty.comp_mem @IsOpenImmersion g b hg hb, ?_⟩
  rw [← Proj.opensRange_awayι A (x i) (hx i) Nat.one_pos] at hi
  obtain ⟨z, hz⟩ := hi
  obtain ⟨w, rfl⟩ := g.surjective z
  exact ⟨w, hz⟩

/-- A nonconstant map from an irreducible scheme to the projective line sends the generic point
to the generic point. -/
private theorem curveZeta_toLine_flat_genericPoint (k : Type u) [Field k]
    (X : Scheme.{u}) [IrreducibleSpace X] [IrreducibleSpace (curveZetaProjectiveSpace k 1).left]
    (π : X ⟶ (curveZetaProjectiveSpace k 1).left)
    (hnc : ∃ x y : X, π x ≠ π y) :
    π (genericPoint X) = genericPoint (curveZetaProjectiveSpace k 1).left := by
  obtain ⟨x, y, hxy⟩ := hnc
  obtain ⟨z, hz⟩ : ∃ z : X, π (genericPoint X) ≠ π z := by
    by_cases h : π (genericPoint X) = π x
    · exact ⟨y, h.trans_ne hxy⟩
    · exact ⟨x, h⟩
  obtain ⟨ι, hι, w, hw⟩ := curveZeta_toLine_flat_chart k (π z)
  have hspec := (genericPoint_specializes z).map π.continuous
  have hmem : π (genericPoint X) ∈ ι.opensRange :=
    hspec.mem_open ι.opensRange.isOpen ⟨w, hw⟩
  obtain ⟨v, hv⟩ := hmem
  have hvw : v.asIdeal ≤ w.asIdeal := (PrimeSpectrum.le_iff_specializes v w).2
    (ι.isOpenEmbedding.isInducing.specializes_iff.mp (hv.symm ▸ hw.symm ▸ hspec))
  have hbot : v.asIdeal = ⊥ := by
    by_contra h
    have heq := (v.isPrime.isMaximal_of_ne_bot h).eq_of_le w.isPrime.ne_top hvw
    exact hz (hv.symm.trans ((congrArg ι (PrimeSpectrum.ext heq)).trans hw))
  rw [← hv, ← genericPoint_eq_of_isOpenImmersion ι, genericPoint_eq_bot_of_affine]
  exact congrArg ι (PrimeSpectrum.ext hbot)

/-- Paper: §15.2, p. 625. A nonconstant map of the curve to the projective
line over its constant field is flat. -/
theorem curveZeta_toLine_flat (hover : π ≫ (curveZetaProjectiveSpace k 1).hom = f)
    (hnc : ∃ x y : X, π x ≠ π y) : Flat π := by
  obtain rfl := hover
  let Y := (curveZetaProjectiveSpace k 1).left
  have : IsIntegral X := curveZeta_integral (π ≫ (curveZetaProjectiveSpace k 1).hom)
  obtain ⟨hs, hp, hc⟩ := curveZetaProjectiveLine_curve k
  have : IsIntegral Y := curveZeta_integral (curveZetaProjectiveSpace k 1).hom
  have hgeneric := curveZeta_toLine_flat_genericPoint k X π hnc
  have hfield : IsField (Y.presheaf.stalk (π (genericPoint X))) := by
    rw [hgeneric]
    exact Field.toIsField Y.functionField
  let := hfield.toField
  have hηinj : Function.Injective (π.stalkMap (genericPoint X)) :=
    (π.stalkMap (genericPoint X)).hom.injective
  apply Flat.of_stalkMap
  intro x
  -- Compare the stalk map with the induced map on function fields.
  have hinj : Function.Injective (π.stalkMap x) := by
    have hηx := genericPoint_specializes x
    have hspecializes (y : Y) (hy : y = genericPoint Y) (h : y ⤳ π x) :
        Function.Injective (Y.presheaf.stalkSpecializes h) := by
      subst y
      exact IsFractionRing.injective (Y.presheaf.stalk (π x)) Y.functionField
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hspecializes _ hgeneric (π.base.hom.map_specializes hηx)
    apply hηinj
    exact (π.stalkSpecializes_stalkMap_apply _ _ hηx a).trans (by simp only [ha, map_zero])
  obtain ⟨ι, hι, p, hp⟩ := curveZeta_toLine_flat_chart k (π x)
  have hPID : IsPrincipalIdealRing ((Spec (.of (Polynomial k))).presheaf.stalk p) := by
    let R := CommRingCat.of (Polynomial k)
    let S := (Spec R).presheaf.stalk p
    let : Algebra R S := StructureSheaf.stalkAlgebra R p
    have : p.asIdeal.IsPrime := p.isPrime
    have : IsLocalization p.asIdeal.primeCompl S :=
      StructureSheaf.IsLocalization.to_stalk R p
    constructor
    intro I
    rw [← IsLocalization.map_under p.asIdeal.primeCompl S I]
    exact (IsPrincipalIdealRing.principal (I.under R)).map_ringHom _
  let e := (asIso (ι.stalkMap p)).commRingCatIsoToRingEquiv
  have hPID' : IsPrincipalIdealRing (Y.presheaf.stalk (ι p)) :=
    IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have : IsPrincipalIdealRing (Y.presheaf.stalk (π x)) := hp ▸ hPID'
  let := (π.stalkMap x).hom.toAlgebra
  have : Module.IsTorsionFree (Y.presheaf.stalk (π x)) (X.presheaf.stalk x) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  change Module.Flat (Y.presheaf.stalk (π x)) (X.presheaf.stalk x)
  infer_instance

/-- Classical input: Stacks Project, *Algebraic Curves*, Theorem 53.2.6 (curves and function fields).
Paper: §15.2, p. 625. Pullback identifies nonconstant maps to the projective
line over `k` with finite embeddings of `k(t)` into the function field of the curve
over `k`. At the generic point the map to the line is given by `[t : 1]`. -/
theorem curveZeta_toLine_functionField_equiv :
    let L := curveZetaProjectiveSpace k 1
    letI := curveZeta_integral f
    let ηX := X.fromSpecStalk (genericPoint X)
    letI := (Spec.preimage (ηX ≫ f)).hom.toAlgebra
    let ηL := curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ RatFunc.X)
    ∃ e : {π : X ⟶ L.left // π ≫ L.hom = f ∧ ∃ x y : X, π x ≠ π y} ≃
      {ι : RatFunc k →ₐ[k] X.functionField // ι.toRingHom.Finite},
      ∀ π, Spec.map (CommRingCat.ofHom (e π).val.toRingHom) ≫ ηL = ηX ≫ π.val := by
  sorry

end MapsToLine

/-- Paper: §15.2, p. 625. For a finite set of closed points every local
factor has a simple pole at each integral multiple of the imaginary period.
The product has pole order equal to the number of places. -/
theorem curveZetaEulerFactor_prod_order (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (S : Finset (closedPoints X)) (n : ℤ) :
    meromorphicOrderAt (fun s : ℂ ↦ ∏ x ∈ S, curveZetaEulerFactor x s)
      (2 * Real.pi * Complex.I * n / Real.log (Nat.card k)) = -(S.card : ℤ) := by
  have hq : 2 ≤ Nat.card k := by
    haveI : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hlogk : Real.log (Nat.card k) ≠ 0 := by
    have h1 : (1 : ℝ) < Nat.card k := by exact_mod_cast hq
    exact ne_of_gt (Real.log_pos h1)
  set s0 : ℂ := 2 * Real.pi * Complex.I * n / Real.log (Nat.card k) with hs0
  have hkey : ∀ x ∈ S, meromorphicOrderAt (curveZetaEulerFactor x) s0 = -1 := by
    intro x _
    obtain ⟨m, hm1, hm⟩ := closedPoint_residueField_card_pow f x.2
    have hc2 : 2 ≤ Nat.card (X.residueField x.val) := by
      rw [hm]
      exact le_trans hq (le_self_pow (by omega) (by omega))
    have hval : (Nat.card (X.residueField x.val) : ℂ) ^ (-s0) = 1 := by
      have hc0 : Nat.card (X.residueField x.val) ≠ 0 := by omega
      have hlogc : Real.log (Nat.card (X.residueField x.val)) =
          (m : ℝ) * Real.log (Nat.card k) := by
        rw [hm, Nat.cast_pow, Real.log_pow]
      rw [natCast_cpow_eq_exp _ hc0, hlogc, hs0]
      push_cast
      have hlk : Complex.log ((Nat.card k : ℕ) : ℂ) ≠ 0 := by
        rw [← Complex.natCast_log]
        exact_mod_cast hlogk
      have harg : -((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / Complex.log ((Nat.card k : ℕ) : ℂ)) *
            ((m : ℂ) * Complex.log ((Nat.card k : ℕ) : ℂ))) =
          ((-(n * (m : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp
        push_cast
        ring
      rw [harg]
      simpa using Complex.exp_int_mul_two_pi_mul_I (-(n * (m : ℤ)))
    exact meromorphicOrderAt_cpow_factor _ hc2 s0 hval
  rw [meromorphicOrderAt_fun_prod fun x hx =>
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hkey x hx]; norm_num)]
  rw [Finset.sum_congr rfl hkey, Finset.sum_const]
  norm_num

/-- A smooth proper geometrically connected curve over a finite field has infinitely many
closed points. Otherwise its Jacobson topology would be discrete, and its nonempty smooth
chart would be a finite field admitting an étale map from an infinite polynomial ring. -/
private theorem curveZeta_infinite_closedPoints (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] :
    Infinite (closedPoints X) := by
  have : IsIntegral X := curveZeta_integral f
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  by_contra! h
  have : DiscreteTopology X := JacobsonSpace.discreteTopology (Set.toFinite _)
  have : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
  let x := genericPoint X
  obtain ⟨U, _, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have hU : U = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [Subsingleton.elim y (f x)]
    exact e hx
  subst hU
  let R := Γ(Spec (.of k), ⊤)
  let S := Γ(X, V)
  let φ : R ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let : Field R := (φ.toMulEquiv.isField (Field.toIsField k)).toField
  have : Finite R := Finite.of_injective φ φ.injective
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsDomain S := inferInstanceAs (IsDomain Γ(X, V))
  have : Subsingleton (PrimeSpectrum S) :=
    (Subtype.val_injective.comp hV.isoSpec.inv.homeomorph.injective).subsingleton
  let : Field S := (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
    (inferInstance : Subsingleton (PrimeSpectrum S))).toField
  let : Algebra R S := (f.appLE ⊤ V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R S := hf
  have : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : Module.Finite R S := finite_of_finite_type_of_isJacobsonRing R S
  have : Finite S := Module.finite_of_finite R
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 R S
  let B := MvPolynomial (Fin 1) R
  let : Algebra B S := g.toRingHom.toAlgebra
  have : Algebra.Etale B S := hg
  have hginj : Function.Injective (algebraMap B S) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hne
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
      (mem_nonZeroDivisors_of_ne_zero hne)
    apply one_ne_zero (α := S)
    apply hreg
    change b • (1 : S) = b • 0
    rw [smul_zero, Algebra.smul_def, hb, zero_mul]
  have : Finite B := Finite.of_injective _ hginj
  exact not_finite B

/-- Paper: §15.2, p. 625. Every positive pole order is realized by a partial Euler
product at all points of the common lattice simultaneously. -/
theorem curveZeta_exists_partialProduct_order (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (r : ℕ) (hr : 0 < r) :
    ∃ S : Finset (closedPoints X), S.card = r ∧ ∀ j : ℤ,
      meromorphicOrderAt (fun s : ℂ ↦ ∏ x ∈ S, curveZetaEulerFactor x s)
        (2 * Real.pi * Complex.I * j / Real.log (Nat.card k)) = -(r : ℤ) := by
  have := curveZeta_infinite_closedPoints f
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (closedPoints X) r
  exact ⟨S, hS, fun j ↦ by simpa only [hS] using curveZetaEulerFactor_prod_order f S j⟩

/-- Paper: §15.2, p. 625. All the common poles map to the trivial character
in the coordinate `T = q⁻ˢ`. -/
theorem curveZeta_commonPole_parameter (j : ℤ) :
    (Nat.card k : ℂ) ^ (-(2 * Real.pi * Complex.I * j / Real.log (Nat.card k))) = 1 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hqR : (1 : ℝ) < Nat.card k := by exact_mod_cast hq
  have hlog : (Real.log (Nat.card k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hqR).ne'
  rw [natCast_cpow_eq_exp _ (by omega)]
  rw [show -(2 * Real.pi * Complex.I * j / Real.log (Nat.card k) *
      (Real.log (Nat.card k) : ℂ)) = ↑(-j) * (2 * Real.pi * Complex.I) by
    rw [div_mul_cancel₀ _ hlog, Int.cast_neg]
    ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-j)

/-- Classical input: Ahlfors, *Complex Analysis*, 3rd ed., Ch. 4, §3 (the identity theorem).
Paper: §15.2, p. 626. A holomorphic Mellin transform on the trivial-character
component that vanishes to arbitrarily high order at one vanishes on the whole component. -/
theorem curveZeta_mellin_eq_zero (M : ℂ → ℂ) (hM : AnalyticOnNhd ℂ M {0}ᶜ)
    (hvan : ∀ r : ℕ, r ≤ analyticOrderAt M 1) : Set.EqOn M 0 {0}ᶜ := by
  sorry

/-- Paper: §15.2, p. 626. If a holomorphic test cancels the pole of
each finite partial Euler product at the trivial character, it vanishes on
the component parametrized by the punctured plane. -/
theorem curveZeta_mellin_eq_zero_of_partialProducts (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (M : ℂ → ℂ) (hM : AnalyticOnNhd ℂ M {0}ᶜ)
    (hcancel : ∀ S : Finset (closedPoints X),
      0 ≤ meromorphicOrderAt (fun s : ℂ ↦
        M ((Nat.card k : ℂ) ^ (-s)) * ∏ x ∈ S, curveZetaEulerFactor x s) 0) :
    Set.EqOn M 0 {0}ᶜ := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hqR : (1 : ℝ) < Nat.card k := by exact_mod_cast hq
  let L : ℂ := Real.log (Nat.card k)
  have hL : L ≠ 0 := by
    dsimp only [L]
    exact_mod_cast (Real.log_pos hqR).ne'
  let T : ℂ → ℂ := fun s ↦ Complex.exp (-(s * L))
  have hT (s : ℂ) : (Nat.card k : ℂ) ^ (-s) = T s :=
    natCast_cpow_eq_exp _ (by omega) s
  have hT0 : T 0 = 1 := by simp [T]
  have hTa : AnalyticAt ℂ T 0 := by dsimp only [T]; fun_prop
  have hTd : HasDerivAt T (-L) 0 := by
    simpa [T] using (((hasDerivAt_id (0 : ℂ)).mul_const L).neg.cexp)
  have hMT : AnalyticAt ℂ (M ∘ T) 0 :=
    (hM (T 0) (by simp [hT0])).comp hTa
  have hcomp : analyticOrderAt (M ∘ T) 0 = analyticOrderAt M 1 := by
    rw [analyticOrderAt_comp_of_deriv_ne_zero hTa (by simpa [hTd.deriv] using hL), hT0]
  apply curveZeta_mellin_eq_zero M hM
  intro r
  by_cases hr : 0 < r
  · obtain ⟨S, _, hS⟩ := curveZeta_exists_partialProduct_order f r hr
    let P : ℂ → ℂ := fun s ↦ ∏ x ∈ S, curveZetaEulerFactor x s
    have hP : meromorphicOrderAt P 0 = -(r : ℤ) := by simpa [P] using hS 0
    have hPm : MeromorphicAt P 0 := meromorphicAt_of_meromorphicOrderAt_ne_zero (by
      rw [hP]
      change ((-(r : ℤ) : ℤ) : WithTop ℤ) ≠ ↑(0 : ℤ)
      exact_mod_cast (neg_ne_zero.mpr (by exact_mod_cast hr.ne') : -(r : ℤ) ≠ 0))
    have hc := hcancel S
    simp only [hT] at hc
    change 0 ≤ meromorphicOrderAt ((M ∘ T) * P) 0 at hc
    rw [meromorphicOrderAt_mul hMT.meromorphicAt hPm, hP, hMT.meromorphicOrderAt_eq,
      hcomp] at hc
    cases horder : analyticOrderAt M 1 with
    | top => exact le_top
    | coe n =>
      rw [horder] at hc
      change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑(n : ℤ) + ↑(-(r : ℤ)) at hc
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at hc
      exact_mod_cast (show r ≤ n by omega)
  · have : r = 0 := by omega
    simp [this]

/-- A finitely generated algebra over a finite ring has finitely many ring homs into a
finite field. -/
private theorem finite_ringHom_of_adjoin {R A K : Type u} [CommSemiring R] [Finite R]
    [CommRing A] [Algebra R A] [Field K] [Finite K]
    (s : Finset A) (hs : Algebra.adjoin R (s : Set A) = ⊤) : Finite (A →+* K) := by
  refine Finite.of_injective
    (fun φ : A →+* K => (fun r : R => φ (algebraMap R A r), fun a : s => φ a)) ?_
  intro φ ψ h
  simp only [Prod.mk.injEq, funext_iff] at h
  obtain ⟨h1, h2⟩ := h
  have key : ∀ a, a ∈ Algebra.adjoin R (s : Set A) → φ a = ψ a := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun a _ => φ a = ψ a) ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact h2 ⟨x, hx⟩
    · intro r
      exact h1 r
    · intro x y _ _ ihx ihy
      rw [map_add, map_add, ihx, ihy]
    · intro x y _ _ ihx ihy
      rw [map_mul, map_mul, ihx, ihy]
  exact RingHom.ext fun a => key a (hs ▸ Algebra.mem_top)

/-- Morphisms from the spectrum of a finite field into an affine open of a scheme locally of
finite type over a finite field are finite in number. -/
private theorem finite_spec_hom_affineOpen (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (K : Type u) [Field K] [Finite K] (U : X.Opens) (hU : IsAffineOpen U) :
    Finite (Spec (.of K) ⟶ ↑U) := by
  have hle : U ≤ f ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) := by simp
  let g : Γ(Spec (.of k), ⊤) →+* Γ(X, U) := (Scheme.Hom.appLE f ⊤ U hle).hom
  have hg : g.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE f (isAffineOpen_top _) hU hle
  haveI : Finite Γ(Spec (.of k), ⊤) :=
    Finite.of_injective
      ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv : Γ(Spec (.of k), ⊤) → k)
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective
  have hAfin : Finite (Γ(X, U) →+* K) := by
    letI := g.toAlgebra
    obtain ⟨s, hs⟩ := hg.out
    exact finite_ringHom_of_adjoin s hs
  have h1 : Finite (Spec (.of K) ⟶ Spec (Γ(X, U))) := by
    have h2 : Finite (CommRingCat.of (Γ(X, U)) ⟶ CommRingCat.of K) :=
      Finite.of_injective (fun f => f.hom) (fun f g' h => CommRingCat.Hom.ext h)
    exact Finite.of_injective (fun φ => Spec.homEquiv φ) Spec.homEquiv.injective
  exact Finite.of_injective (fun φ : Spec (.of K) ⟶ ↑U => φ ≫ hU.isoSpec.hom)
    (fun φ ψ h => by
      have := congrArg (fun t => t ≫ hU.isoSpec.inv) h
      simpa [Category.assoc] using this)

/-- A scheme locally of finite type and quasi-compact over a finite field has finitely many
points with values in any fixed finite field. -/
private theorem finite_spec_hom (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (K : Type u) [Field K] [Finite K] : Finite (Spec (.of K) ⟶ X) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hpick : ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hx⟩
  choose U hU using hpick
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (s := Set.univ)
    (U := fun x : X => (U x : Set X)) (fun x => (U x : X.Opens).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hU y⟩)
  have hcover : ∀ y : X, ∃ x : X, x ∈ t ∧ y ∈ (U x : X.Opens) := by
    intro y
    have h := ht (Set.mem_univ y)
    simpa using h
  haveI hpiece : ∀ x : X, Finite (Spec (.of K) ⟶ ↑(U x : X.Opens)) :=
    fun x => finite_spec_hom_affineOpen f K (U x : X.Opens) (U x).2
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  haveI : Unique ↥(Spec (.of K)) := inferInstance
  have key : ∀ h : Spec (.of K) ⟶ X,
      ∃ (i : t) (h' : Spec (.of K) ⟶ ↑(U (i : X) : X.Opens)),
        h' ≫ (U (i : X) : X.Opens).ι = h := by
    intro h
    obtain ⟨x, hx, hmem⟩ := hcover (h pt)
    have hrange : Set.range ⇑h ⊆ Set.range ⇑(U x : X.Opens).ι := by
      rw [Scheme.Opens.range_ι]
      intro y hy
      obtain ⟨z, rfl⟩ := hy
      rw [Subsingleton.elim z pt]
      exact hmem
    exact ⟨⟨x, hx⟩, IsOpenImmersion.lift (U x : X.Opens).ι h hrange,
      IsOpenImmersion.lift_fac (U x : X.Opens).ι h hrange⟩
  let F : (Spec (.of K) ⟶ X) → Σ i : t, (Spec (.of K) ⟶ ↑(U (i : X) : X.Opens)) :=
    fun h => ⟨(key h).choose, (key h).choose_spec.choose⟩
  have Ffac : ∀ h, (F h).2 ≫ (U ((F h).1 : X) : X.Opens).ι = h :=
    fun h => (key h).choose_spec.choose_spec
  refine Finite.of_injective F ?_
  intro a b hab
  have h1 := Ffac a
  have h2 := Ffac b
  rw [hab] at h1
  exact h1.symm.trans h2

/-- Paper: §15.2, p. 626. There are finitely many closed points of each
positive degree. The degree-zero set is empty. -/
theorem curveZeta_closedPointsOfDegree_finite (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (m : ℕ) :
    {x : X | x ∈ closedPoints X ∧
      Nat.card (X.residueField x) = Nat.card k ^ m}.Finite := by
  classical
  have hq : 2 ≤ Nat.card k := by
    haveI : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rcases m with _ | m
  · have hempty : {x : X | x ∈ closedPoints X ∧
        Nat.card (X.residueField x) = Nat.card k ^ 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hc
      obtain ⟨n, hn, hncard⟩ := closedPoint_residueField_card_pow f hx
      have h2 : 2 ≤ Nat.card (X.residueField x) := by
        rw [hncard]
        exact le_trans hq (le_self_pow (by omega) (by omega))
      rw [pow_zero] at hc
      omega
    rw [hempty]
    exact Set.finite_empty
  · set S : Set X := {x : X | x ∈ closedPoints X ∧
      Nat.card (X.residueField x) = Nat.card k ^ (m + 1)} with hSdef
    rcases S.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
    · rw [hempty]
      exact Set.finite_empty
    · rw [hSdef] at hx₀
      obtain ⟨hx₀cl, hx₀card⟩ := hx₀
      have hK0 : Nat.card (X.residueField x₀) ≠ 0 := by
        rw [hx₀card]
        exact pow_ne_zero _ (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
      haveI : Finite (X.residueField x₀) := (Nat.card_ne_zero.mp hK0).2
      haveI : Fintype (X.residueField x₀) := Fintype.ofFinite _
      haveI : QuasiCompact f := inferInstance
      haveI : Finite (Spec (.of (↥(X.residueField x₀))) ⟶ X) :=
        finite_spec_hom f (↥(X.residueField x₀))
      let pt : ↥(Spec (.of (↥(X.residueField x₀)))) := default
      have hsub : S ⊆ Set.range (fun h : Spec (.of (↥(X.residueField x₀))) ⟶ X => h pt) := by
        intro x hx
        rw [hSdef] at hx
        obtain ⟨hxcl, hxcard⟩ := hx
        have hx0 : Nat.card (X.residueField x) ≠ 0 := by
          rw [hxcard]
          exact pow_ne_zero _ (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
        haveI : Finite (X.residueField x) := (Nat.card_ne_zero.mp hx0).2
        haveI : Fintype (X.residueField x) := Fintype.ofFinite _
        have hcard : Fintype.card (X.residueField x) =
            Fintype.card (X.residueField x₀) := by
          have h1 : Fintype.card (X.residueField x) = Nat.card (X.residueField x) :=
            (Nat.card_eq_fintype_card).symm
          have h2 : Fintype.card (X.residueField x₀) = Nat.card (X.residueField x₀) :=
            (Nat.card_eq_fintype_card).symm
          rw [h1, h2, hxcard, hx₀card]
        let e : (X.residueField x) ≃+* (X.residueField x₀) :=
          FiniteField.ringEquivOfCardEq hcard
        let h : Spec (.of (↥(X.residueField x₀))) ⟶ X :=
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecResidueField x
        refine ⟨h, ?_⟩
        show (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecResidueField x) pt = x
        exact Scheme.fromSpecResidueField_apply x _
      exact Set.Finite.subset (Set.finite_range _) hsub

/-- Paper: §15.2, p. 626. The number of closed points of degree m over k. -/
noncomputable def curveZetaClosedPointCount (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (m : ℕ) : ℕ :=
  {x : X | x ∈ closedPoints X ∧
    Nat.card (X.residueField x) = Nat.card k ^ m}.ncard

/-- The structure ring map `k →+* κ(x)` at a point of a curve over `k`: the ring map of the
morphism `Spec κ(x) ⟶ Spec k` induced by `X.fromSpecResidueField x ≫ f`. -/
private noncomputable def curveZetaStructMap (f : X ⟶ Spec (.of k)) (x : X) :
    k →+* ↥(X.residueField x) :=
  (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom

omit [Finite k] in
private lemma curveZetaStructMap_spec (f : X ⟶ Spec (.of k)) (x : X) :
    Spec.map (CommRingCat.ofHom (curveZetaStructMap f x)) =
      X.fromSpecResidueField x ≫ f := by
  rw [curveZetaStructMap, CommRingCat.ofHom_hom]
  exact Spec.map_preimage _

/-- A morphism `Spec K ⟶ Spec κ(x)` composed with the structure map of `x` is a morphism over
`k` exactly when the corresponding ring map is a morphism of `k`-algebras. -/
private lemma curveZeta_structMap_comp_iff {K : Type u} [Field K] [Algebra k K]
    (f : X ⟶ Spec (.of k)) (x : X) (ψ : ↥(X.residueField x) →+* K) :
    Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecResidueField x ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) ↔
      ψ.comp (curveZetaStructMap f x) = algebraMap k K := by
  have hspec := curveZetaStructMap_spec f x
  constructor
  · intro h
    rw [← hspec, ← Spec.map_comp] at h
    have h2 := congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h)
    simpa [RingHom.comp_apply] using h2
  · intro h
    rw [← hspec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- A point of a curve over `k` whose residue field maps into a finite field is a closed point. -/
private lemma curveZeta_isClosed_of_residueFieldMap {K : Type u} [Field K] [Algebra k K]
    [Finite K] (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f] (x : X)
    (ψ : ↥(X.residueField x) →+* K) (hψ : ψ.comp (curveZetaStructMap f x) = algebraMap k K) :
    IsClosed ({x} : Set X) := by
  classical
  haveI : Module.Finite k K := Module.Finite.of_finite
  haveI : Unique ↥(Spec (.of K)) := inferInstance
  let pt : ↥(Spec (.of K)) := default
  have hof : CommRingCat.ofHom (curveZetaStructMap f x) ≫ CommRingCat.ofHom ψ =
      CommRingCat.ofHom (algebraMap k K) := by
    rw [← CommRingCat.ofHom_comp, hψ]
  obtain ⟨p, hp⟩ : ∃ p : Spec (.of K) ⟶ X,
      p = Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecResidueField x := ⟨_, rfl⟩
  have hpcomp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [hp, Category.assoc, ← curveZetaStructMap_spec f x, ← Spec.map_comp, hof]
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [IsFinite.SpecMap_iff]
    simpa using RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k K)
  haveI : IsProper (p ≫ f) := hpcomp ▸ inferInstance
  haveI : IsProper p := IsProper.of_comp p f
  have hcl : IsClosedMap ⇑p := Scheme.Hom.isClosedMap p
  have hsub : Set.range ⇑p ⊆ {x} := by
    rintro y ⟨s, rfl⟩
    rw [hp, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have hxmem : x ∈ Set.range ⇑p :=
    ⟨pt, by
      rw [hp, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply x _⟩
  rw [← show Set.range ⇑p = {x} from
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hxmem)]
  exact hcl.isClosed_range

/-- The residue field of a closed point of a curve over `k` is finite over `k` for the structure
map of the point. -/
private lemma curveZeta_moduleFinite_residueField (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] {x : X} (hx : IsClosed ({x} : Set X)) :
    letI := (curveZetaStructMap f x).toAlgebra
    Module.Finite k ↥(X.residueField x) := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth (f := f) (n := 1)
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have h1 : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    (isClosed_singleton_iff_locallyOfFiniteType (X := X)).mp hx
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (curveZetaStructMap f x))) :=
    (curveZetaStructMap_spec f x) ▸ inferInstance
  have hft : RingHom.FiniteType (curveZetaStructMap f x) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h2
  letI := (curveZetaStructMap f x).toAlgebra
  have h3 : Algebra.FiniteType k ↥(X.residueField x) := hft
  exact finite_of_finite_type_of_isJacobsonRing k _

/-- The ring maps from the residue field of a point into `K` that are compatible with its
structure map, regarded as `k`-algebra maps for the structure map itself. -/
private noncomputable def curveZeta_ringHomEquivAlgHom {K : Type u} [Field K] [Algebra k K]
    (f : X ⟶ Spec (.of k)) (x : X) :
    letI := (curveZetaStructMap f x).toAlgebra
    {ψ : ↥(X.residueField x) →+* K // ψ.comp (curveZetaStructMap f x) = algebraMap k K} ≃
      (↥(X.residueField x) →ₐ[k] K) :=
  letI := (curveZetaStructMap f x).toAlgebra
  { toFun := fun ψ =>
      { toFun := ψ.1
        map_one' := map_one ψ.1
        map_mul' := map_mul ψ.1
        map_zero' := map_zero ψ.1
        map_add' := map_add ψ.1
        commutes' := fun r => RingHom.congr_fun ψ.2 r }
    invFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun r => φ.commutes r⟩
    left_inv := fun ψ => Subtype.ext (RingHom.ext fun r => rfl)
    right_inv := fun φ => AlgHom.ext fun r => rfl }

/-- The number of `k`-algebra maps from the residue field of a closed point of degree `d` into a
finite extension of degree divisible by `d` is `d`, and it is `0` otherwise. -/
private lemma curveZeta_natCard_residueFieldMap {K : Type u} [Field K] [Algebra k K] [Finite K]
    (f : X ⟶ Spec (.of k)) (x : X) (d : ℕ)
    (hnd : Nat.card (X.residueField x) = Nat.card k ^ d)
    (hfin : letI := (curveZetaStructMap f x).toAlgebra
      Module.Finite k ↥(X.residueField x)) :
    Nat.card {ψ : ↥(X.residueField x) →+* K //
        ψ.comp (curveZetaStructMap f x) = algebraMap k K} =
      if d ∣ Module.finrank k K then d else 0 := by
  classical
  letI := (curveZetaStructMap f x).toAlgebra
  haveI : Module.Finite k ↥(X.residueField x) := hfin
  have hq : 2 ≤ Nat.card k := by
    have : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hpow : Nat.card ↥(X.residueField x) =
      Nat.card k ^ Module.finrank k ↥(X.residueField x) := Module.natCard_eq_pow_finrank
  have hfl : Module.finrank k ↥(X.residueField x) = d := by
    refine Nat.pow_right_injective hq ?_
    show Nat.card k ^ Module.finrank k ↥(X.residueField x) = Nat.card k ^ d
    rw [← hpow, hnd]
  rw [Nat.card_congr (curveZeta_ringHomEquivAlgHom f x)]
  by_cases h : d ∣ Module.finrank k K
  · have h' : Module.finrank k ↥(X.residueField x) ∣ Module.finrank k K := hfl ▸ h
    rw [if_pos h, ← hfl]
    exact FiniteField.natCard_algHom_of_finrank_dvd h'
  · rw [if_neg h]
    have hempty : IsEmpty (↥(X.residueField x) →ₐ[k] K) := ⟨fun φ => by
      have hd := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨φ⟩
      rw [hfl] at hd
      exact h hd⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- A closed point of degree `d` contributes `d` points over an extension whose degree is a
multiple of `d`. -/
private lemma curveZeta_natCard_fiberOfClosed {K : Type u} [Field K] [Algebra k K] [Finite K]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] (x : X) (d : ℕ)
    (hx : x ∈ closedPoints X) (hnd : Nat.card (X.residueField x) = Nat.card k ^ d)
    (hdvd : d ∣ Module.finrank k K) :
    Nat.card {ψ : ↥(X.residueField x) →+* K //
        ψ.comp (curveZetaStructMap f x) = algebraMap k K} = d := by
  letI := (curveZetaStructMap f x).toAlgebra
  haveI : Module.Finite k ↥(X.residueField x) :=
    curveZeta_moduleFinite_residueField f (by simpa [closedPoints] using hx)
  rw [curveZeta_natCard_residueFieldMap f x d hnd ‹_›, if_pos hdvd]

/-- A point of the curve whose residue field admits a map into `K` that is compatible with the
structure map has degree dividing the degree of `K`. -/
private lemma curveZeta_dvd_finrank_of_fiber {K : Type u} [Field K] [Algebra k K] [Finite K]
    (f : X ⟶ Spec (.of k)) (x : X)
    (ψ : ↥(X.residueField x) →+* K) (hψ : ψ.comp (curveZetaStructMap f x) = algebraMap k K) :
    letI := (curveZetaStructMap f x).toAlgebra
    Module.finrank k ↥(X.residueField x) ∣ Module.finrank k K := by
  letI := (curveZetaStructMap f x).toAlgebra
  exact FiniteField.nonempty_algHom_iff_finrank_dvd.mp
    ⟨{ toFun := ψ
       map_one' := map_one ψ
       map_mul' := map_mul ψ
       map_zero' := map_zero ψ
       map_add' := map_add ψ
       commutes' := fun r => RingHom.congr_fun hψ r }⟩

/-- A sigma type whose fibers carry a predicate is the subtype of the sigma type on which the
predicate holds. -/
private noncomputable def curveZeta_sigmaSubtypeEquiv {α : Type u} (β : α → Type u)
    (q : (a : α) → β a → Prop) :
    ((a : α) × {b : β a // q a b}) ≃ {x : (a : α) × β a // q x.1 x.2} where
  toFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The residue-field fiber of a `k`-morphism, in terms of ring maps rather than of morphisms of
commutative rings. -/
private noncomputable def curveZeta_fiberEquiv {K : Type u} [Field K] [Algebra k K]
    (f : X ⟶ Spec (.of k)) (x : X) :
    {φ : X.residueField x ⟶ ↧K //
        Spec.map φ ≫ X.fromSpecResidueField x ≫ f =
          Spec.map (CommRingCat.ofHom (algebraMap k K))} ≃
      {ψ : ↥(X.residueField x) →+* K //
        ψ.comp (curveZetaStructMap f x) = algebraMap k K} where
  toFun φ := ⟨φ.1.hom, (curveZeta_structMap_comp_iff f x φ.1.hom).mp (by
    rw [CommRingCat.ofHom_hom]
    exact φ.2)⟩
  invFun ψ := ⟨CommRingCat.ofHom ψ.1, (curveZeta_structMap_comp_iff f x ψ.1).mpr ψ.2⟩
  left_inv φ := Subtype.ext (CommRingCat.ofHom_hom φ.1)
  right_inv ψ := Subtype.ext rfl

/-- `k`-morphisms from `Spec K` to a curve are pairs of a point of the curve and a compatible
morphism from its residue field into `K`. -/
private noncomputable def curveZeta_overEquiv {K : Type u} [Field K] [Algebra k K]
    (f : X ⟶ Spec (.of k)) :
    {p : Spec (.of K) ⟶ X // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))} ≃
      (x : X) × {φ : X.residueField x ⟶ ↧K //
        Spec.map φ ≫ X.fromSpecResidueField x ≫ f =
          Spec.map (CommRingCat.ofHom (algebraMap k K))} :=
  ((Scheme.SpecToEquivOfField K X).subtypeEquiv (p := fun p =>
      p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (q := fun b : (x : ↥X) × (X.residueField x ⟶ ↧K) =>
      Spec.map b.2 ≫ X.fromSpecResidueField b.1 ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap k K))) (fun p => by
      have hfac : Spec.map ((Scheme.SpecToEquivOfField K X) p).2 ≫
          X.fromSpecResidueField ((Scheme.SpecToEquivOfField K X) p).1 = p :=
        Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X p
      constructor
      · intro h
        rw [← Category.assoc, hfac]
        exact h
      · intro h
        rw [← Category.assoc, hfac] at h
        exact h)).trans
    (curveZeta_sigmaSubtypeEquiv (fun x => (X.residueField x ⟶ ↧K))
      (fun x φ => Spec.map φ ≫ X.fromSpecResidueField x ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap k K)))).symm

/-- Paper: §15.2, p. 626. The number of points over an extension of degree
`m` is the sum of `d B_d` over the divisors of `m`. -/
theorem curveZeta_extensionPointCount (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (K : Type u) [Field K] [Algebra k K] [Finite K] :
    Nat.card {p : Spec (.of K) ⟶ X // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))} =
      ∑ d ∈ (Module.finrank k K).divisors, d * curveZetaClosedPointCount f d := by
  classical
  have hq : 2 ≤ Nat.card k := by
    have : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  haveI : Module.Finite k K := Module.Finite.of_finite
  have hm : Module.finrank k K ≠ 0 := by
    intro h0
    have hcard : Nat.card K = Nat.card k ^ Module.finrank k K :=
      Module.natCard_eq_pow_finrank
    rw [h0, pow_zero] at hcard
    have : 2 ≤ Nat.card K := by
      have hK : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    omega
  set T : ℕ → Set X := fun d => {x : X | x ∈ closedPoints X ∧
    Nat.card (X.residueField x) = Nat.card k ^ d} with hT
  have hTfin : ∀ d, (T d).Finite := fun d => curveZeta_closedPointsOfDegree_finite f d
  set S : Set X := ⋃ d ∈ (Module.finrank k K).divisors, T d with hS
  set Y : X → Type u := fun x => {φ : X.residueField x ⟶ ↧K //
    Spec.map φ ≫ X.fromSpecResidueField x ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k K))} with hY
  have hmem : ∀ x : X, Y x → x ∈ S := by
    intro x y
    have hy : y.1.hom.comp (curveZetaStructMap f x) = algebraMap k K :=
      (curveZeta_structMap_comp_iff f x y.1.hom).mp (by
        rw [CommRingCat.ofHom_hom]
        exact y.2)
    have hcl : IsClosed ({x} : Set X) :=
      curveZeta_isClosed_of_residueFieldMap f x y.1.hom hy
    letI := (curveZetaStructMap f x).toAlgebra
    haveI : Module.Finite k ↥(X.residueField x) := curveZeta_moduleFinite_residueField f hcl
    have hpow : Nat.card (X.residueField x) =
        Nat.card k ^ Module.finrank k ↥(X.residueField x) := Module.natCard_eq_pow_finrank
    have hdvd : Module.finrank k ↥(X.residueField x) ∣ Module.finrank k K :=
      curveZeta_dvd_finrank_of_fiber f x y.1.hom hy
    rw [hS]
    exact Set.mem_iUnion₂.mpr
      ⟨_, Nat.mem_divisors.mpr ⟨hdvd, hm⟩, hcl, hpow⟩
  have hYfin : ∀ x ∈ S, Finite (Y x) := by
    intro x hx
    rw [hS] at hx
    obtain ⟨d, -, hxT⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hxcl, -⟩ := hxT
    have hcl : IsClosed ({x} : Set X) := hxcl
    letI := (curveZetaStructMap f x).toAlgebra
    haveI : Module.Finite k ↥(X.residueField x) := curveZeta_moduleFinite_residueField f hcl
    haveI : Finite ↥(X.residueField x) := Module.finite_of_finite k
    haveI : Finite (↥(X.residueField x) →+* K) :=
      Finite.of_injective (fun f : ↥(X.residueField x) →+* K => (f : ↥(X.residueField x) → K))
        DFunLike.coe_injective
    haveI : Finite (X.residueField x ⟶ ↧K) :=
      Finite.of_injective (fun φ : X.residueField x ⟶ ↧K => φ.hom)
        (fun a b hab => CommRingCat.hom_ext hab)
    exact Finite.of_injective (fun y : Y x => y.1) (fun a b hab =>
      Subtype.ext (by simpa using hab))
  have hstep1 : Nat.card
      {p : Spec (.of K) ⟶ X // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))} =
      Nat.card ((x : X) × Y x) := Nat.card_congr (curveZeta_overEquiv f)
  have hSfin : S.Finite := by
    rw [hS]
    exact (Finset.finite_toSet _).biUnion (fun d _ => hTfin d)
  have hstep2 : Nat.card ((x : X) × Y x) = ∑ x ∈ hSfin.toFinset, Nat.card (Y x) := by
    haveI : Fintype ↥S := hSfin.fintype
    haveI : ∀ a : ↥S, Finite (Y a.1) := fun a => hYfin a.1 a.2
    have e : ((x : X) × Y x) ≃ ((a : ↥S) × Y a.1) :=
      { toFun := fun a => ⟨⟨a.1, hmem a.1 a.2⟩, a.2⟩
        invFun := fun a => ⟨a.1.1, a.2⟩
        left_inv := fun a => rfl
        right_inv := fun a => by
          obtain ⟨⟨x, hx⟩, y⟩ := a
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma,
      Finset.sum_subtype hSfin.toFinset (fun x => ⟨fun hx =>
        (Set.Finite.mem_toFinset hSfin).mp hx, fun hx =>
        (Set.Finite.mem_toFinset hSfin).mpr hx⟩) (fun x => Nat.card (Y x))]
  have hstep3 : ∑ x ∈ hSfin.toFinset, Nat.card (Y x) =
      ∑ d ∈ (Module.finrank k K).divisors, d * curveZetaClosedPointCount f d := by
    have hSU : hSfin.toFinset =
        (Module.finrank k K).divisors.biUnion (fun d => (hTfin d).toFinset) := by
      ext x
      rw [Set.Finite.mem_toFinset hSfin, Finset.mem_biUnion]
      constructor
      · intro hx
        rw [hS] at hx
        obtain ⟨d, hd, hxT⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨d, Finset.mem_coe.mp hd, (Set.Finite.mem_toFinset (hTfin d)).mpr hxT⟩
      · rintro ⟨d, hd, hxT⟩
        rw [hS]
        exact Set.mem_iUnion₂.mpr
          ⟨d, Finset.mem_coe.mpr hd, (Set.Finite.mem_toFinset (hTfin d)).mp hxT⟩
    have hdisj : Set.PairwiseDisjoint ((Module.finrank k K).divisors : Set ℕ)
        (fun d => (hTfin d).toFinset) := by
      intro d hd d' hd' hne
      refine Finset.disjoint_left.mpr (fun x hx hx' => ?_)
      have h1 : x ∈ T d := (Set.Finite.mem_toFinset (hTfin d)).mp hx
      have h2 : x ∈ T d' := (Set.Finite.mem_toFinset (hTfin d')).mp hx'
      obtain ⟨-, hc1⟩ := h1
      obtain ⟨-, hc2⟩ := h2
      refine hne (Nat.pow_right_injective hq ?_)
      show Nat.card k ^ d = Nat.card k ^ d'
      rw [← hc1, ← hc2]
    rw [hSU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hterm : ∀ x ∈ (hTfin d).toFinset, Nat.card (Y x) = d := by
      intro x hx
      have hxT : x ∈ T d := (Set.Finite.mem_toFinset (hTfin d)).mp hx
      obtain ⟨hxcl, hxq⟩ := hxT
      rw [Nat.card_congr (curveZeta_fiberEquiv f x)]
      exact curveZeta_natCard_fiberOfClosed f x d hxcl hxq
        (Nat.mem_divisors.mp hd).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← Set.ncard_eq_toFinset_card (T d) (hTfin d)]
    rfl
  rw [hstep1, hstep2, hstep3]

/-- A geometric sum in the base `q ≥ 2` is at most twice its last term. -/
private theorem curveZeta_closedPointsOfDegree_bound_of_weil_geom (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, q ^ b ≤ 2 * q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    have h0 : 0 ≤ q ^ n := by positivity
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hq)]

/-- The sum of `√(q^b)` for `b ≤ n` is at most `2 q^n` when `q ≥ 2`. -/
private theorem curveZeta_closedPointsOfDegree_bound_of_weil_geom_sqrt (q : ℝ) (hq : 2 ≤ q)
    (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, Real.sqrt (q ^ b) ≤ 2 * q ^ n := by
  have hs := Real.sq_sqrt (show 0 ≤ q by linarith)
  have hs0 := Real.sqrt_nonneg q
  have hs1 : 1 ≤ Real.sqrt q := by nlinarith
  have hc : 2 + Real.sqrt q ≤ 2 * q := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ, Real.sqrt_mul (by positivity)]
    have h1 : 1 ≤ q ^ n := one_le_pow₀ (by linarith)
    have hX : Real.sqrt (q ^ n) ≤ q ^ n := by
      calc Real.sqrt (q ^ n) ≤ Real.sqrt ((q ^ n) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = q ^ n := Real.sqrt_sq (by positivity)
    calc ∑ b ∈ Finset.Icc 1 n, Real.sqrt (q ^ b) + Real.sqrt (q ^ n) * Real.sqrt q
        ≤ 2 * q ^ n + q ^ n * Real.sqrt q := add_le_add ih (mul_le_mul_of_nonneg_right hX hs0)
      _ = q ^ n * (2 + Real.sqrt q) := by ring
      _ ≤ q ^ n * (2 * q) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2 * (q ^ n * q) := by ring

/-- Möbius inversion of the point counts, with the Weil bound as a hypothesis. -/
private theorem curveZeta_closedPointsOfDegree_bound_of_weil_aux (q g : ℝ) (P : ℕ → ℝ)
    (hq : 2 ≤ q) (hg : 0 ≤ g)
    (hW : ∀ r : ℕ, 0 < r →
      |∑ d ∈ r.divisors, (d : ℝ) * P d - (q ^ r + 1)| ≤ 2 * g * Real.sqrt (q ^ r))
    (m : ℕ) (hm : 0 < m) :
    |P m - q ^ m / m| ≤ (5 + 6 * g) * Real.sqrt (q ^ m) / m := by
  classical
  let N : ℕ → ℝ := fun r ↦ ∑ d ∈ r.divisors, (d : ℝ) * P d
  let E : ℕ → ℝ := fun r ↦ N r - (q ^ r + 1)
  have hEb : ∀ r, 0 < r → |E r| ≤ 2 * g * Real.sqrt (q ^ r) := hW
  have hsum : ∀ r > 0, ∑ i ∈ r.divisors, (((i : ℕ) : ℝ) * P i - if i = 1 then 1 else 0) =
      N r - 1 := by
    intro r hr
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [hr.ne', N]
  have hinv := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp hsum m hm
  have h2 : ∑ i ∈ m.divisors, ((ArithmeticFunction.moebius (m / i) : ℤ) : ℝ) * (N i - 1) =
      (m : ℝ) * P m - if m = 1 then 1 else 0 := by
    rw [← hinv]
    simp only [zsmul_eq_mul]
    exact (Nat.sum_divisorsAntidiagonal'
      (fun a b ↦ ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (N b - 1))).symm
  rw [← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons, Nat.div_self hm,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul] at h2
  set T := ∑ i ∈ m.properDivisors, ((ArithmeticFunction.moebius (m / i) : ℤ) : ℝ) * (N i - 1)
    with hTdef
  have hmain : (m : ℝ) * P m - q ^ m = (if m = 1 then 1 else 0) + E m + T := by
    simp only [E]
    linarith
  have hsub : m.properDivisors ⊆ Finset.Icc 1 (m / 2) := by
    intro i hi
    obtain ⟨⟨c, hc⟩, hlt⟩ := Nat.mem_properDivisors.mp hi
    have hi0 : 0 < i := Nat.pos_of_mem_properDivisors hi
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · simp at hc
        omega
      · simp at hc
        omega
      · omega
    rw [Finset.mem_Icc, Nat.le_div_iff_mul_le (by norm_num)]
    exact ⟨hi0, hc ▸ Nat.mul_le_mul_left i hc2⟩
  have hhalf : q ^ (m / 2) ≤ Real.sqrt (q ^ m) := by
    calc q ^ (m / 2) = Real.sqrt ((q ^ (m / 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (q ^ m) := Real.sqrt_le_sqrt (by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by linarith) (by omega))
  have hT : |T| ≤ ∑ i ∈ m.properDivisors, (q ^ i + 2 * g * Real.sqrt (q ^ i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi0 : 0 < i := Nat.pos_of_mem_properDivisors hi
    have hμ : |((ArithmeticFunction.moebius (m / i) : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hN : |N i - 1| ≤ q ^ i + 2 * g * Real.sqrt (q ^ i) := by
      have h := hEb i hi0
      calc |N i - 1| = |q ^ i + E i| := by
            congr 1
            simp only [E]
            ring
        _ ≤ |q ^ i| + |E i| := abs_add_le _ _
        _ ≤ q ^ i + 2 * g * Real.sqrt (q ^ i) := by
            rw [abs_of_nonneg (by positivity)]
            linarith
    rw [abs_mul]
    calc |((ArithmeticFunction.moebius (m / i) : ℤ) : ℝ)| * |N i - 1|
        ≤ 1 * (q ^ i + 2 * g * Real.sqrt (q ^ i)) :=
          mul_le_mul hμ hN (abs_nonneg _) zero_le_one
      _ = q ^ i + 2 * g * Real.sqrt (q ^ i) := one_mul _
  have hS1 : ∑ i ∈ m.properDivisors, q ^ i ≤ 2 * Real.sqrt (q ^ m) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      ((curveZeta_closedPointsOfDegree_bound_of_weil_geom q hq _).trans (by linarith))
  have hS2 : ∑ i ∈ m.properDivisors, Real.sqrt (q ^ i) ≤ 2 * Real.sqrt (q ^ m) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.sqrt_nonneg _).trans
      ((curveZeta_closedPointsOfDegree_bound_of_weil_geom_sqrt q hq _).trans (by linarith))
  have hsplit : ∑ i ∈ m.properDivisors, (q ^ i + 2 * g * Real.sqrt (q ^ i)) =
      ∑ i ∈ m.properDivisors, q ^ i + 2 * g * ∑ i ∈ m.properDivisors, Real.sqrt (q ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hone : 1 ≤ Real.sqrt (q ^ m) := Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith))
  have hite : |(if m = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have key : |(m : ℝ) * P m - q ^ m| ≤ (5 + 6 * g) * Real.sqrt (q ^ m) := by
    rw [hmain]
    have h3 := abs_add_three (if m = 1 then (1 : ℝ) else 0) (E m) T
    have hE := hEb m hm
    nlinarith [mul_le_mul_of_nonneg_left hS2 (by linarith : (0 : ℝ) ≤ 2 * g)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show P m - q ^ m / m = ((m : ℝ) * P m - q ^ m) / m by field_simp, abs_div,
    abs_of_pos hm']
  exact div_le_div_of_nonneg_right key hm'.le

/-- The numerical estimate used by `curveZeta_closedPointsOfDegree_asymptotic`.
A Weil inequality with coefficient `2g` gives the explicit closed-point error
constant `5 + 6g` in every positive degree. -/
theorem curveZeta_closedPointsOfDegree_bound_of_weil (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (g : ℕ) :
    let q : ℝ := Nat.card k
    let N (r : ℕ) : ℝ := ∑ d ∈ r.divisors, (d : ℝ) * curveZetaClosedPointCount f d
    (∀ r : ℕ, 0 < r → |N r - (q ^ r + 1)| ≤ 2 * g * Real.sqrt (q ^ r)) →
    ∀ m : ℕ, 0 < m → |(curveZetaClosedPointCount f m : ℝ) - q ^ m / m| ≤
      (5 + 6 * (g : ℝ)) * Real.sqrt (q ^ m) / m := by
  intro q N hW m hm
  have hq : (2 : ℝ) ≤ q := by
    have h := Finite.one_lt_card (α := k)
    show (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast h
  exact curveZeta_closedPointsOfDegree_bound_of_weil_aux q g
    (fun d ↦ (curveZetaClosedPointCount f d : ℝ)) hq (Nat.cast_nonneg g) hW m hm

/-- The composite `Spec κ(x) → X → Spec k` is `Spec` of the structure map `k → κ(x)`. -/
private theorem curveZeta_fromSpecResidueField_comp {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    X.fromSpecResidueField x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k _) ≫
      (Scheme.Spec.residueFieldIso (.of k) (f x)).inv ≫ f.residueFieldMap x) := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  simp only [Spec.map_comp, Category.assoc]

/-- A point `Spec K → X` through `x` lies over `k` exactly when its field map is
k-linear for the structure map `k → κ(x)`. -/
private theorem curveZeta_extensionPointCount_isOver_iff {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (K : Type u) [Field K] [Algebra k K] (φ : X.residueField x ⟶ CommRingCat.of K) :
    (Spec.map φ ≫ X.fromSpecResidueField x) ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) ↔
      φ.hom.comp (CommRingCat.ofHom (algebraMap k _) ≫
      (Scheme.Spec.residueFieldIso (.of k) (f x)).inv ≫ f.residueFieldMap x).hom =
        algebraMap k K := by
  rw [Category.assoc, curveZeta_fromSpecResidueField_comp, ← Spec.map_comp,
    Spec.map_inj]
  constructor
  · intro h; exact congrArg CommRingCat.Hom.hom h
  · intro h; ext a; exact congrArg (· a) h

/-- The fixed-curve error constant can absorb finitely many degrees and the term `+ 1`.
For any real sequence `N` and `q ≥ 1`, an estimate
`|N r - q ^ r| ≤ C √(q ^ r)` for all `r ≥ r₀` gives `g : ℕ` with
`|N r - (q ^ r + 1)| ≤ 2 g √(q ^ r)` for every `r ≥ 1`. -/
private theorem curveZeta_pointCount_weil_bound_of_eventually (q : ℝ) (hq : 1 ≤ q)
    (N : ℕ → ℝ) (C : ℝ) (r₀ : ℕ)
    (h : ∀ r : ℕ, r₀ ≤ r → |N r - q ^ r| ≤ C * Real.sqrt (q ^ r)) :
    ∃ g : ℕ, ∀ r : ℕ, 0 < r → |N r - (q ^ r + 1)| ≤ 2 * g * Real.sqrt (q ^ r) := by
  set B : ℝ := ∑ r ∈ Finset.range r₀, |N r - (q ^ r + 1)| with hBdef
  refine ⟨⌈(max C 0 + 1 + B) / 2⌉₊, fun r _ => ?_⟩
  have hs1 : 1 ≤ Real.sqrt (q ^ r) := Real.one_le_sqrt.mpr (one_le_pow₀ hq)
  have hS : 0 ≤ Real.sqrt (q ^ r) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg : max C 0 + 1 + B ≤ 2 * (⌈(max C 0 + 1 + B) / 2⌉₊ : ℝ) := by
    have := Nat.le_ceil ((max C 0 + 1 + B) / 2); linarith
  have hC0 := le_max_right C 0
  calc |N r - (q ^ r + 1)| ≤ (max C 0 + 1 + B) * Real.sqrt (q ^ r) := ?_
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hS
  rcases lt_or_ge r r₀ with hr | hr
  · have : |N r - (q ^ r + 1)| ≤ B :=
      Finset.single_le_sum (f := fun r => |N r - (q ^ r + 1)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hr)
    nlinarith
  · have h1 := h r hr
    have h2 : |N r - (q ^ r + 1)| ≤ |N r - q ^ r| + 1 := by
      calc |N r - (q ^ r + 1)| = |(N r - q ^ r) + (-1)| := by ring_nf
        _ ≤ |N r - q ^ r| + |(-1 : ℝ)| := abs_add_le _ _
        _ = _ := by simp
    have h3 : C * Real.sqrt (q ^ r) ≤ max C 0 * Real.sqrt (q ^ r) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hS
    nlinarith

/-- A finite field has an extension of every positive degree in its own universe (the splitting
field of `X ^ (q ^ r) - X`). -/
private theorem curveZeta_pointCount_weil_bound_exists_extension (r : ℕ) (hr : 0 < r) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Finite K),
      Module.finrank k K = r := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists k
  have := hp
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero r := ⟨hr.ne'⟩
  let P : Polynomial k := Polynomial.X ^ Nat.card k ^ r - Polynomial.X
  let e := Polynomial.IsSplittingField.algEquiv (FiniteField.Extension k p r) P
  have : Module.Finite k P.SplittingField := inferInstance
  refine ⟨P.SplittingField, inferInstance, inferInstance, Module.finite_of_finite k, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq]
  exact FiniteField.finrank_extension k p r


/-- The fixed-curve asymptotic uses a square-root error for all positive extension degrees.
A square-root estimate over sufficiently large extensions suffices by enlarging the constant. -/
private theorem curveZeta_pointCount_weil_bound_of_points (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (C : ℝ) (r₀ : ℕ)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [Finite K], r₀ ≤ Module.finrank k K →
      |(Nat.card {p : Spec (.of K) ⟶ X //
          p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))} : ℝ) - Nat.card K| ≤
        C * Real.sqrt (Nat.card K)) :
    let q : ℝ := Nat.card k
    let N (r : ℕ) : ℝ := ∑ d ∈ r.divisors, (d : ℝ) * curveZetaClosedPointCount f d
    ∃ g : ℕ, ∀ r : ℕ, 0 < r → |N r - (q ^ r + 1)| ≤ 2 * g * Real.sqrt (q ^ r) := by
  intro q N
  have hq : (1 : ℝ) ≤ q := by
    have : 1 ≤ Nat.card k := Finite.one_lt_card.le
    change (1 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast this
  refine curveZeta_pointCount_weil_bound_of_eventually q hq N C (max r₀ 1) fun r hr => ?_
  obtain ⟨K, _, _, _, hK⟩ :=
    curveZeta_pointCount_weil_bound_exists_extension (k := k) r (by omega)
  have hcardK : Nat.card K = Nat.card k ^ r := by
    have : Module.Finite k K := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := k), hK]
  have hN : N r = (Nat.card {p : Spec (.of K) ⟶ X //
      p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))} : ℝ) := by
    rw [curveZeta_extensionPointCount f K, hK, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ => (Nat.cast_mul _ _).symm
  have h1 := h K (by rw [hK]; omega)
  rw [hcardK] at h1
  rw [hN]
  push_cast at h1
  exact h1

/-- An étale chart of a smooth curve: every point has an affine neighbourhood `V` with an étale
ring map `k[t] → Γ(X, V)` extending the `k`-algebra structure. -/
private theorem curveZeta_pointCount_weil_bound_chart (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (g : Polynomial k →+* Γ(X, V)),
      g.Etale ∧ ∀ a : k, g (Polynomial.C a) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom a := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    rw [Subsingleton.elim z (f x)]
    exact e hx
  subst hUtop
  obtain ⟨g, hgC, hg⟩ := RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hf
  let φ : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let ι : Polynomial k ≃+* MvPolynomial (Fin 1) Γ(Spec (.of k), ⊤) :=
    (Polynomial.mapEquiv φ.symm).trans
      ((MvPolynomial.finSuccEquiv Γ(Spec (.of k), ⊤) 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv Γ(Spec (.of k), ⊤) (Fin 0)))).symm.toRingEquiv
  refine ⟨V, hV, hx, g.comp ι.toRingHom, RingHom.Etale.respectsIso.right g ι hg, fun a => ?_⟩
  have h1 : ι (Polynomial.C a) = MvPolynomial.C (φ.symm a) := by
    apply ι.symm.injective
    rw [RingEquiv.symm_apply_apply]
    show Polynomial.C a = (Polynomial.mapEquiv φ.symm).symm
      ((Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv _ (Fin 0)))
        ((MvPolynomial.finSuccEquiv Γ(Spec (.of k), ⊤) 0) (MvPolynomial.C (φ.symm a))))
    have hC : (MvPolynomial.finSuccEquiv Γ(Spec (.of k), ⊤) 0) (MvPolynomial.C (φ.symm a)) =
        Polynomial.C (MvPolynomial.C (φ.symm a)) := by
      have h := RingHom.congr_fun
        (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := Γ(Spec (.of k), ⊤)) 0) (φ.symm a)
      have h2 := congrArg (MvPolynomial.finSuccEquiv Γ(Spec (.of k), ⊤) 0) h
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
        AlgEquiv.apply_symm_apply] at h2
      exact h2.symm
    rw [hC]
    simp
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, h1]
  rw [← RingHom.comp_apply, hgC]
  rfl

/-- The affine charts of a smooth curve have Krull dimension at most one. -/
private theorem curveZeta_pointCount_weil_bound_dim (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ ringKrullDim Γ(X, W) ≤ 1 := by
  obtain ⟨V, hV, hx, g, hg, -⟩ := curveZeta_pointCount_weil_bound_chart f x
  refine ⟨V, hV, hx, ?_⟩
  algebraize [g]
  have h1 : ringKrullDim Γ(X, V) ≤ ringKrullDim (Polynomial k) := by
    refine Order.krullDim_le_of_strictMono
      (fun q : PrimeSpectrum Γ(X, V) ↦ PrimeSpectrum.comap (algebraMap (Polynomial k) _) q)
      fun a b hab ↦ ?_
    have hle : a.asIdeal ≤ b.asIdeal := hab.le
    refine lt_of_le_of_ne (show a.asIdeal.comap (algebraMap (Polynomial k) _) ≤ b.asIdeal.comap _
      from Ideal.comap_mono hle) fun h ↦ hab.ne ?_
    ext1
    exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := Polynomial k) a.asIdeal b.asIdeal hle
      (congrArg PrimeSpectrum.asIdeal h)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simpa using h1

/-- The points over `k` lying over a finite set of points of `X` are bounded independently of the
field of values: a point of `X` with residue field `κ(x)` carries at most `[κ(x) : k]` of them. -/
private theorem curveZeta_pointCount_weil_bound_outside (f : X ⟶ Spec (.of k)) (S : Set X)
    (hS : S.Finite) :
    ∃ D : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Finite K],
      Nat.card {p : Spec (.of K) ⟶ X // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
        p (IsLocalRing.closedPoint K) ∈ S} ≤ D := by
  classical
  let alg : ∀ x : X, k →+* X.residueField x := fun x => (CommRingCat.ofHom (algebraMap k _) ≫
      (Scheme.Spec.residueFieldIso (.of k) (f x)).inv ≫ f.residueFieldMap x).hom
  let T := hS.toFinset
  refine ⟨∑ x ∈ T, @Module.finrank k (X.residueField x) _ _ (alg x).toAlgebra.toModule,
    fun K _ _ _ => ?_⟩
  let G : X → Type u := fun x => {φ : X.residueField x ⟶ CommRingCat.of K //
    φ.hom.comp (alg x) = algebraMap k K}
  have hG : ∀ x, Finite (G x) ∧ Nat.card (G x) ≤
      @Module.finrank k (X.residueField x) _ _ (alg x).toAlgebra.toModule := by
    intro x
    letI := (alg x).toAlgebra
    let e : G x ≃ (X.residueField x →ₐ[k] K) :=
      { toFun := fun φ ↦ { φ.1.hom with commutes' := fun r ↦ congrArg (· r) φ.2 }
        invFun := fun ψ ↦ ⟨CommRingCat.ofHom ψ.toRingHom, RingHom.ext ψ.commutes⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    rcases isEmpty_or_nonempty (X.residueField x →ₐ[k] K) with h | h
    · exact ⟨e.finite_iff.2 inferInstance, by simp⟩
    · obtain ⟨ψ⟩ := h
      have : Finite (X.residueField x) := Finite.of_injective _ ψ.toRingHom.injective
      have : Module.Finite k (X.residueField x) := Module.Finite.of_finite
      exact ⟨e.finite_iff.2 inferInstance, card_algHom_le_finrank k _ K⟩
  let Ψ : {p : Spec (.of K) ⟶ X // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
      p (IsLocalRing.closedPoint K) ∈ S} → Σ x : T, G x := fun p =>
    ⟨⟨(Scheme.SpecToEquivOfField K X p.1).1, by
        rw [Set.Finite.mem_toFinset]; exact p.2.2⟩,
      ⟨(Scheme.SpecToEquivOfField K X p.1).2, by
        have h := p.2.1
        conv_lhs at h => rw [← (Scheme.SpecToEquivOfField K X).symm_apply_apply p.1]
        exact (curveZeta_extensionPointCount_isOver_iff f _ K _).1 h⟩⟩
  have hΨ : Function.Injective Ψ := by
    intro p p' h
    apply Subtype.ext
    apply (Scheme.SpecToEquivOfField K X).injective
    have h1 := congrArg (fun z : Σ x : T, G x =>
      (⟨z.1.1, z.2.1⟩ : Σ x : X, X.residueField x ⟶ CommRingCat.of K)) h
    exact h1
  have : ∀ x : T, Finite (G x) := fun x => (hG x).1
  calc Nat.card _ ≤ Nat.card (Σ x : T, G x) := Nat.card_le_card_of_injective _ hΨ
    _ = ∑ x : T, Nat.card (G x) := Nat.card_sigma
    _ ≤ ∑ x : T, @Module.finrank k (X.residueField x) _ _ (alg x).toAlgebra.toModule :=
        Finset.sum_le_sum fun x _ => (hG x).2
    _ = _ := Finset.sum_coe_sort T (fun x => @Module.finrank k (X.residueField x) _ _
        (alg x).toAlgebra.toModule)

/-- **Weil's bound for the curve**, in the form required by
`curveZeta_pointCount_weil_bound_of_points`: points over large finite extensions `K` number
`#K + O(√#K)`. An étale chart `V` gives, through `RiemannMasullo.WeilBound.weil_etale`, the bound on
a basic open `V' ⊆ V`; the finitely many points outside `V'` contribute a bounded amount. -/
private theorem curveZeta_pointCount_weil_bound_main (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] :
    ∃ (C : ℝ) (r₀ : ℕ), ∀ (K : Type u) [Field K] [Algebra k K] [Finite K],
      r₀ ≤ Module.finrank k K →
      |(Nat.card {p : Spec (.of K) ⟶ X //
          p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))} : ℝ) - Nat.card K| ≤
        C * Real.sqrt (Nat.card K) := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  -- `X` and its base change to `k̄` are integral
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have hXint : IsIntegral X := isIntegral_of_smoothOfRelativeDimension_one f
  set L := AlgebraicClosure k
  set g := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : ConnectedSpace ↥(Limits.pullback f g : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.snd f g)
  have : IsIntegral (Limits.pullback f g : Scheme.{u}) :=
    isIntegral_of_smoothOfRelativeDimension_one (Limits.pullback.snd f g)
  -- an étale chart
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨V, hV, hx₀, φ, hφ, hφC⟩ := curveZeta_pointCount_weil_bound_chart f x₀
  have : Nonempty V := ⟨⟨x₀, hx₀⟩⟩
  let := sectionsAlgebra f V
  let : Algebra (Polynomial k) Γ(X, V) := φ.toAlgebra
  have : IsScalarTower k (Polynomial k) Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq fun a => (hφC a).symm
  have : Algebra.Etale (Polynomial k) Γ(X, V) := hφ
  have : IsDomain (TensorProduct k Γ(X, V) L) := isDomain_tensor_of_isIntegral_pullback f hV
  obtain ⟨s, hs0, C, n₀, hW⟩ := RiemannMasullo.WeilBound.weil_etale.{u, u, u} (k := k) (B := Γ(X, V))
  -- the basic open `V'`
  set s' : Γ(X, V) := algebraMap (Polynomial k) Γ(X, V) s
  have hs'0 : s' ≠ 0 :=
    (map_ne_zero_iff _ RiemannMasullo.WeilBound.algebraMap_injective_of_etale).2 hs0
  set V' := X.basicOpen s'
  have hV' : IsAffineOpen V' := hV.basicOpen s'
  have hV'ne : (V' : Set X).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hs'0
    rw [← basicOpen_eq_bot_iff]
    exact SetLike.coe_injective (h.trans TopologicalSpace.Opens.coe_bot.symm)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hcompl : ((V' : Set X)ᶜ).Finite :=
    finite_compl_of_ringKrullDim_le_one (curveZeta_pointCount_weil_bound_dim f) hV'ne
  obtain ⟨D, hD⟩ := curveZeta_pointCount_weil_bound_outside f _ hcompl
  -- `Γ(X, V')` is `Γ(X, V)[1/s']`
  have hloc := hV.isLocalization_basicOpen s'
  let e : Localization.Away s' ≃ₐ[Γ(X, V)] Γ(X, V') :=
    IsLocalization.algEquiv (Submonoid.powers s') _ _
  let := sectionsAlgebra f V'
  let ek : Localization.Away s' ≃ₐ[k] Γ(X, V') :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun a => by
      rw [IsScalarTower.algebraMap_apply k Γ(X, V) (Localization.Away s')]
      have hres : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top ≫
          X.presheaf.map (homOfLE <| X.basicOpen_le s' : V' ⟶ V).op =
          (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V' le_top :=
        congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
          (Scheme.Hom.appLE_map f le_top (homOfLE <| X.basicOpen_le s' : V' ⟶ V).op)
      have := congrArg (fun h => CommRingCat.Hom.hom h a) hres
      simp only [AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
      exact this
  refine ⟨C + D, n₀, fun K _ _ _ hK => ?_⟩
  have : Fintype K := Fintype.ofFinite K
  have h1 := hW K hK
  have hcount : Nat.card (Localization.Away s' →ₐ[k] K) = Nat.card (Γ(X, V') →ₐ[k] K) :=
    Nat.card_congr (AlgEquiv.arrowCongr ek AlgEquiv.refl)
  have hin := card_points_affineOpen f hV' K
  have hout := hD K
  have : Finite (Spec (.of K) ⟶ X) := finite_spec_hom f K
  set P : (Spec (.of K) ⟶ X) → Prop := fun p => p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K))
  set Q : (Spec (.of K) ⟶ X) → Prop := fun p => p (IsLocalRing.closedPoint K) ∈ V'
  have hsplit : Nat.card {p // P p} = Nat.card {p // P p ∧ Q p} + Nat.card {p // P p ∧ ¬ Q p} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr ((Equiv.sumCompl (fun p : {p // P p} => Q p.1)).symm.trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)
        (Equiv.subtypeSubtypeEquivSubtypeInter P (fun p => ¬ Q p))))
  have hNin : (Nat.card {p // P p ∧ Q p} : ℝ) = Nat.card (Localization.Away s' →ₐ[k] K) := by
    rw [hcount]; exact_mod_cast hin
  have hNout : (Nat.card {p // P p ∧ ¬ Q p} : ℝ) ≤ D := by exact_mod_cast hout
  have hNout0 : (0 : ℝ) ≤ Nat.card {p // P p ∧ ¬ Q p} := by positivity
  have hsq : (1 : ℝ) ≤ Real.sqrt (Nat.card K) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  rw [Nat.card_eq_fintype_card (α := K)] at hsq ⊢
  change |(Nat.card {p // P p} : ℝ) - _| ≤ _
  rw [hsplit, Nat.cast_add, hNin]
  calc |(Nat.card (Localization.Away s' →ₐ[k] K) : ℝ) + Nat.card {p // P p ∧ ¬ Q p} -
        Fintype.card K|
      ≤ |(Nat.card (Localization.Away s' →ₐ[k] K) : ℝ) - Fintype.card K| +
          Nat.card {p // P p ∧ ¬ Q p} := by
        rw [show (Nat.card (Localization.Away s' →ₐ[k] K) : ℝ) + Nat.card {p // P p ∧ ¬ Q p} -
          Fintype.card K = ((Nat.card (Localization.Away s' →ₐ[k] K) : ℝ) - Fintype.card K) +
          Nat.card {p // P p ∧ ¬ Q p} by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hNout0]
    _ ≤ C * Real.sqrt (Fintype.card K) + D * Real.sqrt (Fintype.card K) := by
        gcongr
        exact hNout.trans (le_mul_of_one_le_right (by positivity) hsq)
    _ = (C + D) * Real.sqrt (Fintype.card K) := by ring

/-- Paper: §15.2, p. 626. The genus of the smooth proper curve over the finite field
`k` is the dimension of its first structure-sheaf cohomology group over `k`.
Over a finite field this dimension is the base-`#k` logarithm of the group's cardinality. -/
noncomputable def curveZetaGenus {k : Type u} [Field k] [Finite k] (_f : X ⟶ Spec (.of k)) : ℕ :=
  let O := (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙
    forget₂ RingCat.{u} AddCommGrpCat.{u})).obj X.sheaf
  Nat.log (Nat.card k) (Nat.card (Sheaf.H.{u} O 1))

/-- Over a field of size `q`, the first structure-sheaf
cohomology group of a smooth proper geometrically connected curve has `q^g` elements. -/
theorem curveZetaGenus_card_hOne (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] :
    let O := (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u})).obj X.sheaf
    Nat.card (Sheaf.H.{u} O 1) = Nat.card k ^ curveZetaGenus f := by
  sorry

/-- Classical input: Hartshorne, *Algebraic Geometry*, III, Theorem 5.1 (cohomology of projective space).
The projective line has genus zero. This checks the genus convention at
the boundary case of the maximal-curve root assertion on p. 626. -/
theorem curveZetaProjectiveLine_genus (k : Type u) [Field k] [Finite k] :
    curveZetaGenus (curveZetaProjectiveSpace k 1).hom = 0 := by
  sorry

/-- Classical input: Tsfasman and Vlăduţ [TsV], *Algebraic-Geometric Codes*, §2.3 (Weil bound).
Paper: §15.2, p. 626. In every positive extension degree the Weil bound
for the point count has coefficient twice the genus of this curve. The divisor
sum is the extension point count by `curveZeta_extensionPointCount`. -/
theorem curveZeta_pointCount_weil_bound (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] :
    let q : ℝ := Nat.card k
    let N (r : ℕ) : ℝ := ∑ d ∈ r.divisors, (d : ℝ) * curveZetaClosedPointCount f d
    ∀ r : ℕ, 0 < r → |N r - (q ^ r + 1)| ≤ 2 * (curveZetaGenus f : ℝ) * Real.sqrt (q ^ r) := by
  sorry

/-- Paper: §15.2, p. 626. For each fixed curve, the degree-`m` closed-point
count is `q^m/m` with error `O_X(q^(m/2)/m)` as `m` tends to infinity. -/
theorem curveZeta_closedPointsOfDegree_asymptotic (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] :
    let q : ℝ := Nat.card k
    (fun m : ℕ ↦ (curveZetaClosedPointCount f m : ℝ) - q ^ m / m) =O[Filter.atTop]
      (fun m : ℕ ↦ Real.sqrt (q ^ m) / m) := by
  intro q
  obtain ⟨C, r₀, h⟩ := curveZeta_pointCount_weil_bound_main f
  obtain ⟨g, hW⟩ := curveZeta_pointCount_weil_bound_of_points f C r₀ fun K _ _ _ hK => h K hK
  refine Asymptotics.IsBigO.of_bound (5 + 6 * (g : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have h := curveZeta_closedPointsOfDegree_bound_of_weil f g hW m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt (q ^ m) / m by positivity), ← mul_div_assoc]
  exact h

/-- Paper: §15.2, p. 626. The multiplicities of the repeated local factors
are unbounded as the positive degree varies. -/
theorem curveZeta_closedPointCount_unbounded (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (b : ℕ) :
    ∃ m : ℕ, 0 < m ∧ b < curveZetaClosedPointCount f m := by
  let q : ℝ := Nat.card k
  have hq : 1 < q := by
    change (1 : ℝ) < Nat.card k
    exact_mod_cast (Finite.one_lt_card (α := k))
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C, hC⟩ := (curveZeta_closedPointsOfDegree_asymptotic f).bound
  let B : ℝ := 2 * ((b : ℝ) + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hsize : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) / q ^ m < B⁻¹ := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hq
    simpa only [pow_one] using h.eventually_lt_const (inv_pos.mpr hB)
  have herr := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) ((2 * C) ^ 2)
  obtain ⟨m, hm, hc, he, hb⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hC.and (herr.and hsize))).exists
  refine ⟨m, by omega, ?_⟩
  generalize curveZetaClosedPointCount f m = count at hc ⊢
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hqm : 0 < q ^ m := pow_pos hq0 _
  change |(count : ℝ) - q ^ m / m| ≤
    C * |Real.sqrt (q ^ m) / m| at hc
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg (q ^ m)) hmR.le), ← mul_div_assoc] at hc
  have hhalf : C * Real.sqrt (q ^ m) ≤ q ^ m / 2 := by
    have hs := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le he) (Real.sqrt_nonneg (q ^ m))
    nlinarith only [hs, Real.sq_sqrt hqm.le]
  have hsmall : q ^ m / m - (count : ℝ) ≤ q ^ m / m / 2 := by
    have hneg := (neg_le_abs ((count : ℝ) - q ^ m / m)).trans hc
    have hdiv := div_le_div_of_nonneg_right hhalf hmR.le
    rw [div_right_comm] at hdiv
    linarith only [hneg, hdiv]
  have hlarge : (b : ℝ) + 1 < q ^ m / m / 2 := by
    have h := (div_lt_iff₀ hqm).mp hb
    have h' : (m : ℝ) < q ^ m / B := by
      simpa only [div_eq_mul_inv, mul_comm] using h
    have h'' := (lt_div_iff₀ hB).mp h'
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (lt_div_iff₀ hmR).mpr
    dsimp only [B] at h''
    nlinarith only [h'']
  exact Nat.cast_lt.mp (show (b : ℝ) < count by linarith only [hsmall, hlarge])

/-- Paper: §15.2, p. 626. A curve is maximal over a field of square
cardinality `q²` if it attains the upper Weil bound over that field. -/
def curveZetaIsMaximal {k : Type u} [Field k] [Finite k] (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f] (q : ℕ) : Prop :=
  Nat.card k = q ^ 2 ∧ Nat.card {p : Spec (.of k) ⟶ X // p ≫ f = 𝟙 _} =
    q ^ 2 + 1 + 2 * curveZetaGenus f * q

/-- Paper: §15.2, p. 626. The monic polynomial `P₁(T)` of degree `2g` is
specified by its reciprocal, the numerator of the curve zeta function.
Deviation: Lean uses the reciprocal zeta numerator to specify the polynomial.
The paper takes the characteristic polynomial of geometric Frobenius on étale cohomology. -/
def curveZetaHasFrobeniusPolynomial (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (P : Polynomial ℂ) : Prop :=
  P.Monic ∧ P.natDegree = 2 * curveZetaGenus f ∧ ∀ s : {s : ℂ // 1 < s.re},
    let u := (Nat.card k : ℂ) ^ (-s.val)
    curveZetaEulerProduct f s * (1 - u) * (1 - (Nat.card k : ℂ) * u) = P.reverse.eval u

-- TODO(prerequisite): To state the cohomological identification on p. 626 one
-- needs geometric Frobenius on rational étale H¹ after geometric base change.
-- Its characteristic polynomial must equal the polynomial specified above.

/-- Paper: §15.2, p. 626. The Frobenius polynomial of a maximal curve over
a field of size `q²` is `(T + q)^(2g)`. -/
theorem curveZeta_maximal_frobeniusPolynomial (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (q : ℕ) (hmax : curveZetaIsMaximal f q) :
    curveZetaHasFrobeniusPolynomial f ((Polynomial.X + Polynomial.C (q : ℂ)) ^ (2 * curveZetaGenus f)) := by
  sorry

/-- Neither denominator factor of the rational zeta formula vanishes on `Re(s) > 1`. -/
private theorem curveZeta_denominator_ne_zero {c : ℕ} (hc : 1 < c)
    (s : {s : ℂ // 1 < s.re}) :
    let u := (c : ℂ) ^ (-s.val)
    (1 - u) * (1 - (c : ℂ) * u) ≠ 0 := by
  intro u
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := zero_lt_one.trans hcR
  have hu : ‖u‖ = (c : ℝ) ^ (-s.val.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h₁ : ‖u‖ < 1 := by
    rw [hu]
    exact Real.rpow_lt_one_of_one_lt_of_neg hcR (by linarith [s.property])
  have h₂ : ‖(c : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast, hu]
    calc
      (c : ℝ) * (c : ℝ) ^ (-s.val.re) = (c : ℝ) ^ (1 + (-s.val.re)) := by
        rw [Real.rpow_add hc0, Real.rpow_one]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hcR (by linarith [s.property])
  exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ by simp [← h] at h₁)
    (sub_ne_zero.mpr fun h ↦ by simp [← h] at h₂)

/-- The reciprocal of `(T + c)^n` evaluated at `u` is `(1 + cu)^n`. -/
private theorem curveZeta_eval_reverse_X_add_C_pow (c u : ℂ) (n : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ n).reverse.eval u = (1 + c * u) ^ n := by
  have h1 : (1 : Polynomial ℂ).reverse = 1 := by
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  have hX : (Polynomial.X : Polynomial ℂ).reverse = 1 := by
    simpa only [one_mul, h1] using (Polynomial.reverse_mul_X (1 : Polynomial ℂ))
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, Polynomial.reverse_mul_of_domain, Polynomial.eval_mul, ih,
      Polynomial.reverse_add_C, hX]
    simp [pow_succ]

/-- Paper: §15.2, p. 626. The maximal curve has zeta numerator
`(1 + qu)^(2g)` in the coordinate `u = (q²)⁻ˢ`. The equality on the half-plane
of the Euler product identifies the rational continuation. -/
theorem curveZeta_maximal_eulerProduct (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (q : ℕ) (hmax : curveZetaIsMaximal f q) (s : {s : ℂ // 1 < s.re}) :
    let u := (Nat.card k : ℂ) ^ (-s.val)
    curveZetaEulerProduct f s = (1 + q * u) ^ (2 * curveZetaGenus f) /
      ((1 - u) * (1 - (Nat.card k : ℂ) * u)) := by
  intro u
  have h := (curveZeta_maximal_frobeniusPolynomial f q hmax).2.2 s
  change curveZetaEulerProduct f s * (1 - u) * (1 - (Nat.card k : ℂ) * u) =
    ((Polynomial.X + Polynomial.C (q : ℂ)) ^ (2 * curveZetaGenus f)).reverse.eval u at h
  rw [curveZeta_eval_reverse_X_add_C_pow] at h
  exact (eq_div_iff (curveZeta_denominator_ne_zero
    (Finite.one_lt_card (α := k)) s)).mpr (by rwa [← mul_assoc])

/-- A finite field's cardinality can be a square only with square root greater than one. -/
private theorem curveZeta_one_lt_of_card_eq_sq {q : ℕ} (hq : Nat.card k = q ^ 2) : 1 < q := by
  have hk : 1 < Nat.card k := Finite.one_lt_card
  exact lt_of_not_ge fun h ↦ (not_le_of_gt (hq ▸ hk))
    (by simpa only [one_pow] using Nat.pow_le_pow_left h 2)

/-- Paper: §15.2, p. 626. The numerator vanishes at `-1/q`, away from the
central point and the denominator zeros, when the genus is positive. -/
theorem curveZeta_maximal_numerator_root (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (q : ℕ) (hmax : curveZetaIsMaximal f q) (hg : 0 < curveZetaGenus f) :
    let u : ℂ := -1 / q
    (1 + q * u) ^ (2 * curveZetaGenus f) = 0 ∧ u ≠ 1 / q ∧
      (1 - u) * (1 - q ^ 2 * u) ≠ 0 := by
  intro u
  have hq := curveZeta_one_lt_of_card_eq_sq hmax.1
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hnum : 1 + (q : ℂ) * u = 0 := by
    dsimp only [u]
    field_simp
    ring
  have h₁ : 1 - u ≠ 0 := by
    change (1 : ℂ) - (-1 / q) ≠ 0
    exact_mod_cast (show (1 : ℝ) - (-1 / q) ≠ 0 by
      rw [neg_div, sub_neg_eq_add]
      positivity)
  have h₂ : 1 - (q : ℂ) ^ 2 * u ≠ 0 := by
    have h : 1 - (q : ℂ) ^ 2 * u = 1 + q := by
      dsimp only [u]
      field_simp
      ring
    rw [h]
    exact_mod_cast (show (1 : ℕ) + q ≠ 0 by omega)
  refine ⟨by rw [hnum, zero_pow (by omega)], ?_, mul_ne_zero h₁ h₂⟩
  intro h
  have heq := congrArg (fun z : ℂ ↦ z * q) h
  change (-1 / (q : ℂ)) * q = (1 / (q : ℂ)) * q at heq
  rw [div_mul_cancel₀ _ hqC, div_mul_cancel₀ _ hqC] at heq
  norm_num at heq

/-- Paper: §15.2, p. 626. When the genus is at least two the noncentral zero
of the maximal curve has order twice its genus. -/
theorem curveZeta_maximal_zero_order (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (q : ℕ) (hmax : curveZetaIsMaximal f q) (hg : 2 ≤ curveZetaGenus f) :
    meromorphicOrderAt (fun u : ℂ ↦ (1 + q * u) ^ (2 * curveZetaGenus f) /
      ((1 - u) * (1 - (Nat.card k : ℂ) * u))) (-1 / q) = (2 * curveZetaGenus f : ℕ) := by
  let a : ℂ := -1 / q
  let N : ℂ → ℂ := fun u ↦ 1 + q * u
  let D : ℂ → ℂ := fun u ↦ (1 - u) * (1 - (Nat.card k : ℂ) * u)
  have h := curveZeta_maximal_numerator_root f q hmax (by omega)
  change N a ^ (2 * curveZetaGenus f) = 0 ∧ _ ∧ _ at h
  have hN : N a = 0 := by
    by_contra hn
    exact pow_ne_zero _ hn h.1
  have hD : D a ≠ 0 := by
    dsimp only [D]
    rw [hmax.1, Nat.cast_pow]
    exact h.2.2
  have hq : (q : ℂ) ≠ 0 := by
    have := curveZeta_one_lt_of_card_eq_sq hmax.1
    exact_mod_cast (show q ≠ 0 by omega)
  have hNa : AnalyticAt ℂ N a := by dsimp only [N]; fun_prop
  have hDa : AnalyticAt ℂ D a := by dsimp only [D]; fun_prop
  have hNd : HasDerivAt N (q : ℂ) a := by
    simpa [N] using ((hasDerivAt_id a).const_mul (q : ℂ)).const_add 1
  have hNo : meromorphicOrderAt N a = 1 := by
    rw [hNa.meromorphicOrderAt_eq,
      hNa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hN (hNd.deriv.symm ▸ hq)]
    rfl
  change meromorphicOrderAt (N ^ (2 * curveZetaGenus f) / D) a = _
  rw [meromorphicOrderAt_div (hNa.meromorphicAt.pow _) hDa.meromorphicAt,
    meromorphicOrderAt_pow hNa.meromorphicAt, hNo, hDa.meromorphicOrderAt_eq,
    hDa.analyticOrderAt_eq_zero.mpr hD, mul_one]
  change (↑(2 * curveZetaGenus f) : WithTop ℤ) - 0 = _
  rw [sub_zero]

/-- Classical input: Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Theorem 1.5.15 (Riemann–Roch).
Paper: §15.2, p. 626. At a rational point `P`, the Riemann–Roch space
`L((g + 1)P)` contains two linearly independent functions. They are regular
away from `P`, and multiplication by the `(g+1)`st power of its maximal ideal
makes them regular at `P`. -/
theorem curveZeta_riemannRoch_at_point (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (P : Spec (.of k) ⟶ X) (hP : P ≫ f = 𝟙 _) :
    letI := curveZeta_integral f
    letI := (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom.toAlgebra
    let xP := P (IsLocalRing.closedPoint k)
    let regular (x : X) := Set.range (algebraMap (X.presheaf.stalk x) X.functionField)
    ∃ v : Fin 2 → X.functionField, LinearIndependent k v ∧ ∀ i,
      (∀ x ≠ xP, v i ∈ regular x) ∧
      ∀ b ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk xP)) ^ (curveZetaGenus f + 1),
        algebraMap (X.presheaf.stalk xP) X.functionField b * v i ∈ regular xP := by
  sorry

/-- Paper: §15.2, p. 626. At a rational point, Riemann–Roch gives a
nonconstant map defined over the constant field with degree at most `g + 1`.
This bounds the gonality over that field. -/
theorem curveZeta_exists_map_degree_le_genus_add_one (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (P : Spec (.of k) ⟶ X) (hP : P ≫ f = 𝟙 _) :
    ∃ π : X ⟶ (curveZetaProjectiveSpace k 1).left,
      π ≫ (curveZetaProjectiveSpace k 1).hom = f ∧ (∃ x y : X, π x ≠ π y) ∧
      ∀ t, π.finrank t ≤ curveZetaGenus f + 1 := by
  sorry

/-- Paper: §15.2, p. 626. On a maximal curve of genus at least two there
is a nonconstant map over the base field whose degree is strictly less than
the multiplicity of the noncentral zero. Hence the gonality bound fails. -/
theorem curveZeta_maximal_zero_order_gt_degree (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (q : ℕ) (hmax : curveZetaIsMaximal f q) (hg : 2 ≤ curveZetaGenus f) :
    ∃ π : X ⟶ (curveZetaProjectiveSpace k 1).left,
      π ≫ (curveZetaProjectiveSpace k 1).hom = f ∧ (∃ x y : X, π x ≠ π y) ∧
      ∀ t, (π.finrank t : ℤ) < meromorphicOrderAt
        (fun u : ℂ ↦ (1 + q * u) ^ (2 * curveZetaGenus f) /
          ((1 - u) * (1 - (Nat.card k : ℂ) * u))) (-1 / q) := by
  have hcard : 0 < Nat.card {p : Spec (.of k) ⟶ X // p ≫ f = 𝟙 _} := by
    rw [hmax.2]
    omega
  obtain ⟨⟨P, hP⟩⟩ := (Nat.card_pos_iff.mp hcard).1
  obtain ⟨π, hover, hnc, hdeg⟩ := curveZeta_exists_map_degree_le_genus_add_one f P hP
  refine ⟨π, hover, hnc, fun t ↦ ?_⟩
  rw [curveZeta_maximal_zero_order f q hmax hg]
  have ht : π.finrank t < 2 * curveZetaGenus f := by
    have := hdeg t
    omega
  exact WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr ht)

section PlaneCurves

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The reduced closed locus of a polynomial in the projective plane. The two
curve equations on pp. 626–627 are homogeneous and define smooth hypersurfaces. -/
noncomputable def curveZetaPlaneCurve (P : MvPolynomial (Fin 3) k) :
    Over (Spec (.of k)) :=
  let Z := (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k) P).compl
  Over.mk ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫
    (curveZetaProjectiveSpace k 2).hom)

/-- Paper: §15.2, p. 626. The Hermitian plane curve is the projective closure
of `y^q + y = x^(q+1)`. -/
noncomputable def curveZetaHermitian (k : Type u) [Field k] (q : ℕ) : Over (Spec (.of k)) :=
  let x := MvPolynomial.X (R := k) (0 : Fin 3)
  let y := MvPolynomial.X (R := k) (1 : Fin 3)
  let z := MvPolynomial.X (R := k) (2 : Fin 3)
  curveZetaPlaneCurve (y ^ q * z + y * z ^ q - x ^ (q + 1))

/-- Classical input: Fuhrmann, Garcia and Torres [FGT], *On Maximal Curves*, J. Number Theory 67 (1997), 29–51.
Paper: §15.2, p. 588. The Hermitian example is a smooth proper geometrically
connected curve over the field of `q²` elements. -/
theorem curveZetaHermitian_curve (q : ℕ) (hq : Nat.card k = q ^ 2) :
    let f := (curveZetaHermitian k q).hom
    SmoothOfRelativeDimension 1 f ∧ IsProper f ∧ GeometricallyConnected f := by
  sorry

/-- Classical input: Fuhrmann, Garcia and Torres [FGT], *On Maximal Curves*, J. Number Theory 67 (1997), 29–51.
Paper: §15.2, p. 588. The Hermitian curve over the field of `q²` elements
has genus `q(q-1)/2`. -/
theorem curveZetaHermitian_genus (q : ℕ) (hq : Nat.card k = q ^ 2) :
    curveZetaGenus (curveZetaHermitian k q).hom = q * (q - 1) / 2 := by
  sorry

/-- The q-power Frobenius on the field of size `q²` has a fixed field of size `q`. -/
private theorem curveZetaHermitian_frobenius {q : ℕ} (hq : Nat.card k = q ^ 2) :
    ∃ σ : k →+* k, (∀ x, σ x = x ^ q) ∧ Nat.card (σ.eqLocusField (RingHom.id k)) = q := by
  classical
  let p := ringChar k
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k p
  have hdiv : q ∣ p ^ (n : ℕ) := by
    rw [← hn, ← Nat.card_eq_fintype_card, hq, pow_two]
    exact dvd_mul_right q q
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have : Fact p.Prime := ⟨hp⟩
  let σ := iterateFrobenius k p m
  have hσ (x : k) : σ x = x ^ q := by
    change x ^ (p ^ m) = x ^ q
    rw [← hm]
  refine ⟨σ, hσ, ?_⟩
  have hk : 1 < Nat.card k := Finite.one_lt_card
  have hq' := curveZeta_one_lt_of_card_eq_sq hq
  let P : Polynomial k := Polynomial.X ^ q - Polynomial.X
  let Q : Polynomial k := Polynomial.X ^ Nat.card k - Polynomial.X
  have hP : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq'
  have hQ : Q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hk
  have hdvd : P ∣ Q := by
    have h := sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial k) ^ q) Polynomial.X q
    rw [← pow_mul, ← pow_two] at h
    change P ∣ Polynomial.X ^ Nat.card k - Polynomial.X
    rw [hq]
    simpa only [P, sub_add_sub_cancel] using dvd_add h (dvd_refl P)
  have hsP := (Polynomial.splits_X_pow_nat_card_sub_X (K := k)).of_dvd hQ hdvd
  have hroots : Q.roots = (Finset.univ : Finset k).val := by
    simpa only [Q, Nat.card_eq_fintype_card] using FiniteField.roots_X_pow_card_sub_X k
  have hn := Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hQ hdvd)
    (hroots ▸ Finset.nodup (Finset.univ : Finset k))
  let e : σ.eqLocusField (RingHom.id k) ≃ {a : k // a ∈ P.roots.toFinset} :=
    Equiv.subtypeEquivRight fun a ↦ by
      rw [RingHom.mem_eqLocusField, RingHom.id_apply, hσ, Multiset.mem_toFinset,
        Polynomial.mem_roots hP]
      simp [Polynomial.IsRoot, P, sub_eq_zero]
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Multiset.toFinset_card_of_nodup hn,
    ← hsP.natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_X hq']

/-- Paper: §15.2, p. 626. The trace equation gives `q³` rational points on
the affine chart of the Hermitian curve. -/
theorem curveZetaHermitian_affine_count (q : ℕ) (hq : Nat.card k = q ^ 2) :
    Nat.card {p : k × k // p.2 ^ q + p.2 = p.1 ^ (q + 1)} = q ^ 3 := by
  classical
  have hq' := curveZeta_one_lt_of_card_eq_sq hq
  obtain ⟨σ, hσ, hcardF⟩ := curveZetaHermitian_frobenius hq
  have hσ₂ (x : k) : σ (σ x) = x := by
    rw [hσ, hσ, ← pow_mul, ← pow_two, ← hq]
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
  let F := σ.eqLocusField (RingHom.id k)
  let τ : k →+ F :=
    { toFun := fun y ↦ ⟨σ y + y, by
        change σ (σ y + y) = σ y + y
        rw [map_add, hσ₂, add_comm]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y z ↦ Subtype.ext (by
        change σ (y + z) + (y + z) = (σ y + y) + (σ z + z)
        rw [map_add]
        abel) }
  have hτ (y : k) : ((τ y : F) : k) = σ y + y := rfl
  have hsurj : Function.Surjective τ := by
    let P : Polynomial k := Polynomial.X ^ q + Polynomial.X
    have hdeg : P.natDegree = q := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      simpa using hq'
    have hP : P ≠ 0 := fun h ↦ by simp [h] at hdeg; omega
    have hcard : P.natDegree < Cardinal.mk k := by
      have h : P.natDegree < Nat.card k := by
        rw [hdeg, hq]
        calc
          q = q * 1 := (mul_one q).symm
          _ < q * q := Nat.mul_lt_mul_of_pos_left hq' (by omega)
          _ = q ^ 2 := (pow_two q).symm
      have := Fintype.ofFinite k
      rwa [Cardinal.mk_fintype, Nat.cast_lt, ← Nat.card_eq_fintype_card]
    obtain ⟨y, hy⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card P hP hcard
    have hy' : τ y ≠ 0 := fun h ↦ hy (by
      simpa [P, hτ, hσ] using congrArg (fun a : F ↦ (a : k)) h)
    intro a
    let c : F := a / τ y
    have hc : σ (c : k) = c := c.property
    refine ⟨(c : k) * y, Subtype.ext ?_⟩
    rw [hτ, map_mul, hc, ← mul_add, ← hτ]
    exact congrArg (fun t : F ↦ (t : k)) (div_mul_cancel₀ a hy')
  have hfiber (a : F) : Nat.card {y : k // τ y = a} = Nat.card τ.ker := by
    obtain ⟨y, hy⟩ := hsurj a
    let e : {z : k // τ z = a} ≃ τ.ker :=
      { toFun := fun z ↦ ⟨z.val - y, by simp [map_sub, z.property, hy]⟩
        invFun := fun z ↦ ⟨z.val + y, by
          rw [map_add, show τ z.val = 0 from z.property, zero_add, hy]⟩
        left_inv := fun z ↦ Subtype.ext (sub_add_cancel z.val y)
        right_inv := fun z ↦ Subtype.ext (add_sub_cancel_right z.val y) }
    exact Nat.card_congr e
  have : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card k = q * Nat.card τ.ker := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv τ), Nat.card_sigma]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hcardF]
  have hker : Nat.card τ.ker = q := by
    apply Nat.mul_left_cancel (show 0 < q by omega)
    rw [← hcard, hq, pow_two]
  let norm (x : k) : F := ⟨x ^ (q + 1), by
    change σ (x ^ (q + 1)) = x ^ (q + 1)
    rw [pow_succ, map_mul, ← hσ x, hσ₂, mul_comm]⟩
  let e : {p : k × k // p.2 ^ q + p.2 = p.1 ^ (q + 1)} ≃
      Σ x : k, {y : k // τ y = norm x} :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, Subtype.ext (by simpa [hτ, hσ, norm] using p.property)⟩⟩
      invFun := fun p ↦ ⟨(p.1, p.2.val), by
        simpa [hτ, hσ, norm] using congrArg (fun a : F ↦ (a : k)) p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have := Fintype.ofFinite k
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hfiber, hker, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hq, pow_succ _ 2]

/-- The three homogeneous coordinates generate the graded ring over its degree-zero part. -/
private theorem curveZetaPlaneChart_adjoin (k : Type u) [Field k] :
    let A := MvPolynomial.homogeneousSubmodule (Fin 3) k
    Algebra.adjoin (A 0) (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) = ⊤ := by
  intro A
  let : IsScalarTower k (A 0) (MvPolynomial (Fin 3) k) := IsScalarTower.of_algebraMap_eq' rfl
  apply Subalgebra.restrictScalars_injective k
  rw [Subalgebra.restrictScalars_top, ← top_le_iff, ← MvPolynomial.adjoin_range_X]
  exact Algebra.adjoin_le fun _ hz ↦ Algebra.subset_adjoin hz

open HomogeneousLocalization in
/-- Evaluating the homogeneous coordinates with coordinate `i` equal to one determines a
unique map from the coordinate ring of that chart. -/
private theorem curveZetaPlaneChart_eval (k : Type u) [Field k] (i : Fin 3)
    (a : Fin 3 → k) (ha : a i = 1) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 3) k
    let x : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
    let hx : ∀ j, x j ∈ A 1 := MvPolynomial.isHomogeneous_X k
    let R := Away A (x i)
    let c := (algebraMap (A 0) R).comp (algebraMap k (A 0))
    ∃ r : R →+* k, r.comp c = RingHom.id k ∧
      (∀ (Q : MvPolynomial (Fin 3) k) (d : ℕ) (hQ : Q ∈ A d),
        r (Away.isLocalizationElem (hx i) hQ) = MvPolynomial.eval a Q) ∧
      ∀ s : R →+* k, s.comp c = RingHom.id k →
        (∀ j, s (Away.isLocalizationElem (hx i) (hx j)) = a j) → s = r := by
  classical
  intro A x hx R c
  let g := MvPolynomial.eval a
  have hgi : g (x i) = 1 := by simpa [g, x] using ha
  have hunit : IsUnit (g (x i)) := hgi ▸ isUnit_one
  let S := Localization.Away (x i)
  let lift : S →+* k := IsLocalization.Away.lift (x i) hunit
  let r : R →+* k := lift.comp (algebraMap R S)
  have hlift (Q : MvPolynomial (Fin 3) k) : lift (algebraMap _ S Q) = g Q :=
    IsLocalization.Away.lift_eq (x i) hunit Q
  have hconst : r.comp c = RingHom.id k := by
    ext b
    change lift (Localization.mk (MvPolynomial.C b) 1) = b
    rw [Localization.mk_eq_mk', IsLocalization.mk'_one, hlift]
    exact MvPolynomial.eval_C _
  have heval (Q : MvPolynomial (Fin 3) k) (d : ℕ) (hQ : Q ∈ A d) :
      r (Away.isLocalizationElem (hx i) hQ) = g Q := by
    let z : Submonoid.powers (x i) := ⟨x i ^ d, ⟨d, rfl⟩⟩
    change lift (Localization.mk (Q ^ 1) z) = g Q
    rw [pow_one, Localization.mk_eq_mk']
    have hz := congrArg lift (IsLocalization.mk'_spec S Q z)
    rw [map_mul] at hz
    change lift (IsLocalization.mk' S Q z) * lift (algebraMap _ S (x i ^ d)) =
      lift (algebraMap _ S Q) at hz
    simpa only [hlift, map_pow, hgi, one_pow, mul_one] using hz
  refine ⟨r, hconst, heval, fun s hs hsx ↦ ?_⟩
  let t : Fin 3 → R := fun j ↦ Away.isLocalizationElem (hx i) (hx j)
  have hts (j : Fin 3) : s (t j) = r (t j) := by
    rw [hsx j, heval _ 1 (hx j)]
    exact (MvPolynomial.eval_X _).symm
  have hcoeff (b : A 0) : s (algebraMap (A 0) R b) = r (algebraMap (A 0) R b) := by
    have hb : (b : MvPolynomial (Fin 3) k) ∈ (1 : Submodule k (MvPolynomial (Fin 3) k)) := by
      simpa only [A, MvPolynomial.homogeneousSubmodule_zero] using b.2
    obtain ⟨v, hv⟩ := Submodule.mem_one.mp hb
    have hb' : algebraMap k (A 0) v = b := Subtype.ext hv
    rw [← hb']
    exact (RingHom.congr_fun hs v).trans (RingHom.congr_fun hconst v).symm
  have hgen := curveZetaPlaneChart_adjoin k
  ext z
  have hz : z ∈ Submodule.span (A 0) {Away.mk A (hx i) n (∏ j, x j ^ b j)
      (h ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ hx j) |
      (n : ℕ) (b : Fin 3 → ℕ) (h : ∑ j, b j • (1 : ℕ) = n • 1)} := by
    rw [Away.span_mk_prod_pow_eq_top (hx i) x hgen (fun _ ↦ 1) hx]
    trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, b, hb, rfl⟩ := hz
    have hprod : (∏ j, t j ^ b j) = Away.mk A (hx i) n (∏ j, x j ^ b j)
        (hb ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ hx j) := by
      let e : Submonoid.powers (x i) := ⟨x i, Submonoid.mem_powers _⟩
      have htval (j : Fin 3) : (t j).val = Localization.mk (x j) e := by
        simp [t, e, Away.isLocalizationElem, Away.val_mk]
      apply val_injective _
      change (algebraMap R S) (∏ j, t j ^ b j) = _
      have hval (y : R) : (algebraMap R S) y = y.val := rfl
      simp only [map_prod, map_pow]
      simp only [hval, htval, Away.val_mk]
      have hp (j : Fin 3) : Localization.mk (x j) e ^ b j =
          Localization.mk (x j ^ b j) (e ^ b j) := Localization.mk_pow _ _ _
      simp_rw [hp]
      rw [Localization.mk_prod]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Finset.prod_pow_eq_pow_sum]
      rw [show ∑ j, b j = n from by simpa using hb]
    rw [← hprod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, map_pow, hts]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ heq₁ heq₂ => rw [map_add, map_add, heq₁, heq₂]
  | smul b z _ heq => rw [Algebra.smul_def, map_mul, map_mul, hcoeff, heq]

open HomogeneousLocalization in
/-- In a projective-plane chart the rational points have normalized coordinates, and a
homogeneous polynomial cuts out the points where its evaluation vanishes. -/
private theorem curveZetaPlaneChart_points (k : Type u) [Field k] (i : Fin 3) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 3) k
    let f : Proj A ⟶ Spec (.of k) :=
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
    let P := {p : Spec (.of k) ⟶ Proj A // p ≫ f = 𝟙 _}
    let chart (Q : MvPolynomial (Fin 3) k) (p : P) := p.val default ∈ Proj.basicOpen A Q
    ∃ e : {a : Fin 3 → k // a i = 1} ≃ {p : P // chart (MvPolynomial.X i) p},
      ∀ a (Q : MvPolynomial (Fin 3) k) (d : ℕ), 0 < d → Q ∈ A d →
        (chart Q (e a).val ↔ MvPolynomial.eval a.val Q ≠ 0) := by
  classical
  intro A f P chart
  let x : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  let hx : ∀ j, x j ∈ A 1 := MvPolynomial.isHomogeneous_X k
  let R := Away A (x i)
  let c : k →+* R := (algebraMap (A 0) R).comp (algebraMap k (A 0))
  let E := {r : R →+* k // r.comp c = RingHom.id k}
  let t (j : Fin 3) : R := Away.isLocalizationElem (hx i) (hx j)
  have hti : t i = 1 := by
    let d : Submonoid.powers (x i) := ⟨x i, Submonoid.mem_powers _⟩
    apply val_injective _
    rw [show (t i).val = Localization.mk (x i) d from by
      simp [t, d, Away.isLocalizationElem, Away.val_mk], val_one]
    exact Localization.mk_self d
  let ratio (r : E) : {a : Fin 3 → k // a i = 1} :=
    ⟨fun j ↦ r.val (t j), by change r.val (t i) = 1; rw [hti, map_one]⟩
  have hratio : Function.Bijective ratio := by
    constructor
    · intro r s hrs
      obtain ⟨v, _, hev, huniq⟩ := curveZetaPlaneChart_eval k i (ratio s).val (ratio s).property
      apply Subtype.ext
      refine (huniq r.val r.property fun j ↦ ?_).trans (huniq s.val s.property fun _ ↦ rfl).symm
      exact congrArg (fun a : {a : Fin 3 → k // a i = 1} ↦ a.val j) hrs
    · intro a
      obtain ⟨r, hr, hev, _⟩ := curveZetaPlaneChart_eval k i a.val a.property
      refine ⟨⟨r, hr⟩, Subtype.ext (funext fun j ↦ ?_)⟩
      exact (hev (x j) 1 (hx j)).trans (MvPolynomial.eval_X _)
  let ι := Proj.awayι A (x i) (hx i) Nat.one_pos
  have hι : ι ≫ f = Spec.map (CommRingCat.ofHom c) := by
    change ι ≫ (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))) = _
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hbase (r : R →+* k) :
      (Spec.map (CommRingCat.ofHom r) ≫ ι) ≫ f = 𝟙 _ ↔ r.comp c = RingHom.id k := by
    rw [Category.assoc, hι, ← Spec.map_comp, ← Spec.map_id, Spec.map_injective.eq_iff]
    exact ⟨congrArg CommRingCat.Hom.hom, congrArg CommRingCat.ofHom⟩
  let point (r : E) : {p : P // chart (x i) p} :=
    ⟨⟨Spec.map (CommRingCat.ofHom r.val) ≫ ι, (hbase r.val).mpr r.property⟩, by
      change (Spec.map (CommRingCat.ofHom r.val) ≫ ι) default ∈ Proj.basicOpen A (x i)
      rw [Scheme.Hom.comp_apply, ← Proj.opensRange_awayι A _ (hx i) Nat.one_pos]
      exact ⟨_, rfl⟩⟩
  have hpoint : Function.Bijective point := by
    constructor
    · intro r s hrs
      have h : Spec.map (CommRingCat.ofHom r.val) ≫ ι =
          Spec.map (CommRingCat.ofHom s.val) ≫ ι := congrArg (fun p ↦ p.val.val) hrs
      exact Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono ι).mp h)))
    · intro p
      have hrange : Set.range p.val.val ⊆ Set.range ι := by
        rintro _ ⟨z, rfl⟩
        rw [Subsingleton.elim z default]
        change p.val.val default ∈ ι.opensRange
        rw [Proj.opensRange_awayι A _ (hx i) Nat.one_pos]
        exact p.property
      let p' := IsOpenImmersion.lift ι p.val.val hrange
      let r := (Spec.preimage p').hom
      have hr : Spec.map (CommRingCat.ofHom r) ≫ ι = p.val.val :=
        (congrArg (· ≫ ι) (Spec.map_preimage p')).trans (IsOpenImmersion.lift_fac ..)
      exact ⟨⟨r, (hbase r).mp (hr ▸ p.val.property)⟩, Subtype.ext (Subtype.ext hr)⟩
  have hmem (r : E) (Q : MvPolynomial (Fin 3) k) (d : ℕ) (hd : 0 < d) (hQ : Q ∈ A d) :
      chart Q (point r).val ↔ MvPolynomial.eval (ratio r).val Q ≠ 0 := by
    obtain ⟨v, _, hev, huniq⟩ := curveZetaPlaneChart_eval k i (ratio r).val (ratio r).property
    have hv : r.val = v := huniq r.val r.property fun _ ↦ rfl
    change (Spec.map (CommRingCat.ofHom r.val) ≫ ι) default ∈ Proj.basicOpen A Q ↔ _
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
      Proj.awayι_preimage_basicOpen A (hx i) Nat.one_pos hQ hd, Spec.map_apply]
    change r.val (Away.isLocalizationElem (hx i) hQ) ∉ (⊥ : Ideal k) ↔ _
    rw [hv, hev]
    exact not_congr Ideal.mem_bot
  let e := Equiv.ofBijective ratio hratio
  refine ⟨e.symm.trans (Equiv.ofBijective point hpoint), fun a Q d hd hQ ↦ ?_⟩
  change chart Q (point (e.symm a)).val ↔ MvPolynomial.eval a.val Q ≠ 0
  rw [hmem _ Q d hd hQ, show ratio (e.symm a) = a from e.apply_symm_apply a]

/-- Rational points of the reduced subscheme of a closed set are the rational points of
the ambient scheme that land in that set. -/
private theorem curveZetaClosedLocus_card {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (Z : TopologicalSpace.Closeds Y) :
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    Nat.card {p : Spec (.of k) ⟶ I.subscheme // p ≫ (I.subschemeι ≫ f) = 𝟙 _} =
      Nat.card {p : {p : Spec (.of k) ⟶ Y // p ≫ f = 𝟙 _} // p.val default ∈ Z} := by
  classical
  intro I
  let j := I.subschemeι
  let C := {p : Spec (.of k) ⟶ I.subscheme // p ≫ (j ≫ f) = 𝟙 _}
  let R := {p : {p : Spec (.of k) ⟶ Y // p ≫ f = 𝟙 _} // p.val default ∈ Z}
  have hj : Set.range j = (Z : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let point (p : C) : R := ⟨⟨p.val ≫ j, by rw [Category.assoc]; exact p.property⟩, by
    change (p.val ≫ j) default ∈ (Z : Set Y)
    rw [← hj, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩⟩
  refine Nat.card_congr (Equiv.ofBijective point ⟨?_, ?_⟩)
  · intro p p' h
    apply Subtype.ext
    exact (cancel_mono j).mp (congrArg (fun z : R ↦ z.val.val) h)
  · intro p
    have hp : Set.range p.val.val ⊆ (Z : Set Y) := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z default]
      exact p.property
    have : QuasiCompact p.val.val := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
    have hker : j.ker ≤ p.val.val.ker := by
      change I.subschemeι.ker ≤ _
      rw [Scheme.IdealSheafData.ker_subschemeι]
      have hsupp : p.val.val.ker.support ≤ Z := by
        change (p.val.val.ker.support : Set Y) ⊆ (Z : Set Y)
        rw [Scheme.Hom.support_ker]
        exact closure_minimal hp Z.isClosed
      refine (Scheme.IdealSheafData.vanishingIdeal_antimono hsupp).trans ?_
      rw [Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.le_def]
      intro U z hz
      rw [Scheme.IdealSheafData.radical_ideal, Ideal.mem_radical_iff] at hz
      obtain ⟨n, hn⟩ := hz
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker, map_pow] at hn
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
      exact IsReduced.eq_zero _ ⟨n, hn⟩
    let p' := IsClosedImmersion.lift j p.val.val hker
    have hfac : p' ≫ j = p.val.val := IsClosedImmersion.lift_fac _ _ _
    refine ⟨⟨p', ?_⟩, Subtype.ext (Subtype.ext hfac)⟩
    change p' ≫ (j ≫ f) = 𝟙 _
    rw [← Category.assoc, hfac]
    exact p.val.property

/-- The projective closure of a plane equation has the affine point count plus one when
its only point on the last-coordinate hyperplane is `[0 : 1 : 0]`. -/
private theorem curveZetaPlaneCurve_card (Q : MvPolynomial (Fin 3) k) {d : ℕ}
    (hd : 0 < d) (hQ : Q.IsHomogeneous d)
    (hinfty : ∀ a : Fin 3 → k, a 2 = 0 → MvPolynomial.eval a Q = 0 → a 0 = 0)
    (hpoint : MvPolynomial.eval ![0, 1, 0] Q = 0) :
    let E := curveZetaPlaneCurve Q
    Nat.card {p : Spec (.of k) ⟶ E.left // p ≫ E.hom = 𝟙 _} =
      Nat.card {p : k × k // MvPolynomial.eval ![p.1, p.2, 1] Q = 0} + 1 := by
  classical
  intro E
  let A := MvPolynomial.homogeneousSubmodule (Fin 3) k
  let f : Proj A ⟶ Spec (.of k) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
  let Z := (Proj.basicOpen A Q).compl
  let P := {p : Spec (.of k) ⟶ Proj A // p ≫ f = 𝟙 _}
  let chart (Q' : MvPolynomial (Fin 3) k) (p : P) := p.val default ∈ Proj.basicOpen A Q'
  let R := {p : P // ¬ chart Q p}
  have hC := curveZetaClosedLocus_card f Z
  change Nat.card {p : Spec (.of k) ⟶ E.left // p ≫ E.hom = 𝟙 _} = Nat.card R at hC
  rw [hC]
  let x : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hcover (p : P) : ∃ i, chart (x i) p := by
    have h := Proj.iSup_basicOpen_eq_top' A x
      (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X k i⟩) (curveZetaPlaneChart_adjoin k)
    exact TopologicalSpace.Opens.mem_iSup.mp
      (show p.val default ∈ ⨆ i, Proj.basicOpen A (x i) from by rw [h]; trivial)
  choose e he using curveZetaPlaneChart_points k
  have hchart (i l : Fin 3) (a : {a : Fin 3 → k // a i = 1}) :
      chart (x l) (e i a).val ↔ a.val l ≠ 0 := by
    simpa only [x, MvPolynomial.eval_X] using
      he i a (x l) 1 Nat.one_pos (MvPolynomial.isHomogeneous_X k l)
  have heq (i : Fin 3) (a : {a : Fin 3 → k // a i = 1}) :
      ¬ chart Q (e i a).val ↔ MvPolynomial.eval a.val Q = 0 :=
    (not_congr (he i a Q d hd hQ)).trans not_not
  let isAffine (p : R) := chart (x 2) p.val
  let coords : k × k ≃ {a : Fin 3 → k // a 2 = 1} :=
    { toFun := fun p ↦ ⟨![p.1, p.2, 1], by simp⟩
      invFun := fun a ↦ (a.val 0, a.val 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun a ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i <;> simp [a.property]) }
  let eSwap : {p : {p : P // chart (x 2) p} // ¬ chart Q p.val} ≃ {p : R // isAffine p} :=
    { toFun := fun p ↦ ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      invFun := fun p ↦ ⟨⟨p.val.val, p.property⟩, p.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eAff : {p : k × k // MvPolynomial.eval ![p.1, p.2, 1] Q = 0} ≃
      {p : R // isAffine p} :=
    ((Equiv.subtypeEquiv coords (fun _ ↦ Iff.rfl)).trans
      (Equiv.subtypeEquiv (e 2) (fun a ↦ (heq 2 a).symm))).trans eSwap
  let aInf : {a : Fin 3 → k // a 1 = 1} := ⟨![0, 1, 0], by simp⟩
  let pInf : {p : R // ¬ isAffine p} :=
    ⟨⟨(e 1 aInf).val, (heq 1 aInf).mpr hpoint⟩, fun hp ↦ (hchart 1 2 aInf).mp hp (by simp [aInf])⟩
  have huniq (p : {p : R // ¬ isAffine p}) : pInf = p := by
    have hzero (i : Fin 3) (hi : chart (x i) p.val.val) :
        let a := (e i).symm ⟨p.val.val, hi⟩
        a.val 2 = 0 ∧ a.val 0 = 0 := by
      intro a
      have ha : (e i a).val = p.val.val := congrArg Subtype.val ((e i).apply_symm_apply _)
      have hz : a.val 2 = 0 := by
        by_contra hn
        apply p.property
        change chart (x 2) p.val.val
        rw [← ha]
        exact (hchart i 2 a).mpr hn
      exact ⟨hz, hinfty a.val hz ((heq i a).mp (ha.symm ▸ p.val.property))⟩
    have h1 : chart (x 1) p.val.val := by
      obtain ⟨i, hi⟩ := hcover p.val.val
      fin_cases i
      · exact (one_ne_zero (((e 0).symm ⟨p.val.val, hi⟩).property.symm.trans (hzero 0 hi).2)).elim
      · exact hi
      · exact (p.property hi).elim
    let a := (e 1).symm ⟨p.val.val, h1⟩
    have hza := hzero 1 h1
    change a.val 2 = 0 ∧ a.val 0 = 0 at hza
    have ha : aInf = a := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [aInf, a.property, hza.1, hza.2]
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fun b ↦ (e 1 b).val) ha).trans
      (congrArg Subtype.val ((e 1).apply_symm_apply _))
  let eInf : PUnit.{1} ≃ {p : R // ¬ isAffine p} :=
    Equiv.ofBijective (fun _ ↦ pInf)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun p ↦ ⟨PUnit.unit, huniq p⟩⟩
  let eTotal := (Equiv.sumCongr eAff eInf).trans
    (Equiv.sumCompl isAffine)
  rw [← Nat.card_congr eTotal, Nat.card_sum, Nat.card_unique (α := PUnit.{1})]

/-- Paper: §15.2, p. 626. With its unique point at infinity the Hermitian
curve has `q³ + 1` rational points, attaining the upper Weil bound. -/
theorem curveZetaHermitian_maximal (q : ℕ) (hq : Nat.card k = q ^ 2) :
    let c := curveZetaHermitian_curve q hq
    letI := c.1
    letI := c.2.1
    letI := c.2.2
    curveZetaIsMaximal (curveZetaHermitian k q).hom q := by
  intro c
  let := c.1
  let := c.2.1
  let := c.2.2
  let E := curveZetaHermitian k q
  have hq' := curveZeta_one_lt_of_card_eq_sq hq
  let x := MvPolynomial.X (R := k) (0 : Fin 3)
  let y := MvPolynomial.X (R := k) (1 : Fin 3)
  let z := MvPolynomial.X (R := k) (2 : Fin 3)
  let Q := y ^ q * z + y * z ^ q - x ^ (q + 1)
  have hx : (x ^ (q + 1)).IsHomogeneous (q + 1) := MvPolynomial.isHomogeneous_X_pow _ _
  have hy : (y ^ q * z).IsHomogeneous (q + 1) :=
    (MvPolynomial.isHomogeneous_X_pow _ _).mul (MvPolynomial.isHomogeneous_X k _)
  have hz : (y * z ^ q).IsHomogeneous (q + 1) := by
    simpa only [Nat.add_comm 1 q] using
      (MvPolynomial.isHomogeneous_X k (1 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X_pow (R := k) (2 : Fin 3) q)
  have hQ : Q.IsHomogeneous (q + 1) := (hy.add hz).sub hx
  have hinfty (a : Fin 3 → k) (ha : a 2 = 0) (heq : MvPolynomial.eval a Q = 0) :
      a 0 = 0 := by
    simpa [Q, x, y, z, ha, zero_pow (show q ≠ 0 by omega)] using heq
  have hi : MvPolynomial.eval ![0, 1, 0] Q = 0 := by
    simp [Q, x, y, z, zero_pow (show q ≠ 0 by omega)]
  have hcard := curveZetaPlaneCurve_card Q (by omega) hQ hinfty hi
  have haff : Nat.card {p : k × k // MvPolynomial.eval ![p.1, p.2, 1] Q = 0} = q ^ 3 := by
    simpa [Q, x, y, z, sub_eq_zero] using curveZetaHermitian_affine_count q hq
  have hpoints : Nat.card {p : Spec (.of k) ⟶ E.left // p ≫ E.hom = 𝟙 _} = q ^ 3 + 1 :=
    hcard.trans (congrArg (· + 1) haff)
  refine ⟨hq, ?_⟩
  change Nat.card {p : Spec (.of k) ⟶ E.left // p ≫ E.hom = 𝟙 _} =
    q ^ 2 + 1 + 2 * curveZetaGenus E.hom * q
  rw [hpoints, curveZetaHermitian_genus q hq]
  have hmod : q * (q - 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · simp [h]
    · have : (q - 1) % 2 = 0 := by omega
      simp [this]
  have htwo : 2 * (q * (q - 1) / 2) = q * (q - 1) := by omega
  rw [htwo]
  calc
    q ^ 3 + 1 = ((q - 1) + 1) * q ^ 2 + 1 := by rw [Nat.sub_add_cancel (by omega)]; ring
    _ = q ^ 2 + 1 + q * (q - 1) * q := by ring

/-- Paper: §15.2, p. 626. The homogeneous equation for `y² = x³ − x` used over
the field of three elements and its quadratic extension. -/
noncomputable def curveZetaEllipticExampleEquation (k : Type u) [Field k] : MvPolynomial (Fin 3) k :=
  let x := MvPolynomial.X (R := k) (0 : Fin 3)
  let y := MvPolynomial.X (R := k) (1 : Fin 3)
  let z := MvPolynomial.X (R := k) (2 : Fin 3)
  y ^ 2 * z - x ^ 3 + x * z ^ 2

/-- Paper: §15.2, p. 626. The plane cubic as a curve over the constant field. -/
noncomputable def curveZetaEllipticExample (k : Type u) [Field k] : Over (Spec (.of k)) :=
  curveZetaPlaneCurve (curveZetaEllipticExampleEquation k)

/-- The inclusion of the cubic into the projective plane in its displayed coordinates. -/
noncomputable def curveZetaEllipticExampleInclusion (k : Type u) [Field k] :
    (curveZetaEllipticExample k).left ⟶ (curveZetaProjectiveSpace k 2).left :=
  let Z := (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k)
    (curveZetaEllipticExampleEquation k)).compl
  (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι

end PlaneCurves

/-- Paper: §15.2, p. 626. The smooth elliptic curve over the field of three
elements has four rational points, giving Frobenius trace zero. -/
theorem curveZetaEllipticExample_card_three :
    let E := curveZetaEllipticExample (ZMod 3)
    Nat.card {p : Spec (.of (ZMod 3)) ⟶ E.left // p ≫ E.hom = 𝟙 _} = 4 := by
  intro E
  let Q := curveZetaEllipticExampleEquation (ZMod 3)
  have hQ : Q.IsHomogeneous 3 := by
    have hx := MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 3)
    have hy := MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 3)
    have hz := MvPolynomial.isHomogeneous_X (ZMod 3) (2 : Fin 3)
    exact (((hy.pow 2).mul hz).sub (hx.pow 3)).add (hx.mul (hz.pow 2))
  have hinfty (a : Fin 3 → ZMod 3) (ha : a 2 = 0) (heq : MvPolynomial.eval a Q = 0) :
      a 0 = 0 := by
    simpa [Q, curveZetaEllipticExampleEquation, ha] using heq
  have hi : MvPolynomial.eval ![0, 1, 0] Q = 0 := by
    simp [Q, curveZetaEllipticExampleEquation]
  have hcard := curveZetaPlaneCurve_card Q (by decide : 0 < 3) hQ hinfty hi
  have heval (p : ZMod 3 × ZMod 3) :
      MvPolynomial.eval ![p.1, p.2, 1] Q = p.2 ^ 2 := by
    simp [Q, curveZetaEllipticExampleEquation, ZMod.pow_card]
  let e : {p : ZMod 3 × ZMod 3 // MvPolynomial.eval ![p.1, p.2, 1] Q = 0} ≃ ZMod 3 :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, 0), by rw [heval]; norm_num⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by
        have hp := p.property
        rw [heval] at hp
        exact (eq_zero_of_pow_eq_zero hp).symm))
      right_inv := fun _ ↦ rfl }
  change Nat.card {p : Spec (.of (ZMod 3)) ⟶ (curveZetaPlaneCurve Q).left //
    p ≫ (curveZetaPlaneCurve Q).hom = 𝟙 _} = 4
  rw [hcard, Nat.card_congr e, Nat.card_zmod]

/-- Classical input: Silverman, *The Arithmetic of Elliptic Curves*, III, §1 (nonsingular Weierstrass cubics).
Paper: §15.2, p. 626. In characteristic three the plane cubic used in
the quadratic example is a smooth proper geometrically connected curve. -/
theorem curveZetaEllipticExample_curve (k : Type u) [Field k] [CharP k 3] :
    let f := (curveZetaEllipticExample k).hom
    SmoothOfRelativeDimension 1 f ∧ IsProper f ∧ GeometricallyConnected f := by
  sorry

/-- Paper: §15.2, p. 626. The Frobenius polynomial of `y² = x³ − x` over
the field of three elements is `T² + 3`. -/
theorem curveZetaEllipticExample_frobenius_three :
    let e := curveZetaEllipticExample_curve (ZMod 3)
    letI := e.1
    letI := e.2.1
    letI := e.2.2
    curveZetaHasFrobeniusPolynomial (curveZetaEllipticExample (ZMod 3)).hom
      (Polynomial.X ^ 2 + 3) := by
  sorry

/-- Paper: §15.2, p. 626. After base change to the field of nine elements,
the two Frobenius eigenvalues of the same curve are both `-3`. -/
theorem curveZetaEllipticExample_frobenius_nine :
    let e := curveZetaEllipticExample_curve (GaloisField 3 2)
    letI := e.1
    letI := e.2.1
    letI := e.2.2
    curveZetaHasFrobeniusPolynomial (curveZetaEllipticExample (GaloisField 3 2)).hom
      ((Polynomial.X + 3) ^ 2) := by
  sorry

/-- Paper: §15.2, p. 627. The defining quadratic of the affine cover is
irreducible and separable over the rational function field of the line. -/
theorem curveZetaEllipticExample_quadratic_extension :
    let x := RatFunc.X (K := GaloisField 3 2)
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    Irreducible P ∧ P.Separable := by
  intro x P
  let k := GaloisField 3 2
  let A : Polynomial k := Polynomial.X ^ 3 - Polynomial.X
  have hdeg : A.natDegree = 3 := Polynomial.natDegree_X_pow_sub_X (by decide)
  have hA : A ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by decide)
  let ι : Polynomial k →+* RatFunc k := algebraMap _ _
  have hι : Function.Injective ι := RatFunc.algebraMap_injective k
  have hax : ι A = x ^ 3 - x := by simp [A, ι, x, RatFunc.algebraMap_X]
  have ha : x ^ 3 - x ≠ 0 := by
    rw [← hax]
    exact (map_ne_zero_iff ι hι).mpr hA
  have hroot (z : RatFunc k) : ¬ P.IsRoot z := by
    intro hz
    have hz' : z ^ 2 = x ^ 3 - x := by
      simpa [P, Polynomial.IsRoot, sub_eq_zero] using hz
    have hd : ι z.denom ≠ 0 := (map_ne_zero_iff ι hι).mpr z.denom_ne_zero
    rw [← hax, ← RatFunc.num_div_denom z, div_pow] at hz'
    have hpoly : z.num ^ 2 = A * z.denom ^ 2 := by
      apply hι
      simpa only [map_mul, map_pow] using (div_eq_iff (pow_ne_zero 2 hd)).mp hz'
    have hm := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hA (pow_ne_zero 2 z.denom_ne_zero),
      hdeg, Polynomial.natDegree_pow] at hm
    omega
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hdegP : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have hP1 : P ≠ 1 := fun h ↦ by simp [h] at hdegP
  refine ⟨?_, Polynomial.separable_X_pow_sub_C' 3 2 _ (by decide) ha⟩
  rw [hP.irreducible_iff_lt_natDegree_lt hP1]
  intro R hR hRdeg hdiv
  rw [Finset.mem_Ioc, hdegP] at hRdeg
  have hR1 : R.natDegree = 1 := by omega
  rw [hR.eq_X_add_C hR1, ← sub_neg_eq_add, ← Polynomial.C_neg] at hdiv
  exact hroot _ (Polynomial.dvd_iff_isRoot.mp hdiv)

section EllipticCover

open CategoryTheory.Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Dehomogenization at the last coordinate identifies the degree-zero localization
with the polynomial ring in the other coordinate ratios. -/
private theorem curveZetaAffineChart_ringEquiv (k : Type u) [Field k] (n : ℕ) :
    let A := homogeneousSubmodule (Fin (n + 1)) k
    let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k := MvPolynomial.X
    let hx : ∀ i, x i ∈ A 1 := isHomogeneous_X k
    let z := Fin.last n
    ∃ e : MvPolynomial (Fin n) k ≃+* Away A (x z),
      (∀ c, e (C c) = fromZeroRingHom A _ (algebraMap k (A 0) c)) ∧
      ∀ i, e (MvPolynomial.X i) = Away.isLocalizationElem (hx z) (hx i.castSucc) := by
  classical
  intro A x hx z
  let P := MvPolynomial (Fin (n + 1)) k
  let Q := MvPolynomial (Fin n) k
  let B := Away A (x z)
  let L := Localization.Away (x z)
  let a : k →+* B := (fromZeroRingHom A _).comp (algebraMap k (A 0))
  let g₀ : B →+* L := algebraMap B L
  let g₁ : P →+* L := algebraMap P L
  have hC (r : k) : g₀ (a r) = g₁ (C r) := Localization.mk_one_eq_algebraMap _
  let t : Fin (n + 1) → Q := Fin.snoc (fun i ↦ MvPolynomial.X i) 1
  let q₀ : P →+* Q := eval₂Hom C t
  have hqX (j : Fin (n + 1)) : q₀ (x j) = t j := eval₂Hom_X' C t j
  have hqC (r : k) : q₀ (C r) = C r := eval₂Hom_C C t r
  have hqz : q₀ (x z) = 1 := (hqX z).trans (Fin.snoc_last ..)
  let q₁ : L →+* Q := Localization.awayLift q₀ (x z) (hqz ▸ isUnit_one)
  let q : B →+* Q := q₁.comp g₀
  let v : L := IsLocalization.Away.invSelf (x z)
  let s : L := g₁ (x z)
  have hsv : s * v = 1 := IsLocalization.Away.mul_invSelf _
  let ratio (i : Fin n) : B := Away.isLocalizationElem (hx z) (hx i.castSucc)
  have hratio (i : Fin n) : g₀ (ratio i) = g₁ (x i.castSucc) * v := by
    change Localization.mk (x i.castSucc ^ 1)
      (⟨(x z) ^ 1, 1, rfl⟩ : Submonoid.powers (x z)) = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, pow_one (x i.castSucc)]
    congr 2
    exact Subtype.ext (pow_one _)
  let g : Q →+* B := eval₂Hom a ratio
  have hgC (r : k) : g (C r) = a r := eval₂Hom_C a ratio r
  have hgX (i : Fin n) : g (MvPolynomial.X i) = ratio i := eval₂Hom_X' a ratio i
  have hqg : q.comp g = RingHom.id Q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change q₁ (g₀ (g (C r))) = C r
      rw [hgC, hC]
      exact (IsLocalization.Away.lift_eq (x z) _ (C r)).trans (hqC r)
    · intro i
      change q₁ (g₀ (g (MvPolynomial.X i))) = MvPolynomial.X i
      rw [hgX, hratio, map_mul, IsLocalization.Away.lift_eq, hqX,
        show t i.castSucc = MvPolynomial.X i from Fin.snoc_castSucc ..]
      have hv : q₁ v = 1 := by
        have h := congrArg q₁ hsv
        change q₁ (algebraMap P L (x z) * v) = q₁ 1 at h
        have hs1 : q₁ (algebraMap P L (x z)) = 1 :=
          (IsLocalization.Away.lift_eq (x z) _ _).trans hqz
        simpa only [map_mul, map_one, hs1, one_mul] using h
      rw [hv, mul_one]
  have hg : Function.Bijective g := by
    refine ⟨Function.LeftInverse.injective (g := q) (fun p ↦ DFunLike.congr_fun hqg p), ?_⟩
    intro b
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective A (hx z) b
    refine ⟨q₀ p, val_injective _ ?_⟩
    let w : Fin (n + 1) → L := fun j ↦ v * g₁ (x j)
    have he : (g₀.comp g).comp q₀ = eval₂Hom (g₁.comp C) w := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change g₀ (g (q₀ (C r))) = _
        rw [hqC, hgC, hC, eval₂Hom_C, RingHom.comp_apply]
      · intro j
        change g₀ (g (q₀ (x j))) = _
        rw [hqX, eval₂Hom_X']
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [show t z = 1 from Fin.snoc_last .., map_one, map_one]
          exact (mul_comm v s ▸ hsv).symm
        · rw [show t i.castSucc = MvPolynomial.X i from Fin.snoc_castSucc .., hgX, hratio]
          exact mul_comm _ _
    have hp' : (MvPolynomial.map (g₁.comp C) p).IsHomogeneous m := by
      have h : p ∈ A m := by simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using hp
      exact (show p.IsHomogeneous m from h).map _
    have hs : s • w = fun j ↦ g₁ (x j) := by
      funext j
      change s * (v * g₁ (x j)) = _
      rw [← mul_assoc, hsv, one_mul]
    have he' : eval₂Hom (g₁.comp C) (s • w) = g₁ := by
      rw [hs]
      apply MvPolynomial.ringHom_ext <;> simp [x]
    have hm := hp'.eval_smul s w
    simp only [eval_map] at hm
    change eval₂Hom (g₁.comp C) (s • w) p = s ^ m * eval₂Hom (g₁.comp C) w p at hm
    rw [he'] at hm
    apply (IsUnit.pow m (isUnit_iff_exists_inv.mpr ⟨v, hsv⟩)).mul_left_cancel
    change s ^ m * g₀ (g (q₀ p)) = s ^ m * (Away.mk A (hx z) m p hp).val
    rw [show g₀ (g (q₀ p)) = eval₂Hom (g₁.comp C) w p from DFunLike.congr_fun he p,
      ← hm, Away.val_mk, mul_comm, ← map_pow g₁, Localization.mk_eq_mk']
    exact (IsLocalization.mk'_spec L (M := Submonoid.powers (x z)) p
      ⟨(x z) ^ m, m, rfl⟩).symm
  exact ⟨RingEquiv.ofBijective g hg, hgC, hgX⟩

/-- The morphism with last coordinate one factors through the last standard chart. -/
private theorem curveZetaAffineChartPoint_factor (k : Type u) [Field k] {R : Type u}
    [CommRing R] [Algebra k R] {n : ℕ} (a : Fin n → R) :
    let A := homogeneousSubmodule (Fin (n + 1)) k
    let z := MvPolynomial.X (R := k) (Fin.last n)
    let hz : z ∈ A 1 := isHomogeneous_X k _
    let f := eval₂Hom (algebraMap k R) (Fin.snoc a 1)
    let hz' : f z = 1 := by simp [z, f]
    let g := (Localization.awayLift f z (hz' ▸ isUnit_one)).comp
      (algebraMap (Away A z) (Localization.Away z))
    curveZetaAffineChartPoint k a = Spec.map (CommRingCat.ofHom g) ≫ Proj.awayι A z hz Nat.one_pos := by
  intro A z hz f hz' g
  let D := Spec (.of R)
  let v := (Scheme.ΓSpecIso (.of R)).inv.hom.comp f
  let hf := curveZetaAffineChartPoint_map_irrelevant k a
  have hv : v z = 1 := by change (Scheme.ΓSpecIso (.of R)).inv.hom (f z) = 1; rw [hz', map_one]
  let U := D.basicOpen (v z)
  have hU : U = ⊤ := by dsimp only [U]; rw [hv, Scheme.basicOpen_one]
  have hUι : IsIso U.ι := by
    rw [hU]
    exact (inferInstance : IsIso D.topIso.hom)
  apply (cancel_epi U.ι).mp
  let d := Proj.fromOfGlobalSections A v hf
  let V := Proj.basicOpen A z
  have hle : U ≤ d ⁻¹ᵁ V :=
    (Proj.fromOfGlobalSections_preimage_basicOpen A v hf Nat.one_pos hz).ge
  change U.ι ≫ d = _
  rw [← Scheme.Hom.resLE_comp_ι d hle,
    Proj.fromOfGlobalSections_resLE A v hf Nat.one_pos hz]
  let RΓ := Γ(D, ⊤)
  let φ : RΓ →+* R := (Scheme.ΓSpecIso (.of R)).hom.hom
  let ψ : Localization.Away (v z) →+* R := Localization.awayLift φ (v z) (by rw [hv, map_one]; exact isUnit_one)
  have hψ (r : RΓ) : ψ (algebraMap RΓ (Localization.Away (v z)) r) = φ r :=
    IsLocalization.Away.lift_eq (v z) _ r
  have hψcat : Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap RΓ (Localization.Away (v z)))) =
        Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : RΓ →+* R ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext hψ)
  let η : Localization.Away z →+* Localization.Away (v z) :=
    IsLocalization.map (M := .powers z) (T := .powers (v z)) _ v
      (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  have hη : ψ.comp η = Localization.awayLift f z (hz' ▸ isUnit_one) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers z)
    apply RingHom.ext
    intro p
    change ψ (η (algebraMap _ _ p)) = _
    rw [show η (algebraMap _ _ p) = algebraMap _ _ (v p) from IsLocalization.map_eq _ p,
      hψ, RingHom.comp_apply]
    exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of R)) (f p)).trans
      (show Localization.awayLift f z (hz' ▸ isUnit_one)
        (algebraMap _ (Localization.Away z) p) = f p from IsLocalization.Away.lift_eq z _ p).symm
  have hg : CommRingCat.ofHom g =
      CommRingCat.ofHom (η.comp (algebraMap (Away A z) (Localization.Away z))) ≫
        CommRingCat.ofHom ψ := by
    rw [← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hη]
  change Proj.toBasicOpenOfGlobalSections A v rfl Nat.one_pos hz ≫ V.ι = _
  simp only [Proj.toBasicOpenOfGlobalSections, Category.assoc]
  change _ ≫ _ ≫ (basicOpenIsoSpecAway (v z)).hom ≫
    Spec.map (CommRingCat.ofHom (η.comp (algebraMap (Away A z) (Localization.Away z)))) ≫
      Proj.awayι A z hz Nat.one_pos = _
  rw [hg, Spec.map_comp]
  suffices h :
      (D.isoOfEq (D.toSpecΓ_preimage_basicOpen (v z))).inv ≫
        D.toSpecΓ ∣_ PrimeSpectrum.basicOpen (v z) ≫ (basicOpenIsoSpecAway (v z)).hom =
      U.ι ≫ Spec.map (CommRingCat.ofHom ψ) by
    exact (reassoc_of% h) (Spec.map (CommRingCat.ofHom
      (η.comp (algebraMap (Away A z) (Localization.Away z)))) ≫ Proj.awayι A z hz Nat.one_pos)
  apply (cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap RΓ (Localization.Away (v z)))))).mp
  let W : (Spec RΓ).Opens := PrimeSpectrum.basicOpen (v z)
  change ((D.isoOfEq (D.toSpecΓ_preimage_basicOpen (v z))).inv ≫
      D.toSpecΓ ∣_ W ≫ (basicOpenIsoSpecAway (v z)).hom) ≫ _ = (U.ι ≫ _) ≫ _
  rw [Category.assoc, Category.assoc, Category.assoc,
    basicOpenIsoSpecAway_hom_SpecMap, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc, hψcat]
  exact congrArg (U.ι ≫ ·) (Scheme.isoSpec_Spec_hom (.of R))

/-- The last standard chart is affine space. Pulling back a basic open dehomogenizes
its equation, and pulling back coordinates gives the specified evaluation map. -/
private theorem curveZetaAffineChart_spec (k : Type u) [Field k] (n : ℕ) :
    let A := homogeneousSubmodule (Fin (n + 1)) k
    let z := MvPolynomial.X (R := k) (Fin.last n)
    ∃ (ι : Spec (.of (MvPolynomial (Fin n) k)) ⟶ (curveZetaProjectiveSpace k n).left)
      (_ : IsOpenImmersion ι), ι.opensRange = Proj.basicOpen A z ∧
    (∀ (F : MvPolynomial (Fin (n + 1)) k) (d : ℕ) (_hd : 0 < d) (_hF : F ∈ A d),
      ι ⁻¹ᵁ Proj.basicOpen A F =
        PrimeSpectrum.basicOpen (eval₂Hom C (Fin.snoc (fun i ↦ MvPolynomial.X i) 1) F)) ∧
    ∀ {R : Type u} [CommRing R] [Algebra k R] (a : Fin n → R),
      curveZetaAffineChartPoint k a =
        Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k R) a)) ≫ ι := by
  intro A z
  obtain ⟨e, heC, heX⟩ := curveZetaAffineChart_ringEquiv k n
  let hz : z ∈ A 1 := isHomogeneous_X k _
  let b := Proj.awayι A z hz Nat.one_pos
  let φ := Spec.map e.toCommRingCatIso.inv
  let ι := φ ≫ b
  have : IsIso φ := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.inv))
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (Proj.awayι A z hz Nat.one_pos))
  have : IsOpenImmersion ι := inferInstanceAs (IsOpenImmersion (φ ≫ b))
  have hcomp {R : Type u} [CommRing R] [Algebra k R] (a : Fin n → R) :
      let f := eval₂Hom (algebraMap k R) (Fin.snoc a 1)
      let hz' : f z = 1 := by simp [z, f]
      let g := (Localization.awayLift f z (hz' ▸ isUnit_one)).comp
        (algebraMap (Away A z) (Localization.Away z))
      g.comp e.toRingHom = eval₂Hom (algebraMap k R) a := by
    intro f hz' g
    have hm (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F ∈ A (d • 1)) :
        g (Away.mk A hz d F hF) = f F := by
      change Localization.awayLift f z (hz' ▸ isUnit_one)
        (Localization.mk F (⟨z ^ d, d, rfl⟩ : Submonoid.powers z)) = f F
      simpa only [one_pow, mul_one] using Localization.awayLift_mk f z F 1 (by simp [hz']) d
    apply MvPolynomial.ringHom_ext
    · intro c
      change g (e (C c)) = _
      rw [heC, eval₂Hom_C]
      exact (hm 0 (C c) (isHomogeneous_C (Fin (n + 1)) c)).trans (eval₂Hom_C _ _ _)
    · intro i
      change g (e (MvPolynomial.X i)) = _
      rw [heX, eval₂Hom_X']
      exact (hm 1 (MvPolynomial.X i.castSucc ^ (1 : ℕ)) _).trans (by simp [f])
  refine ⟨ι, ‹IsOpenImmersion ι›, ?_, ?_, ?_⟩
  · change (φ ≫ b).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact Proj.opensRange_awayι A z hz Nat.one_pos
  · intro F d hd hF
    change φ ⁻¹ᵁ (b ⁻¹ᵁ Proj.basicOpen A F) = _
    rw [show b ⁻¹ᵁ Proj.basicOpen A F = _ from Proj.awayι_preimage_basicOpen A hz Nat.one_pos hF hd]
    change TopologicalSpace.Opens.comap
      ⟨PrimeSpectrum.comap e.symm.toRingHom, PrimeSpectrum.continuous_comap _⟩
      (PrimeSpectrum.basicOpen (Away.isLocalizationElem hz hF)) = _
    rw [PrimeSpectrum.comap_basicOpen]
    congr 1
    have h := hcomp (R := MvPolynomial (Fin n) k) (fun i ↦ MvPolynomial.X i)
    rw [show eval₂Hom (algebraMap k (MvPolynomial (Fin n) k)) (fun i ↦ MvPolynomial.X i) =
        RingHom.id _ from MvPolynomial.ringHom_ext (by simp) (by simp)] at h
    let f : MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin n) k :=
      eval₂Hom C (Fin.snoc (fun i ↦ MvPolynomial.X i) 1)
    have hz' : f z = 1 := by simp [z, f]
    let q : Localization.Away z →+* MvPolynomial (Fin n) k :=
      Localization.awayLift f z (hz' ▸ isUnit_one)
    let r := Away.isLocalizationElem hz hF
    have hh := DFunLike.congr_fun h (e.symm r)
    change q (algebraMap _ _ (e (e.symm r))) = e.symm r at hh
    rw [RingEquiv.apply_symm_apply] at hh
    change e.symm r = f F
    rw [← hh]
    change q (Localization.mk (F ^ (1 : ℕ))
      (⟨z ^ d, d, rfl⟩ : Submonoid.powers z)) = f F
    simpa only [pow_one, one_pow, mul_one] using
      Localization.awayLift_mk f z (F ^ (1 : ℕ)) 1 (by simp [hz']) d
  · intro R _ _ a
    let f := eval₂Hom (algebraMap k R) (Fin.snoc a 1)
    let hz' : f z = 1 := by simp [z, f]
    let g := (Localization.awayLift f z (hz' ▸ isUnit_one)).comp
      (algebraMap (Away A z) (Localization.Away z))
    have hpt : curveZetaAffineChartPoint k a = Spec.map (CommRingCat.ofHom g) ≫ b :=
      curveZetaAffineChartPoint_factor k a
    rw [hpt]
    change _ = Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k R) a)) ≫ φ ≫ b
    rw [← Category.assoc, cancel_mono, show φ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) from rfl,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, Spec.map_injective.eq_iff]
    apply congrArg CommRingCat.ofHom
    apply RingHom.ext
    intro v
    have h := DFunLike.congr_fun (hcomp a) (e.symm v)
    change g (e (e.symm v)) = _ at h
    rwa [RingEquiv.apply_symm_apply] at h

/-- Evaluation at the generators of the quadratic algebra is the quotient by
the dehomogenized cubic equation. -/
private theorem curveZetaEllipticExample_chartQuotient (k : Type u) [Field k] :
    let x : Polynomial k := Polynomial.X
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    let Q := MvPolynomial.X (R := k) (1 : Fin 2) ^ 2 -
      MvPolynomial.X (R := k) (0 : Fin 2) ^ 3 + MvPolynomial.X (R := k) (0 : Fin 2)
    let φ := eval₂Hom (algebraMap k (AdjoinRoot P)) ![AdjoinRoot.of P x, AdjoinRoot.root P]
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {Q} := by
  intro x P Q φ
  let e := (Polynomial.Bivariate.equivMvPolynomial k).symm
  have he : φ = (AdjoinRoot.mk P).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      change algebraMap k (AdjoinRoot P) a = AdjoinRoot.mk P (e (C a))
      rw [show e (C a) = Polynomial.C (Polynomial.C a) from
        Polynomial.Bivariate.equivMvPolynomial_symm_C a]
      rfl
    · intro i
      rw [eval₂Hom_X', RingHom.comp_apply]
      fin_cases i
      · change AdjoinRoot.of P x = AdjoinRoot.mk P (e (MvPolynomial.X 0))
        rw [show e (MvPolynomial.X 0) = Polynomial.C Polynomial.X from
          Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
        rfl
      · change AdjoinRoot.root P = AdjoinRoot.mk P (e (MvPolynomial.X 1))
        rw [show e (MvPolynomial.X 1) = Polynomial.X from Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
        rfl
  have hQ : e Q = P := by
    dsimp only [Q, P, e, x]
    rw [map_add, map_sub, map_pow, map_pow,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_1,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_0, ← map_pow, sub_add,
      map_sub]
  constructor
  · rw [he]
    exact (AdjoinRoot.mk_surjective (g := P)).comp e.surjective
  · change Ideal.comap φ ⊥ = _
    rw [he, ← Ideal.comap_comap]
    change Ideal.comap e.toRingHom (RingHom.ker (AdjoinRoot.mk P)) = _
    rw [show RingHom.ker (AdjoinRoot.mk P) = Ideal.span {P} from Ideal.mk_ker]
    refine (Ideal.map_symm e.toRingEquiv (I := Ideal.span {P})).symm.trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun q ↦ Ideal.span {q}) ((e.symm_apply_eq).2 hQ.symm)

/-- A morphism from a reduced scheme factors through the reduced closed locus
when its range is contained in that locus. -/
private theorem curveZeta_liftToVanishingIdeal {U V : Scheme.{u}} [IsReduced U] (f : U ⟶ V)
    [QuasiCompact f] (Z : TopologicalSpace.Closeds V) (hZ : Set.range f ⊆ Z) :
    ∃ j : U ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
      j ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = f := by
  let i := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  have hr : f.ker.radical = f.ker := by
    ext V r
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
      rw [RingHom.mem_ker, map_pow] at hn
      exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨n, hn⟩)
    · exact fun h ↦ Ideal.le_radical h
  have h : i.ker ≤ f.ker := by
    change (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.ker ≤ _
    rw [Scheme.IdealSheafData.ker_subschemeι, ← hr,
      ← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    apply SetLike.coe_subset_coe.mp
    rw [Scheme.Hom.support_ker]
    exact Z.isClosed.closure_subset_iff.mpr hZ
  exact ⟨IsClosedImmersion.lift i f h, IsClosedImmersion.lift_fac i f h⟩

/-- The spectrum of the quadratic algebra is the open subscheme where the last
homogeneous coordinate is nonzero. -/
private theorem curveZetaEllipticExample_chart :
    let k := GaloisField 3 2
    let E := curveZetaEllipticExample k
    let x : Polynomial k := Polynomial.X
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    let B := AdjoinRoot P
    let ePt := curveZetaAffineChartPoint k ![AdjoinRoot.of P x, AdjoinRoot.root P]
    IsDomain B ∧ ∃ j : Spec (.of B) ⟶ E.left,
      IsOpenImmersion j ∧ j ≫ curveZetaEllipticExampleInclusion k = ePt ∧
      Set.range j = ((curveZetaEllipticExampleInclusion k) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (MvPolynomial.X (Fin.last 2)) :
          Set E.left) := by
  intro k E x P B ePt
  let A := homogeneousSubmodule (Fin 3) k
  let z := MvPolynomial.X (R := k) (Fin.last 2)
  let F := curveZetaEllipticExampleEquation k
  let Z := (Proj.basicOpen A F).compl
  let i := curveZetaEllipticExampleInclusion k
  let a : Fin 2 → B := ![AdjoinRoot.of P x, AdjoinRoot.root P]
  let φ := eval₂Hom (algebraMap k B) a
  let Q := MvPolynomial.X (R := k) (1 : Fin 2) ^ 2 -
    MvPolynomial.X (R := k) (0 : Fin 2) ^ 3 + MvPolynomial.X (R := k) (0 : Fin 2)
  have hF : F ∈ A 3 := by
    change F.IsHomogeneous 3
    unfold F curveZetaEllipticExampleEquation
    exact ((isHomogeneous_X k _).pow 2 |>.mul (isHomogeneous_X k _)).sub
      ((isHomogeneous_X k _).pow 3) |>.add
        ((isHomogeneous_X k _).mul ((isHomogeneous_X k _).pow 2))
  have hQ : eval₂Hom C (Fin.snoc (fun l : Fin 2 ↦ MvPolynomial.X (R := k) l) 1) F = Q := by
    simp only [F, Q, curveZetaEllipticExampleEquation, map_add, map_sub, map_mul, map_pow, eval₂Hom_X']
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last,
      show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
    simp
  have hm : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hirr : Irreducible (P.map (algebraMap (Polynomial k) (RatFunc k))) := by
    have h := curveZetaEllipticExample_quadratic_extension.1
    simpa only [P, x, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_sub, map_pow, RatFunc.algebraMap_X] using h
  have hP : Irreducible P := by
    let φ := algebraMap (Polynomial k) (RatFunc k)
    refine ⟨fun h ↦ hirr.not_isUnit (h.map (Polynomial.mapRingHom φ)), ?_⟩
    intro a b hab
    have hmap : P.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    have hcoeff : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm.leadingCoeff]
    exact (hirr.isUnit_or_isUnit hmap).imp
      (Polynomial.isUnit_of_isUnit_leadingCoeff_of_isUnit_map φ (IsUnit.of_mul_eq_one _ hcoeff))
      (Polynomial.isUnit_of_isUnit_leadingCoeff_of_isUnit_map φ
        (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hcoeff)))
  have hB : IsDomain B := AdjoinRoot.isDomain_of_prime hP.prime
  obtain ⟨ι, hι, hr, hpre, hpt⟩ := curveZetaAffineChart_spec k 2
  have hclosed : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have hi : Set.range i = (Z : Set (Proj A)) := by
    change Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hpre' : ι ⁻¹' (Z : Set (Proj A)) = PrimeSpectrum.zeroLocus {Q} := by
    have h := congrArg
      (fun O : (Spec (.of (MvPolynomial (Fin 2) k))).Opens ↦ (O : Set (Spec (.of (MvPolynomial (Fin 2) k))))ᶜ)
      ((hpre F 3 (by decide) hF).trans (congrArg PrimeSpectrum.basicOpen hQ))
    exact h.trans (congrArg (fun s : Set (PrimeSpectrum (MvPolynomial (Fin 2) k)) ↦ sᶜ)
      (PrimeSpectrum.basicOpen_eq_zeroLocus_compl Q) |>.trans (compl_compl _))
  obtain ⟨hφ, hker⟩ := curveZetaEllipticExample_chartQuotient k
  let g := Spec.map (CommRingCat.ofHom φ)
  have hg : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ hφ
  have hgRange : Set.range g = ι ⁻¹' (Z : Set (Proj A)) := by
    rw [hpre']
    change Set.range (PrimeSpectrum.comap φ) = _
    rw [range_comap_of_surjective _ _ hφ, hker, PrimeSpectrum.zeroLocus_span]
  have hePt : ePt = g ≫ ι := hpt a
  have hRange : Set.range ePt = Set.range i ∩ Set.range ι := by
    rw [hePt]
    change Set.range (ι ∘ g) = _
    rw [Set.range_comp, hgRange, hi]
    exact Set.image_preimage_eq_inter_range
  have hqc : QuasiCompact ePt := by
    rw [hePt]
    infer_instance
  have hZ : Set.range ePt ⊆ (Z : Set (Proj A)) := by
    rw [hRange, hi]
    exact Set.inter_subset_left
  obtain ⟨j₀, hj₀⟩ := curveZeta_liftToVanishingIdeal ePt Z hZ
  let j : Spec (.of B) ⟶ E.left := j₀
  have hj : j ≫ i = ePt := hj₀
  let i₁ := pullback.fst i ι
  let i₂ := pullback.snd i ι
  have : IsOpenImmersion i₁ := inferInstanceAs (IsOpenImmersion (pullback.fst i ι))
  have : IsClosedImmersion i₂ := inferInstanceAs (IsClosedImmersion (pullback.snd i ι))
  have h_i₁ : Set.range i₁ = i ⁻¹' Set.range ι := IsOpenImmersion.range_pullbackFst ι i
  have hjU : Set.range j ⊆ Set.range i₁ := by
    rw [h_i₁]
    rintro _ ⟨b, rfl⟩
    have hb : i (j b) ∈ Set.range ePt := ⟨b, by rw [← Scheme.Hom.comp_apply, hj]⟩
    exact (hRange ▸ hb).2
  let j' := IsOpenImmersion.lift i₁ j hjU
  have hj' : j' ≫ i₁ = j := IsOpenImmersion.lift_fac _ _ _
  have hcomp : j' ≫ i₂ = g := by
    rw [← cancel_mono ι, Category.assoc, show i₂ ≫ ι = i₁ ≫ i from pullback.condition.symm,
      ← Category.assoc, hj', hj, hePt]
  have hj'closed : IsClosedImmersion j' := by
    have : IsClosedImmersion (j' ≫ i₂) := hcomp ▸ hg
    exact IsClosedImmersion.of_comp_isClosedImmersion j' i₂
  have hsurj : Surjective j' := by
    constructor
    intro p
    have hp : i (i₁ p) ∈ Set.range ePt := by
      rw [hRange]
      have hp : i₁ p ∈ i ⁻¹' Set.range ι := h_i₁ ▸ Set.mem_range_self p
      exact ⟨⟨i₁ p, rfl⟩, hp⟩
    obtain ⟨b, hb⟩ := hp
    refine ⟨b, i₁.isOpenEmbedding.injective (i.isClosedEmbedding.injective ?_)⟩
    have h₁ : i₁ (j' b) = j b := congrArg (fun f : Spec (.of B) ⟶ E.left ↦ f b) hj'
    have h₂ : i (j b) = ePt b := congrArg (fun f : Spec (.of B) ⟶ Proj A ↦ f b) hj
    rw [h₁, h₂, hb]
  have hEll := curveZetaEllipticExample_curve k
  have : SmoothOfRelativeDimension 1 E.hom := hEll.1
  have : IsProper E.hom := hEll.2.1
  have : GeometricallyConnected E.hom := hEll.2.2
  have : IsIntegral E.left := curveZeta_integral E.hom
  have : IsReduced (pullback i ι) := isReduced_of_isOpenImmersion i₁
  have : IsIso j' := isIso_of_isClosedImmersion_of_surjective j'
  refine ⟨hB, j, hj' ▸ inferInstanceAs (IsOpenImmersion (j' ≫ i₁)), hj, ?_⟩
  have hjRange : Set.range j = Set.range i₁ := by
    rw [← hj']
    change Set.range (i₁ ∘ j') = _
    rw [Set.range_comp, Set.range_eq_univ.mpr j'.surjective, Set.image_univ]
  rw [hjRange, h_i₁]
  exact congrArg (fun S : Set (Proj A) ↦ i ⁻¹' S)
    (congrArg (fun O : (Proj A).Opens ↦ (O : Set (Proj A))) hr)

/-- The affine chart point has the structure morphism of its coefficient algebra. -/
private theorem curveZetaAffineChartPoint_over (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {n : ℕ} (a : Fin n → R) :
    curveZetaAffineChartPoint k a ≫ (curveZetaProjectiveSpace k n).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  let A := homogeneousSubmodule (Fin (n + 1)) k
  let coords := eval₂Hom (algebraMap k R) (Fin.snoc a 1)
  let v := (Scheme.ΓSpecIso (.of R)).inv.hom.comp coords
  let hv := curveZetaAffineChartPoint_map_irrelevant k a
  change Proj.fromOfGlobalSections A v hv ≫ Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (A 0))) = _
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc,
    show (Spec (.of R)).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of R)).hom from
      Scheme.isoSpec_Spec_hom _, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  change (Scheme.ΓSpecIso (.of R)).hom ((Scheme.ΓSpecIso (.of R)).inv (coords (C a))) = _
  rw [Iso.inv_hom_id_apply, eval₂Hom_C]
  rfl

/-- A nonempty affine chart of an integral scheme gives a fraction-ring presentation
of its generic stalk and the corresponding map into the scheme. -/
private theorem curveZetaEllipticExample_chartFunctionField {B : Type u} [CommRing B] [IsDomain B] {Y : Scheme.{u}}
    [IsIntegral Y] (j : Spec (.of B) ⟶ Y) [IsOpenImmersion j] :
    ∃ g : CommRingCat.of B ⟶ Y.functionField,
      (letI := g.hom.toAlgebra; IsFractionRing B Y.functionField) ∧
      Spec.map g ≫ j = Y.fromSpecStalk (genericPoint Y) := by
  let T := Spec (.of B)
  let b := genericPoint T
  let y := genericPoint Y
  have hy : j b = y := genericPoint_eq_of_isOpenImmersion j
  let e : Y.functionField ≅ T.functionField :=
    Y.presheaf.stalkCongr (.of_eq hy.symm) ≪≫ asIso (j.stalkMap b)
  let b' : PrimeSpectrum B := b
  let c : CommRingCat.of B ⟶ T.functionField := StructureSheaf.toStalk B b'
  let g : CommRingCat.of B ⟶ Y.functionField := c ≫ e.inv
  let : Algebra B T.functionField := c.hom.toAlgebra
  have : IsFractionRing B T.functionField := by
    have hloc : IsLocalization.AtPrime T.functionField b'.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk B b'
    have hb : b' = (⊥ : PrimeSpectrum B) := genericPoint_eq_bot_of_affine (.of B)
    have hM : b'.asIdeal.primeCompl = nonZeroDivisors B := by
      rw [hb]
      ext a
      exact (not_congr Ideal.mem_bot).trans mem_nonZeroDivisors_iff_ne_zero.symm
    change IsLocalization (nonZeroDivisors B) T.functionField
    exact hM ▸ hloc
  let : Algebra B Y.functionField := g.hom.toAlgebra
  refine ⟨g, ?_, ?_⟩
  · apply IsFractionRing.of_algEquiv (K := T.functionField)
    exact { e.symm.commRingCatIsoToRingEquiv with commutes' := fun _ ↦ rfl }
  · have hcongr {x y : Y} (h : x = y) :
        Spec.map (Y.presheaf.stalkCongr (.of_eq h)).hom ≫ Y.fromSpecStalk x = Y.fromSpecStalk y := by
      subst y
      simp [TopCat.Presheaf.stalkCongr]
    have h : Spec.map e.hom ≫ Y.fromSpecStalk y = T.fromSpecStalk b ≫ j := by
      change Spec.map ((Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ j.stalkMap b) ≫ _ = _
      rw [Spec.map_comp, Category.assoc, hcongr hy.symm, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hc : Spec.map c = T.fromSpecStalk b := (Spec.fromSpecStalk_eq (.of B) b).symm
    change Spec.map (c ≫ e.inv) ≫ j = _
    rw [Spec.map_comp, Category.assoc, hc, ← h,
      ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- The embedding of rational function fields induced by the affine coordinate
extends the projection to the projective line. -/
private theorem curveZetaEllipticExample_projection :
    let k := GaloisField 3 2
    let E := curveZetaEllipticExample k
    let L := curveZetaProjectiveSpace k 1
    let x : Polynomial k := Polynomial.X
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    let B := AdjoinRoot P
    let ePt := curveZetaAffineChartPoint k ![AdjoinRoot.of P x, AdjoinRoot.root P]
    let lPt := curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ x)
    ∃ (π : E.left ⟶ L.left) (j : Spec (.of B) ⟶ E.left),
      IsOpenImmersion j ∧ j ≫ curveZetaEllipticExampleInclusion k = ePt ∧
      π ≫ L.hom = E.hom ∧ (∃ a b : E.left, π a ≠ π b) ∧
      j ≫ π = Spec.map (CommRingCat.ofHom (AdjoinRoot.of P)) ≫ lPt := by
  intro k E L x P B ePt lPt
  obtain ⟨hB, j, hj, hjE, _⟩ := curveZetaEllipticExample_chart
  let Y := E.left
  let cE := curveZetaEllipticExample_curve k
  have : SmoothOfRelativeDimension 1 E.hom := cE.1
  have : IsProper E.hom := cE.2.1
  have : GeometricallyConnected E.hom := cE.2.2
  have : IsIntegral Y := curveZeta_integral E.hom
  let K := Y.functionField
  let η := Y.fromSpecStalk (genericPoint Y)
  let β := Spec.preimage (η ≫ E.hom)
  let : Algebra k K := β.hom.toAlgebra
  obtain ⟨g, hg, hη⟩ := curveZetaEllipticExample_chartFunctionField j
  let : Algebra B K := g.hom.toAlgebra
  have : IsFractionRing B K := hg
  have hjk : j ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    change j ≫ curveZetaEllipticExampleInclusion k ≫ (curveZetaProjectiveSpace k 2).hom = _
    rw [← Category.assoc, hjE]
    exact curveZetaAffineChartPoint_over k _
  have hgk : g.hom.comp (algebraMap k B) = β.hom := by
    change (CommRingCat.ofHom (algebraMap k B) ≫ g).hom = β.hom
    congr 1
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← hjk, ← Category.assoc, hη]
  let : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq' hgk.symm
  let θ := (IsScalarTower.toAlgHom k B K).comp (IsScalarTower.toAlgHom k (Polynomial k) B)
  have hPmonic : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hPdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have hθ : Function.Injective θ := (IsFractionRing.injective B K).comp
    (AdjoinRoot.of.injective_of_degree_ne_zero (f := P) (by
      rw [Polynomial.degree_eq_natDegree hPmonic.ne_zero, hPdeg]; decide))
  let ρ : RatFunc k →ₐ[k] K := IsFractionRing.liftAlgHom hθ
  have hρ (a : Polynomial k) : ρ (algebraMap (Polynomial k) (RatFunc k) a) = θ a :=
    IsFractionRing.lift_algebraMap hθ a
  have : Module.Finite (Polynomial k) B := hPmonic.finite_adjoinRoot
  have : FaithfulSMul (Polynomial k) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Function.Injective.of_comp hθ)
  let : Algebra (RatFunc k) K := ρ.toRingHom.toAlgebra
  let : Algebra (Polynomial k) K := θ.toRingHom.toAlgebra
  have : IsScalarTower (Polynomial k) (RatFunc k) K := IsScalarTower.of_algebraMap_eq' (RingHom.ext hρ).symm
  have : IsScalarTower (Polynomial k) B K := IsScalarTower.of_algebraMap_eq' rfl
  have hdim : Module.finrank (RatFunc k) K = 2 := by
    rw [IsFractionRing.finrank_eq (Polynomial k) (RatFunc k) B K]
    exact (AdjoinRoot.powerBasis' hPmonic).finrank.trans hPdeg
  have : Module.Finite (RatFunc k) K := Module.finite_of_finrank_eq_succ hdim
  have hρfin : ρ.toRingHom.Finite := ‹Module.Finite (RatFunc k) K›
  obtain ⟨e, he⟩ := curveZeta_toLine_functionField_equiv E.hom
  let p := e.symm ⟨ρ, hρfin⟩
  let π := p.val
  refine ⟨π, j, hj, hjE, p.prop.1, p.prop.2, ?_⟩
  have hπg := he p
  rw [show e p = ⟨ρ, hρfin⟩ from e.apply_symm_apply _] at hπg
  have hdom : IsDominant (Spec.map g) := by
    refine ⟨?_⟩
    have hb : (Spec.map g) (IsLocalRing.closedPoint K) = genericPoint (Spec (.of B)) := by
      apply j.isOpenEmbedding.injective
      rw [genericPoint_eq_of_isOpenImmersion j]
      have hd := congrArg (fun q : Spec K ⟶ Y ↦ q (IsLocalRing.closedPoint K)) hη
      exact hd.trans Scheme.fromSpecStalk_closedPoint
    refine Dense.mono (Set.singleton_subset_iff.mpr ⟨_, hb⟩) ?_
    exact dense_iff_closure_eq.mpr (genericPoint_spec (Spec (.of B)))
  have hsep : IsSeparated L.hom := (curveZetaProjectiveLine_curve k).2.1.toIsSeparated
  apply ext_of_isDominant_of_isSeparated L.hom _ (Spec.map g)
  · rw [← Category.assoc, hη, ← hπg, ← Spec.map_comp_assoc]
    obtain ⟨ι, hι, _, _, hpt⟩ := curveZetaAffineChart_spec k 1
    rw [hpt, show lPt = curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ x) from rfl, hpt]
    simp only [← Category.assoc, ← Spec.map_comp, cancel_mono, Spec.map_injective.eq_iff]
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change ρ (eval₂Hom (algebraMap k (RatFunc k)) (fun _ : Fin 1 ↦ RatFunc.X) (C a)) =
        g.hom (AdjoinRoot.of P (eval₂Hom (algebraMap k (Polynomial k)) (fun _ : Fin 1 ↦ x) (C a)))
      rw [eval₂Hom_C, eval₂Hom_C, AlgHom.commutes]
      exact (DFunLike.congr_fun hgk a).symm
    · intro i
      change ρ (eval₂Hom (algebraMap k (RatFunc k)) (fun _ : Fin 1 ↦ RatFunc.X) (MvPolynomial.X i)) =
        g.hom (AdjoinRoot.of P (eval₂Hom (algebraMap k (Polynomial k)) (fun _ : Fin 1 ↦ x) (MvPolynomial.X i)))
      rw [eval₂Hom_X', eval₂Hom_X', ← RatFunc.algebraMap_X, hρ]
      rfl
  · rw [Category.assoc, p.prop.1, hjk, Category.assoc, curveZetaAffineChartPoint_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl

/-- The point with coordinates `[X : 1]` presents the last open chart of the line. -/
private theorem curveZetaProjectiveLine_affineChart (k : Type u) [Field k] :
    let A := homogeneousSubmodule (Fin 2) k
    let l := curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ Polynomial.X (R := k))
    IsOpenImmersion l ∧ Set.range l = (Proj.basicOpen A (MvPolynomial.X (Fin.last 1)) :
      Set (Proj A)) := by
  intro A l
  obtain ⟨ι, hι, hr, _, hPt⟩ := curveZetaAffineChart_spec k 1
  have H : l = Spec.map (CommRingCat.ofHom
      (eval₂Hom (algebraMap k (Polynomial k)) (fun _ : Fin 1 ↦ Polynomial.X))) ≫ ι :=
    hPt _
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  have he : eval₂Hom (algebraMap k (Polynomial k)) (fun _ : Fin 1 ↦ Polynomial.X) =
      e.toRingHom := MvPolynomial.ringHom_ext (by simp [e]) (by simp [e])
  rw [he] at H
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso j := inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))
  have h : l = j ≫ ι := H
  refine ⟨h.symm ▸ inferInstanceAs (IsOpenImmersion (j ≫ ι)), ?_⟩
  rw [h]
  exact congrArg (fun O : (Proj A).Opens ↦ (O : Set (Proj A)))
    ((Scheme.Hom.opensRange_comp_of_isIso j ι).trans hr)

/-- Paper: §15.2, p. 626. The finite flat double cover is étale on a dense
open and restricts on the affine cubic to `[x : y : 1] ↦ [x : 1]`.
The coordinate ring of this chart is obtained by adjoining a root of `Y² − (x³−x)`. -/
theorem curveZetaEllipticExample_x_cover :
    let k := GaloisField 3 2
    let E := curveZetaEllipticExample k
    let L := curveZetaProjectiveSpace k 1
    let x : Polynomial k := Polynomial.X
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    let B := AdjoinRoot P
    let ePt := curveZetaAffineChartPoint k ![AdjoinRoot.of P x, AdjoinRoot.root P]
    let lPt := curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ x)
    ∃ (π : E.left ⟶ L.left) (j : Spec (.of B) ⟶ E.left),
      IsOpenImmersion j ∧ j ≫ curveZetaEllipticExampleInclusion k = ePt ∧
      π ≫ L.hom = E.hom ∧ IsFinite π ∧ Flat π ∧ (∀ t, π.finrank t = 2) ∧
      (∃ U : E.left.Opens, Dense (U : Set E.left) ∧ Etale (U.ι ≫ π)) ∧
      j ≫ π = Spec.map (CommRingCat.ofHom (AdjoinRoot.of P)) ≫ lPt := by
  intro k E L x P B ePt lPt
  obtain ⟨π, j, hj, hjE, hover, hnc, hπ⟩ := curveZetaEllipticExample_projection
  have cE := curveZetaEllipticExample_curve k
  have cL := curveZetaProjectiveLine_curve k
  have : SmoothOfRelativeDimension 1 E.hom := cE.1
  have : IsProper E.hom := cE.2.1
  have : GeometricallyConnected E.hom := cE.2.2
  have : IsIntegral E.left := curveZeta_integral E.hom
  have : SmoothOfRelativeDimension 1 L.hom := cL.1
  have : IsProper L.hom := cL.2.1
  have : GeometricallyConnected L.hom := cL.2.2
  have : IsIntegral L.left := curveZeta_integral L.hom
  have : IsFinite π := curveZeta_toLine_finite E.hom π hover hnc
  have : Flat π := curveZeta_toLine_flat E.hom π hover hnc
  obtain ⟨hlPt', _⟩ := curveZetaProjectiveLine_affineChart k
  let f := Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))
  let T := pullback π lPt
  let t₁ := pullback.fst π lPt
  let t₂ := pullback.snd π lPt
  let j' : Spec (.of B) ⟶ T := pullback.lift j f hπ
  have hj₁ : j' ≫ t₁ = j := pullback.lift_fst _ _ _
  have hj₂ : j' ≫ t₂ = f := pullback.lift_snd _ _ _
  have : IsOpenImmersion t₁ := inferInstanceAs (IsOpenImmersion (pullback.fst π lPt))
  have : IsOpenImmersion j' :=
    have : IsOpenImmersion (j' ≫ t₁) := hj₁ ▸ hj
    IsOpenImmersion.of_comp j' t₁
  have hPm : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hPd : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have : Module.Finite (Polynomial k) B := hPm.finite_adjoinRoot
  have : Module.Free (Polynomial k) B := hPm.free_adjoinRoot
  have : IsFinite f := by
    apply (IsFinite.SpecMap_iff _).mpr
    change (algebraMap (Polynomial k) B).Finite
    exact RingHom.finite_algebraMap.mpr ‹Module.Finite (Polynomial k) B›
  have : IsSeparated t₂ := inferInstanceAs (IsSeparated (pullback.snd π lPt))
  have : IsProper (j' ≫ t₂) := hj₂ ▸ (inferInstance : IsProper f)
  have : IsProper j' := IsProper.of_comp j' t₂
  have : Nontrivial B := AdjoinRoot.nontrivial P (by
    rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; decide)
  have : Nonempty (Spec (.of B)) := inferInstanceAs (Nonempty (PrimeSpectrum B))
  have : IsIntegral T :=
    have : Nonempty T := Nonempty.map j' ‹Nonempty (Spec (.of B))›
    isIntegral_of_isOpenImmersion t₁
  have hdense : Dense (Set.range j') :=
    j'.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hrange : j'.opensRange = ⊤ :=
    TopologicalSpace.Opens.ext (j'.isClosedMap.isClosed_range.closure_eq.symm.trans hdense.closure_eq)
  have : IsIso j' := isIso_of_isOpenImmersion_of_opensRange_eq_top j' hrange
  have hPB : IsPullback j f π lPt := by
    exact IsPullback.of_iso_pullback ⟨hπ⟩ (asIso j') hj₁ hj₂
  have hrank (p : Spec (.of (Polynomial k))) : π.finrank (lPt p) = 2 := by
    rw [← Scheme.Hom.finrank_of_isPullback j f π lPt hPB]
    change (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) B))).finrank p = 2
    exact (Scheme.Hom.finrank_SpecMap_algebraMap (Polynomial k) B
      (show PrimeSpectrum (Polynomial k) from p)).trans
      ((congrFun (Module.rankAtStalk_eq_finrank_of_free (R := Polynomial k) (M := B))
        (show PrimeSpectrum (Polynomial k) from p)).trans
        ((AdjoinRoot.powerBasis' hPm).finrank.trans hPd))
  have : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
  have hloc : LocallyOfFinitePresentation π := inferInstance
  have hbdd (t : L.left) : π.finrank t = 2 := by
    obtain ⟨p⟩ : Nonempty (Spec (.of (Polynomial k))) := inferInstance
    exact (π.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace t (lPt p)).trans (hrank p)
  refine ⟨π, j, hj, hjE, hover, ‹IsFinite π›, ‹Flat π›, hbdd, ?_, hπ⟩
  let S : StandardEtalePair (Polynomial k) := ⟨P, hPm, P.derivative, 1, 0, 1, by simp⟩
  let d : B := AdjoinRoot.mk P P.derivative
  let B' := Localization.Away d
  have hd : d ≠ 0 := by
    intro he
    have hdiv : P ∣ P.derivative := by
      apply Ideal.mem_span_singleton.mp
      exact Ideal.Quotient.eq_zero_iff_mem.mp he
    have h₂ : (2 : Polynomial k) ≠ 0 :=
      (CharP.cast_eq_zero_iff (Polynomial k) 3 2).not.mpr (by decide)
    have hderiv : P.derivative = Polynomial.C 2 * Polynomial.X := by
      change (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)).derivative = _
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_X_pow, Nat.cast_two, show 2 - 1 = 1 by decide, pow_one]
    have hdg : P.derivative.natDegree = 1 := by
      rw [hderiv, Polynomial.natDegree_C_mul_X]
      simpa using h₂
    have hne : P.derivative ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hdg
      contradiction
    have hle := Polynomial.natDegree_le_of_dvd hdiv hne
    omega
  have : Algebra.Etale (Polynomial k) B' :=
    Algebra.Etale.of_equiv S.equivAwayAdjoinRoot
  let g := Spec.map (CommRingCat.ofHom (algebraMap B B'))
  let i := g ≫ j
  have : IsOpenImmersion g := inferInstanceAs
    (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away d)))))
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (g ≫ j))
  let U := i.opensRange
  have htop : (U : Set E.left).Nonempty := by
    obtain ⟨hB, _, _, _, _⟩ := curveZetaEllipticExample_chart
    have hbot : (⊥ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen d := by
      change d ∉ (⊥ : Ideal B)
      simpa using hd
    have hr : Set.range (PrimeSpectrum.comap (algebraMap B B')) =
        (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum B)) :=
      PrimeSpectrum.localization_away_comap_range B' d
    have hmem : (⊥ : PrimeSpectrum B) ∈ Set.range (PrimeSpectrum.comap (algebraMap B B')) :=
      hr.symm ▸ (show (⊥ : PrimeSpectrum B) ∈ (PrimeSpectrum.basicOpen d : Set _) from hbot)
    obtain ⟨p, _⟩ := hmem
    exact ⟨i (show Spec (.of B') from p), Set.mem_range_self _⟩
  have hUi : Set.range U.ι = Set.range i := Scheme.Opens.range_ι _
  let e := IsOpenImmersion.isoOfRangeEq U.ι i hUi
  refine ⟨U, U.isOpen.dense htop, ?_⟩
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac U.ι i hUi, Category.assoc]
  have he' : g ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) B')) := by
    rw [← Spec.map_comp]
    rfl
  have hEt : Etale (g ≫ f) := by
    rw [he']
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr ‹Algebra.Etale (Polynomial k) B'›)
  have : Etale (i ≫ π) := by
    change Etale ((g ≫ j) ≫ π)
    rw [Category.assoc, hπ, ← Category.assoc]
    infer_instance
  exact inferInstanceAs (Etale (e.hom ≫ i ≫ π))

end EllipticCover

/-- Paper: §15.2, p. 627. The quadratic Artin Euler product of
`y² = x³ − x` over the field of nine elements. At a finite prime the character
is the quadratic character of `x³ − x` in the residue field. Infinity ramifies. -/
noncomputable def curveZetaQuadraticArtinProduct (s : {s : ℂ // 1 < s.re}) : ℂ := by
  classical
  exact ∏' P : {P : Polynomial (GaloisField 3 2) // P.Monic ∧ Irreducible P},
    let x := AdjoinRoot.root P.val
    let χ := quadraticCharFun (AdjoinRoot P.val) (x ^ 3 - x)
    (1 - (χ : ℂ) * ((9 : ℂ) ^ P.val.natDegree) ^ (-s.val))⁻¹

section QuadraticArtinProduct

open AlgebraicGeometry.Scheme

/-- A preimmersion induces an isomorphism on the residue fields at corresponding points. -/
private theorem curveZeta_preimmersionResidueCard {X Y : Scheme.{u}} (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    Nat.card (X.residueField x) = Nat.card (Y.residueField (f x)) := by
  let r := f.residueFieldMap x
  have hr : Function.Surjective r := by
    have hsurj : Function.Surjective (Y.residue (f x) ≫ r) := by
      rw [Scheme.residue_residueFieldMap]
      exact (show Function.Surjective (X.residue x) from Ideal.Quotient.mk_surjective).comp
        (f.stalkMap_surjective x)
    change Function.Surjective (r ∘ Y.residue (f x)) at hsurj
    exact Function.Surjective.of_comp hsurj
  exact (Nat.card_congr (RingEquiv.ofBijective r.hom ⟨r.hom.injective, hr⟩).toEquiv).symm

/-- The closed points of an immersion that preserves closed points are the
closed points in its range. -/
private theorem curveZeta_immersionClosedPoints {X Y : Scheme.{u}} (f : X ⟶ Y) [IsPreimmersion f]
    (hf : closedPoints X ⊆ f ⁻¹' closedPoints Y) :
    ∃ e : closedPoints X ≃ {y : closedPoints Y // y.val ∈ Set.range f},
      ∀ x, (e x).val.val = f x.val := by
  let map (x : closedPoints X) : {y : closedPoints Y // y.val ∈ Set.range f} :=
    ⟨⟨f x.val, hf x.prop⟩, Set.mem_range_self x.val⟩
  refine ⟨Equiv.ofBijective map ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · intro a b h
    exact Subtype.ext (f.isEmbedding.injective (congrArg (fun z ↦ z.val.val) h))
  · intro y
    obtain ⟨x, hx⟩ := y.prop
    have hc : IsClosed ({x} : Set X) := by
      have h : IsClosed ({f x} : Set Y) := by rw [hx]; exact y.val.prop
      refine (show f ⁻¹' {f x} = {x} from Set.ext fun z ↦ ?_) ▸ h.preimage f.continuous
      exact f.isEmbedding.injective.eq_iff
    exact ⟨⟨x, hc⟩, Subtype.ext (Subtype.ext hx)⟩

private theorem curveZeta_rationalPointResidueCard {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (p : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    IsClosed {p default} ∧ Nat.card (X.residueField (p default)) = Nat.card k := by
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id f p hp
  have hp_range : Set.range p = {p default} := by
    ext q
    simp [Subsingleton.elim (α := Spec (.of k)) _ default, eq_comm]
  exact ⟨hp_range ▸ p.isClosedEmbedding.isClosed_range,
    (curveZeta_preimmersionResidueCard p default).symm.trans
      (Nat.card_congr (Spec.residueFieldIsoOfField (k := k) default).commRingCatIsoToRingEquiv.toEquiv)⟩


section Affine
open Polynomial
private theorem curveZeta_multipliable_of_summable_norm_sub_one {A : Type*} (f : A → ℂ)
    (h : Summable (fun a ↦ ‖f a - 1‖)) : Multipliable f := by
  have h' := Complex.multipliable_one_add_of_summable h.of_norm
  simpa only [add_sub_cancel] using h'

private theorem curveZeta_hasProd_fiberwise_div {A B : Type*} (f : A → ℂ) (g : B → ℂ) (π : A → B)
    {v w : ℂ} (hv : HasProd f v) (hs : Summable (fun x ↦ ‖f x - 1‖))
    (hw : HasProd g w) (hw0 : w ≠ 0) :
    HasProd (fun y : B ↦ (∏' x : {x : A // π x = y}, f x.val) / g y) (v / w) := by
  let Fib (y : B) := {x : A // π x = y}
  let e : (Σ y : B, Fib y) ≃ A := Equiv.sigmaFiberEquiv π
  have he : HasProd (f ∘ e) v := e.hasProd_iff.mpr hv
  let F (y : B) := ∏' x : Fib y, f x.val
  have hfiber (y : B) : HasProd (fun x : Fib y ↦ f x.val) (F y) := by
    have hs' : Summable (fun x : Fib y ↦ ‖f x.val - 1‖) :=
      hs.comp_injective (i := fun x : Fib y ↦ x.val) Subtype.val_injective
    exact (curveZeta_multipliable_of_summable_norm_sub_one (fun x : Fib y ↦ f x.val) hs').hasProd
  have h₁ : HasProd F v := he.sigma hfiber
  exact h₁.div₀ hw hw0

/-- The ideal generated by a monic irreducible polynomial records the finite
place with its residue field. -/
private theorem curveZeta_polynomialClosedPoints (K : Type u) [Field K] :
    ∃ e : {P : Polynomial K // P.Monic ∧ Irreducible P} ≃ closedPoints (Spec (.of (Polynomial K))),
      ∀ P, (e P).1.asIdeal = Ideal.span {P.val} := by
  let f : {P : Polynomial K // P.Monic ∧ Irreducible P} → closedPoints (Spec (.of (Polynomial K))) :=
    fun P ↦
      let hmax := (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
        (Polynomial.not_isField K)).mp P.prop.2
      ⟨⟨Ideal.span {P.val}, hmax.isPrime⟩,
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hmax⟩
  have hf (P : {P : Polynomial K // P.Monic ∧ Irreducible P}) :
      (f P).1.asIdeal = Ideal.span {P.val} := rfl
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro P Q h
    have hspan : Ideal.span {P.val} = Ideal.span {Q.val} :=
      congrArg (fun a : closedPoints (Spec (.of (Polynomial K))) ↦ a.1.asIdeal) h
    have hPQ : Q.val ∣ P.val := Ideal.mem_span_singleton.mp
      (hspan ▸ Ideal.mem_span_singleton_self P.val)
    have hQP : P.val ∣ Q.val := Ideal.mem_span_singleton.mp
      (hspan.symm ▸ Ideal.mem_span_singleton_self Q.val)
    exact Subtype.ext (Polynomial.eq_of_monic_of_associated P.prop.1 Q.prop.1
      (associated_of_dvd_dvd hQP hPQ))
  · intro p
    let I := p.1.asIdeal
    have hmax : I.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2
    obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal I).principal
    have hirr := (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
        (Polynomial.not_isField K)).mpr (hq ▸ hmax)
    let P := q * Polynomial.C q.leadingCoeff⁻¹
    have hm : P.Monic := Polynomial.monic_mul_leadingCoeff_inv hirr.ne_zero
    have hP : Associated P q := associated_mul_unit_left _ _
      (Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero)).isUnit)
    have hI : Irreducible P := hP.symm.irreducible hirr
    refine ⟨⟨P, hm, hI⟩, Subtype.ext (PrimeSpectrum.ext ?_)⟩
    rw [hf]
    change Ideal.span {P} = I
    rw [hq]
    exact le_antisymm
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hP.symm.dvd)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hP.dvd)))


/-- A polynomial quadratic has one repeated linear factor, two distinct linear
factors, or one quadratic irreducible factor. -/
private theorem curveZetaQuadraticArtin_localFactors (F : Type u) [Field F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] [NeZero (2 : F)]
    (a : F) (z : ℂ) (hz : ‖z‖ < 1) :
    let f : Polynomial F := Polynomial.X ^ 2 - C a
    (∏' q : {q : Polynomial F // q.Monic ∧ Irreducible q ∧ q ∣ f},
      (1 - z ^ q.val.natDegree)⁻¹) / (1 - z)⁻¹ =
      (1 - (quadraticCharFun F a : ℂ) * z)⁻¹ := by
  classical
  intro f
  let D := {q : Polynomial F // q.Monic ∧ Irreducible q ∧ q ∣ f}
  let g (q : D) := (1 - z ^ q.val.natDegree)⁻¹
  change (∏' q : D, g q) / (1 - z)⁻¹ = _
  have hz₁ : 1 - z ≠ 0 := sub_ne_zero.mpr fun he ↦ hz.not_ge (by rw [← he, norm_one])
  have hz₂ : 1 + z ≠ 0 := by
    intro he
    have h : z = -1 := eq_neg_of_add_eq_zero_right he
    rw [h, norm_neg, norm_one] at hz
    exact (lt_irrefl _ hz).elim
  have hdeg : f.natDegree = 2 := natDegree_X_pow_sub_C _
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have eq_divisor (p : D) (q : Polynomial F) (hq : q.Monic)
      (hqI : Irreducible q) (hd : p.val ∣ q) : p.val = q :=
    Polynomial.eq_of_monic_of_associated p.prop.1 hq (p.prop.2.1.associated_of_dvd hqI hd)
  by_cases ha : a = 0
  · have hf : f = Polynomial.X * Polynomial.X := by simp [f, ha, pow_two]
    let p : D := ⟨Polynomial.X, monic_X, irreducible_X, hf.symm ▸ dvd_mul_right _ _⟩
    have huniq (q : D) : q = p := by
      refine Subtype.ext (eq_divisor q Polynomial.X monic_X irreducible_X ?_)
      have hdiv : q.val ∣ Polynomial.X * Polynomial.X := hf ▸ q.prop.2.2
      exact (q.prop.2.1.prime.dvd_mul.mp hdiv).elim id id
    rw [tprod_eq_prod (s := {p}) (fun q hq ↦ (hq (Finset.mem_singleton.mpr (huniq q))).elim),
      Finset.prod_singleton]
    change (1 - z ^ (Polynomial.X : Polynomial F).natDegree)⁻¹ / (1 - z)⁻¹ = _
    simp [natDegree_X, inv_ne_zero hz₁, quadraticCharFun, ha]
  by_cases hs : IsSquare a
  · obtain ⟨b, hb⟩ := hs
    have hb0 : b ≠ 0 := fun h ↦ ha (by simp [hb, h])
    let p₀ := (Polynomial.X : Polynomial F) - C b
    let p₁ := (Polynomial.X : Polynomial F) - C (-b)
    have hf : f = p₀ * p₁ := by
      dsimp only [f, p₀, p₁]
      rw [hb, map_mul, map_neg]
      ring
    let p : D := ⟨p₀, monic_X_sub_C _, irreducible_X_sub_C _, hf.symm ▸ dvd_mul_right _ _⟩
    let q : D := ⟨p₁, monic_X_sub_C _, irreducible_X_sub_C _, hf.symm ▸ dvd_mul_left _ _⟩
    have hne : p ≠ q := by
      intro h
      have hcoeff := congrArg (fun v : D ↦ v.val.coeff 0) h
      change p₀.coeff 0 = p₁.coeff 0 at hcoeff
      have hb' : -b = b := by simpa [p₀, p₁] using hcoeff
      have : (2 : F) * b = 0 := by linear_combination -hb'
      exact mul_ne_zero (NeZero.ne _) hb0 this
    have hset (r : D) : r ∈ ({p, q} : Finset D) := by
      have hd : r.val ∣ p₀ * p₁ := hf ▸ r.prop.2.2
      rcases r.prop.2.1.prime.dvd_mul.mp hd with hp | hq
      · rw [show r = p from Subtype.ext (eq_divisor r p₀ p.prop.1 p.prop.2.1 hp)]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (Subtype.ext (eq_divisor r p₁ q.prop.1 q.prop.2.1 hq)))
    rw [tprod_eq_prod (s := {p, q}) (fun i hi ↦ (hi (hset i)).elim), Finset.prod_pair hne]
    change (1 - z ^ p₀.natDegree)⁻¹ * (1 - z ^ p₁.natDegree)⁻¹ / (1 - z)⁻¹ = _
    have hs' : IsSquare a := ⟨b, hb⟩
    simp only [p₀, p₁, natDegree_X_sub_C, pow_one, quadraticCharFun,
      ite_eq_right ha, ite_eq_left hs', Int.cast_one, one_mul]
    field_simp
  · have hIr : Irreducible f := by
      have hf₁ : f ≠ 1 := by
        intro h
        rw [h, natDegree_one] at hdeg
        omega
      apply (hm.irreducible_iff_lt_natDegree_lt hf₁).mpr
      intro p hp hpd hdiv
      have hp₁ : p.natDegree = 1 := by
        rw [hdeg, Finset.mem_Ioc] at hpd
        omega
      have hroot : IsRoot f (-p.coeff 0) := by
        apply dvd_iff_isRoot.mp
        rwa [C_neg, sub_neg_eq_add, ← hp.eq_X_add_C hp₁]
      apply hs
      have h : (-p.coeff 0) ^ 2 - a = 0 := by
        simpa only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C] using hroot
      exact ⟨-p.coeff 0, by simpa only [pow_two] using (sub_eq_zero.mp h).symm⟩
    let p : D := ⟨f, hm, hIr, dvd_refl _⟩
    have huniq (q : D) : q = p := Subtype.ext (eq_divisor q f hm hIr q.prop.2.2)
    rw [tprod_eq_prod (s := {p}) (fun q hq ↦ (hq (Finset.mem_singleton.mpr (huniq q))).elim),
      Finset.prod_singleton]
    change (1 - z ^ f.natDegree)⁻¹ / (1 - z)⁻¹ = _
    rw [hdeg]
    simp only [quadraticCharFun, ha, hs, ite_false, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add]
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]
    field_simp


open Polynomial in
private theorem curveZeta_closedPoint_adjoinRoot_card {K : Type u} [Field K] [Finite K]
    (p : closedPoints (Spec (.of (Polynomial K)))) {P : Polynomial K}
    (hp : p.val.asIdeal = Ideal.span {P}) (hm : P.Monic) :
    Nat.card ((Spec (.of (Polynomial K))).residueField p.val) =
      Nat.card K ^ P.natDegree := by
  let I := p.val.asIdeal
  have hmax : I.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.prop
  let e₁ := (Spec.residueFieldIso (.of (Polynomial K)) p.val).commRingCatIsoToRingEquiv
  let e₂ := RingEquiv.ofBijective (algebraMap (Polynomial K ⧸ I) I.ResidueField)
    I.bijective_algebraMap_quotient_residueField
  let e₃ : Polynomial K ⧸ I ≃+* AdjoinRoot P := Ideal.quotEquivOfEq hp
  have : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  rw [Nat.card_congr (e₁.trans (e₂.symm.trans e₃)).toEquiv,
    Module.natCard_eq_pow_finrank (K := K)]
  exact congrArg (Nat.card K ^ ·) (AdjoinRoot.powerBasis' hm).finrank

/-- Over a maximal ideal of the base, the points of the finite algebra are the
points of its quotient by the extension of that ideal. -/
private theorem curveZeta_closedPoints_quotientFiber {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (p : closedPoints (Spec (.of R)))
    (g : closedPoints (Spec (.of B)) → closedPoints (Spec (.of R)))
    (hg : ∀ x, (g x).val = PrimeSpectrum.comap (algebraMap R B) x.val) :
    let I := p.val.asIdeal
    let C := B ⧸ I.map (algebraMap R B)
    ∃ e : closedPoints (Spec (.of C)) ≃ {x // g x = p},
      ∀ x, Nat.card ((Spec (.of C)).residueField x.val) =
        Nat.card ((Spec (.of B)).residueField (e x).val.val) := by
  intro I C
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R B))))
  have : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _
    Ideal.Quotient.mk_surjective
  have hcl : closedPoints (Spec (.of C)) ⊆ f ⁻¹' closedPoints (Spec (.of B)) := by
    intro x hx
    change IsClosed {f x}
    simpa only [Set.image_singleton] using f.isClosedMap {x} hx
  obtain ⟨e, he⟩ := curveZeta_immersionClosedPoints f hcl
  have hImax : I.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.prop
  have hr : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.map (algebraMap R B)))) =
      PrimeSpectrum.zeroLocus ((I.map (algebraMap R B)) : Set B) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hh (x : closedPoints (Spec (.of B))) : x.val ∈ Set.range f ↔ g x = p := by
    change x.val ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.map (algebraMap R B)))) ↔ _
    rw [hr]
    let q : PrimeSpectrum B := x.val
    change q ∈ PrimeSpectrum.zeroLocus ((I.map (algebraMap R B)) : Set B) ↔ _
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
    constructor
    · intro h
      apply Subtype.ext
      rw [hg]
      exact PrimeSpectrum.ext (hImax.eq_of_le (PrimeSpectrum.comap _ x.val).isPrime.ne_top h).symm
    · intro h
      have heq := congrArg (fun v : closedPoints (Spec (.of R)) ↦ v.val.asIdeal) h
      rw [hg] at heq
      exact heq.ge
  refine ⟨e.trans (Equiv.subtypeEquivRight hh), ?_⟩
  intro x
  change Nat.card ((Spec (.of C)).residueField x.val) =
    Nat.card ((Spec (.of B)).residueField ((e x).val.val))
  rw [he]
  exact curveZeta_preimmersionResidueCard f x.val

/-- The closed points of a one-variable polynomial quotient are indexed by
the monic irreducible divisors of its defining polynomial. -/
private theorem curveZeta_closedPoints_adjoinRoot (F : Type u) [Field F] [Finite F] (f : Polynomial F) :
    ∃ e : {p : Polynomial F // p.Monic ∧ Irreducible p ∧ p ∣ f} ≃
        closedPoints (Spec (.of (AdjoinRoot f))),
      ∀ p, Nat.card ((Spec (.of (AdjoinRoot f))).residueField (e p).val) =
        Nat.card F ^ p.val.natDegree := by
  let j := Spec.map (CommRingCat.ofHom (AdjoinRoot.mk f))
  have hj : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _
    (AdjoinRoot.mk_surjective (g := f))
  have hcl : closedPoints (Spec (.of (AdjoinRoot f))) ⊆ j ⁻¹' closedPoints (Spec (.of (Polynomial F))) := by
    intro x hx
    change IsClosed {j x}
    simpa only [Set.image_singleton] using j.isClosedMap {x} hx
  obtain ⟨e, he⟩ := curveZeta_immersionClosedPoints j hcl
  obtain ⟨ep, hep⟩ := curveZeta_polynomialClosedPoints F
  let D := {p : Polynomial F // p.Monic ∧ Irreducible p}
  have hD (p : D) : p.val ∣ f ↔ (ep p).val ∈ Set.range j := by
    have hrange : Set.range (PrimeSpectrum.comap (AdjoinRoot.mk f)) = PrimeSpectrum.zeroLocus {f} := by
      rw [range_comap_of_surjective _ _ (AdjoinRoot.mk_surjective (g := f)),
        show RingHom.ker (AdjoinRoot.mk f) = Ideal.span {f} from Ideal.mk_ker,
        PrimeSpectrum.zeroLocus_span]
    change _ ↔ (ep p).val ∈ Set.range (PrimeSpectrum.comap (AdjoinRoot.mk f))
    rw [hrange]
    let v : PrimeSpectrum (Polynomial F) := (ep p).val
    change _ ↔ v ∈ PrimeSpectrum.zeroLocus ({f} : Set (Polynomial F))
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change _ ↔ f ∈ (ep p).val.asIdeal
    rw [hep, Ideal.mem_span_singleton]
  let t : {p : Polynomial F // p.Monic ∧ Irreducible p ∧ p ∣ f} ≃ {p : D // p.val ∣ f} :=
    { toFun := fun p ↦ ⟨⟨p.val, p.prop.1, p.prop.2.1⟩, p.prop.2.2⟩
      invFun := fun p ↦ ⟨p.val, p.val.prop.1, p.val.prop.2, p.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let E := t.trans ((Equiv.subtypeEquiv ep hD).trans e.symm)
  refine ⟨E, fun p ↦ ?_⟩
  have h := curveZeta_preimmersionResidueCard j (E p).val
  have hJ : j (E p).val = (ep (t p).val).val := by
    rw [← he]
    exact congrArg (fun x ↦ x.val.val) (e.apply_symm_apply _)
  rw [h, hJ]
  exact curveZeta_closedPoint_adjoinRoot_card _ (hep (t p).val) (t p).val.prop.1

private theorem curveZeta_closedPoints_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    ∃ e : closedPoints X ≃ closedPoints Y, ∀ x, (e x).val = f x.val := by
  have hc : closedPoints X ⊆ f ⁻¹' closedPoints Y := by
    intro x hx
    change IsClosed {f x}
    simpa only [Set.image_singleton] using f.isClosedMap {x} hx
  obtain ⟨e, he⟩ := curveZeta_immersionClosedPoints f hc
  have h (y : closedPoints Y) : y.val ∈ Set.range f := by
    rw [Set.range_eq_univ.mpr f.surjective]
    trivial
  exact ⟨e.trans (Equiv.subtypeUnivEquiv h), he⟩

private theorem curveZetaEllipticExample_finiteArtinFactor
    (s : {s : ℂ // 1 < s.re}) :
    let k := GaloisField 3 2
    let x : Polynomial k := Polynomial.X
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    let B := AdjoinRoot P
    ∀ (ep : {p : Polynomial k // p.Monic ∧ Irreducible p} ≃
        closedPoints (Spec (.of (Polynomial k))))
      (_hep : ∀ p, (ep p).val.asIdeal = Ideal.span {p.val})
      (g : closedPoints (Spec (.of B)) → closedPoints (Spec (.of (Polynomial k))))
      (_hg : ∀ v, (g v).val = PrimeSpectrum.comap (AdjoinRoot.of P) v.val)
      (p : {p : Polynomial k // p.Monic ∧ Irreducible p}),
      let F := AdjoinRoot p.val
      let a := AdjoinRoot.root p.val ^ 3 - AdjoinRoot.root p.val
      let z := ((9 : ℂ) ^ p.val.natDegree) ^ (-s.val)
      (∏' v : {v : closedPoints (Spec (.of B)) // g v = ep p},
        curveZetaEulerFactor v.val s.val) / curveZetaEulerFactor (ep p) s.val =
        (1 - (@quadraticCharFun F _ (Classical.decEq F)
          (fun _ ↦ Classical.propDecidable _) a : ℂ) * z)⁻¹ := by
  classical
  intro k x P B ep hep g hg p F a z
  let : Fact (Irreducible p.val) := ⟨p.prop.2⟩
  have : Module.Finite k F := p.prop.1.finite_adjoinRoot
  have : Finite F := Module.finite_of_finite k
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap k F).injective 3
  have : NeZero (2 : F) := ⟨(CharP.cast_eq_zero_iff F 3 2).not.mpr (by decide)⟩
  let I := (ep p).val.asIdeal
  let C := B ⧸ I.map (AdjoinRoot.of P)
  let Q : Polynomial F := Polynomial.X ^ 2 - Polynomial.C a
  let eI : Polynomial k ⧸ I ≃+* F := Ideal.quotEquivOfEq (hep p)
  have hQ : (P.map (Ideal.Quotient.mk I)).map eI = Q := by
    rw [Polynomial.map_map]
    simp only [P, x, Q, a, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_pow, map_sub, RingHom.comp_apply]
    rfl
  let isoRing : C ≃+* AdjoinRoot Q :=
    (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I P).trans
      (AdjoinRoot.mapRingEquiv eI _ _ (Associated.of_eq hQ))
  let iso := Spec.map isoRing.toCommRingCatIso.hom
  have : IsIso iso := inferInstanceAs (IsIso (Spec.map isoRing.toCommRingCatIso.hom))
  obtain ⟨e₁, h₁⟩ := curveZeta_closedPoints_adjoinRoot F Q
  obtain ⟨e₂, h₂⟩ := curveZeta_closedPoints_iso iso
  obtain ⟨e₃, h₃⟩ := curveZeta_closedPoints_quotientFiber (ep p) g hg
  let e := e₁.trans (e₂.trans e₃)
  have hcard (q : {q : Polynomial F // q.Monic ∧ Irreducible q ∧ q ∣ Q}) :
      Nat.card ((Spec (.of B)).residueField (e q).val.val) = Nat.card F ^ q.val.natDegree := by
    change Nat.card ((Spec (.of B)).residueField (e₃ (e₂ (e₁ q))).val.val) = _
    have he' := curveZeta_preimmersionResidueCard iso (e₁ q).val
    have hIso : Nat.card ((Spec (.of C)).residueField (e₂ (e₁ q)).val) =
        Nat.card F ^ q.val.natDegree := by rw [h₂]; exact he'.symm.trans (h₁ q)
    exact (h₃ (e₂ (e₁ q))).symm.trans hIso
  have hk : Nat.card k = 9 := GaloisField.card 3 2 (by decide)
  have hF : Nat.card F = 9 ^ p.val.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := k), hk, (AdjoinRoot.powerBasis' p.prop.1).finrank]
    rfl
  have hz : ((Nat.card F : ℕ) : ℂ) ^ (-s.val) = z := by
    rw [hF, Nat.cast_pow]
    rfl
  have hz' : ‖z‖ < 1 := by
    have hF₂ : 2 ≤ Nat.card F := Finite.one_lt_card
    have h₁ : (1 : ℝ) < Nat.card F := by exact_mod_cast hF₂
    rw [← hz, Complex.norm_natCast_cpow_of_pos (by omega : 0 < Nat.card F), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg h₁ (by linarith [s.prop])
  have hprod :
      (∏' v : {v : closedPoints (Spec (.of B)) // g v = ep p},
        curveZetaEulerFactor v.val s.val) =
      ∏' q : {q : Polynomial F // q.Monic ∧ Irreducible q ∧ q ∣ Q},
        (1 - z ^ q.val.natDegree)⁻¹ := by
    rw [← e.tprod_eq]
    congr 1
    funext q
    change (1 - (Nat.card ((Spec (.of B)).residueField (e q).val.val) : ℂ) ^ (-s.val))⁻¹ = _
    rw [hcard, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, hz]
  have hbase : curveZetaEulerFactor (ep p) s.val = (1 - z)⁻¹ := by
    change (1 - (Nat.card ((Spec (.of (Polynomial k))).residueField (ep p).val) : ℂ) ^ (-s.val))⁻¹ = _
    rw [curveZeta_closedPoint_adjoinRoot_card (ep p) (hep p) p.prop.1, hk, Nat.cast_pow]
    rfl
  rw [hprod, hbase]
  exact curveZetaQuadraticArtin_localFactors F a z hz'

end Affine

private theorem curveZetaEulerFactor_ne_zero_of_card_ne_one (n : ℕ) (hn : n ≠ 1) (s : {s : ℂ // 1 < s.re}) :
    (1 - (n : ℂ) ^ (-s.val))⁻¹ ≠ 0 := by
  by_cases h0 : n = 0
  · have hs : s.val ≠ 0 := by
      intro hs
      have hr := s.prop
      rw [hs, Complex.zero_re] at hr
      linarith
    rw [h0, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs), sub_zero, inv_one]
    exact one_ne_zero
  · apply inv_ne_zero
    have h₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnorm : ‖(n : ℂ) ^ (-s.val)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h0), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg h₁ (by linarith [s.prop])
    exact sub_ne_zero.mpr fun h ↦ hnorm.not_ge (by rw [← h, norm_one])

private theorem curveZetaEulerProduct_ne_zero {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (s : {s : ℂ // 1 < s.re}) : curveZetaEulerProduct f s ≠ 0 := by
  have h (x : closedPoints X) : curveZetaEulerFactor x s.val ≠ 0 := by
    let n := Nat.card (X.residueField x.val)
    have h₁ : n ≠ 1 := by
      cases finite_or_infinite (X.residueField x.val)
      · exact (Finite.one_lt_card (α := X.residueField x.val)).ne'
      · simp [n, Nat.card_eq_zero_of_infinite]
    exact curveZetaEulerFactor_ne_zero_of_card_ne_one n h₁ s
  have hh := tprod_one_add_ne_zero_of_summable (f := fun x : closedPoints X ↦
    curveZetaEulerFactor x s.val - 1) (fun x ↦ by simpa only [add_sub_cancel] using h x)
    (summable_curveZetaEulerFactor_sub_one f s)
  exact (show (∏' x : closedPoints X, (1 + (curveZetaEulerFactor x s.val - 1))) =
      curveZetaEulerProduct f s by simp only [add_sub_cancel, curveZetaEulerProduct]) ▸ hh

private theorem curveZetaAffineChart_hasProd {k : Type u} [Field k] [Finite k] {X T : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyConnected f]
    (j : T ⟶ X) [IsOpenImmersion j] (p : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _)
    (hcomplement : (Set.range j)ᶜ = {p default}) (s : {s : ℂ // 1 < s.re}) :
    Summable (fun x : closedPoints T ↦ ‖curveZetaEulerFactor x s.val - 1‖) ∧
      HasProd (fun x : closedPoints T ↦ curveZetaEulerFactor x s.val)
        (curveZetaEulerProduct f s / (1 - (Nat.card k : ℂ) ^ (-s.val))⁻¹) := by
  classical
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨e, he⟩ := curveZeta_immersionClosedPoints j j.closedPoints_subset_preimage_closedPoints
  obtain ⟨hpcl, hpcard⟩ := curveZeta_rationalPointResidueCard f p hp
  let x₀ : closedPoints X := ⟨p default, hpcl⟩
  let F (x : closedPoints X) := curveZetaEulerFactor x s.val
  let w := (1 - (Nat.card k : ℂ) ^ (-s.val))⁻¹
  have hw : F x₀ = w := by
    change (1 - (Nat.card (X.residueField (p default)) : ℂ) ^ (-s.val))⁻¹ = w
    rw [hpcard]
  have h₀ : F x₀ ≠ 0 := hw ▸ curveZetaEulerFactor_ne_zero_of_card_ne_one (Nat.card k) Finite.one_lt_card.ne' s
  let S : Set (closedPoints X) := {x₀}ᶜ
  have hS (x : closedPoints X) : x.val ∈ Set.range j ↔ x ∈ S := by
    change x.val ∈ Set.range j ↔ x ≠ x₀
    have h : x.val ∈ (Set.range j)ᶜ ↔ x = x₀ := by
      rw [hcomplement, Set.mem_singleton_iff, Subtype.ext_iff]
    exact not_not.symm.trans (not_congr h)
  let e' := e.trans (Equiv.subtypeEquivRight hS)
  have hSsum : Summable (fun x : S ↦ ‖F x.val - 1‖) :=
    (summable_curveZetaEulerFactor_sub_one f s).comp_injective (i := fun x : S ↦ x.val)
      Subtype.val_injective
  have ha (x : closedPoints T) : curveZetaEulerFactor x s.val = F (e' x).val := by
    change (1 - (Nat.card (T.residueField x.val) : ℂ) ^ (-s.val))⁻¹ =
      (1 - (Nat.card (X.residueField (e x).val.val) : ℂ) ^ (-s.val))⁻¹
    rw [he, curveZeta_preimmersionResidueCard j]
  refine ⟨(hSsum.comp_injective e'.injective).congr (fun x ↦ by rw [ha]; rfl), ?_⟩
  have hc := (curveZeta_multipliable_of_summable_norm_sub_one (fun x : S ↦ F x.val) hSsum).hasProd
  have hs := hasProd_singleton x₀ F
  have hmul := (hs.mul_compl hc).unique (hasProd_curveZetaEulerProduct f s)
  have hF : HasProd (fun x : S ↦ F x.val) (curveZetaEulerProduct f s / w) := by
    rw [← hw]
    exact (eq_div_iff h₀).mpr ((mul_comm _ _).trans hmul) ▸ hc
  exact (e'.hasProd_iff.mpr hF).congr_fun ha

section Infinity

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem curveZetaProjectiveSpace_coordinateAxis_unique (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    let A := homogeneousSubmodule (Fin (n + 1)) k
    let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k := MvPolynomial.X
    ∀ p q : ProjectiveSpectrum A,
      x i ∉ p.asHomogeneousIdeal → x i ∉ q.asHomogeneousIdeal →
      (∀ j ≠ i, x j ∈ p.asHomogeneousIdeal) →
      (∀ j ≠ i, x j ∈ q.asHomogeneousIdeal) → p = q := by
  classical
  intro A x p q hp hq hp' hq'
  let coords : Fin (n + 1) → k := fun j ↦ if j = i then 1 else 0
  let f := MvPolynomial.eval coords
  have test (v : ProjectiveSpectrum A) (hv : x i ∉ v.asHomogeneousIdeal)
      (hv' : ∀ j ≠ i, x j ∈ v.asHomogeneousIdeal)
      (d : ℕ) (a : MvPolynomial (Fin (n + 1)) k) (ha : a ∈ A d) :
      a ∈ v.asHomogeneousIdeal ↔ f a = 0 := by
    let I := v.asHomogeneousIdeal.toIdeal
    let R := MvPolynomial (Fin (n + 1)) k ⧸ I
    let m := Ideal.Quotient.mk I
    have : I.IsPrime := v.isPrime
    have : IsDomain R := Ideal.Quotient.isDomain I
    let c := m.comp C
    let w : Fin (n + 1) → R := fun j ↦ c (coords j)
    let t := m (x i)
    have ht : t ≠ 0 := fun h ↦ hv (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hscale : eval₂Hom c (t • w) = m := by
      apply MvPolynomial.ringHom_ext
      · intro b
        rw [eval₂Hom_C]
        rfl
      · intro j
        rw [eval₂Hom_X']
        change t * c (coords j) = m (x j)
        by_cases h : j = i
        · subst j
          simp [coords, t]
        · rw [show coords j = 0 from ite_eq_right h, map_zero, mul_zero]
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hv' j h)).symm
    have heval : eval₂Hom c w = c.comp f := by
      apply MvPolynomial.ringHom_ext
      · simp [f]
      · simp [w, f]
    have h := (show a.IsHomogeneous d from ha).map c |>.eval_smul t w
    simp only [eval_map] at h
    change eval₂Hom c (t • w) a = t ^ d * eval₂Hom c w a at h
    rw [hscale, heval, RingHom.comp_apply] at h
    change a ∈ I ↔ f a = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem, h, mul_eq_zero]
    simp only [pow_ne_zero _ ht, false_or, map_eq_zero c]
  apply ProjectiveSpectrum.ext
  exact HomogeneousIdeal.ext' fun d a ha ↦ (test p hp hp' d a ha).trans (test q hq hq' d a ha).symm

private theorem curveZetaProjectiveSpace_coordinateAxis_point (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    let A := homogeneousSubmodule (Fin (n + 1)) k
    let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k := MvPolynomial.X
    let L := curveZetaProjectiveSpace k n
    ∃ (p : Spec (.of k) ⟶ L.left), p ≫ L.hom = 𝟙 _ ∧
      p default ∈ Proj.basicOpen A (x i) ∧ ∀ j ≠ i, p default ∉ Proj.basicOpen A (x j) := by
  classical
  intro A x L
  let coords : Fin (n + 1) → k := fun j ↦ if j = i then 1 else 0
  let f := MvPolynomial.eval coords
  let v := (Scheme.ΓSpecIso (.of k)).inv.hom.comp f
  have hvX (j : Fin (n + 1)) : v (x j) = (Scheme.ΓSpecIso (.of k)).inv (coords j) := by
    change (Scheme.ΓSpecIso (.of k)).inv (f (MvPolynomial.X j)) = _
    rw [eval_X]
  have hv : (HomogeneousIdeal.irrelevant A).toIdeal.map v = ⊤ := by
    apply (Ideal.eq_top_iff_one _).2
    have hi := HomogeneousIdeal.mem_irrelevant_of_mem A (by decide : 0 < 1)
      (isHomogeneous_X k i)
    have h := Ideal.mem_map_of_mem v hi
    rwa [hvX, show coords i = 1 from ite_eq_left rfl, map_one] at h
  let p := Proj.fromOfGlobalSections A v hv
  refine ⟨p, ?_, ?_, ?_⟩
  · change p ≫ Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (A 0))) = 𝟙 _
    change Proj.fromOfGlobalSections A v hv ≫ _ = _
    rw [Proj.fromOfGlobalSections_toSpecZero_assoc,
      show (Spec (.of k)).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of k)).hom from
        Scheme.isoSpec_Spec_hom _, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext b
    change (Scheme.ΓSpecIso (.of k)).hom ((Scheme.ΓSpecIso (.of k)).inv (f (C b))) = b
    rw [Iso.inv_hom_id_apply, eval_C]
  · have h : p ⁻¹ᵁ Proj.basicOpen A (x i) = (⊤ : (Spec (.of k)).Opens) := by
      rw [Proj.fromOfGlobalSections_preimage_basicOpen A v hv Nat.one_pos
        (isHomogeneous_X k i), hvX, show coords i = 1 from ite_eq_left rfl, map_one,
        Scheme.basicOpen_one]
    change (default : Spec (.of k)) ∈ p ⁻¹ᵁ Proj.basicOpen A (x i)
    rw [h]
    trivial
  · intro j hj hj'
    have h : p ⁻¹ᵁ Proj.basicOpen A (x j) = (⊥ : (Spec (.of k)).Opens) := by
      rw [Proj.fromOfGlobalSections_preimage_basicOpen A v hv Nat.one_pos
        (isHomogeneous_X k j), hvX, show coords j = 0 from ite_eq_right hj, map_zero,
        Scheme.basicOpen_zero]
    exact (show (default : Spec (.of k)) ∉ (⊥ : (Spec (.of k)).Opens) from id) (h ▸ hj')

private theorem curveZetaProjectiveSpace_coordinates_cover (k : Type u) [Field k] (n : ℕ) :
    let A := homogeneousSubmodule (Fin (n + 1)) k
    ∀ p : Proj A, ∃ i : Fin (n + 1), p ∈ Proj.basicOpen A (MvPolynomial.X (R := k) i) := by
  intro A p
  let : IsScalarTower k (A 0) (MvPolynomial (Fin (n + 1)) k) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hA : Algebra.adjoin (A 0)
      (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)) = ⊤ := by
    apply Subalgebra.restrictScalars_injective k
    rw [Subalgebra.restrictScalars_top, ← top_le_iff, ← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_le fun _ hx ↦ Algebra.subset_adjoin hx
  have hcover := Proj.iSup_basicOpen_eq_top' A MvPolynomial.X
    (fun i ↦ ⟨1, isHomogeneous_X k i⟩) hA
  exact TopologicalSpace.Opens.mem_iSup.mp (show p ∈ ⨆ i, Proj.basicOpen A (MvPolynomial.X i) from
    hcover.symm ▸ trivial)

private theorem curveZetaProjectiveLine_infinity (k : Type u) [Field k] :
    let L := curveZetaProjectiveSpace k 1
    let A := homogeneousSubmodule (Fin 2) k
    ∃ p : Spec (.of k) ⟶ L.left, p ≫ L.hom = 𝟙 _ ∧
      ((Proj.basicOpen A (MvPolynomial.X (Fin.last 1)) : Set (Proj A))ᶜ) = {p default} := by
  classical
  intro L A
  obtain ⟨p, hp, hp₀, hp'⟩ := curveZetaProjectiveSpace_coordinateAxis_point k 1 0
  refine ⟨p, hp, Set.ext fun q ↦ ?_⟩
  change (q ∉ Proj.basicOpen A (MvPolynomial.X (Fin.last 1))) ↔ q = p default
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have hp₁ := hp' 1 h1
  refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ hp₁⟩
  have hq₀ : q ∈ Proj.basicOpen A (MvPolynomial.X 0) := by
    obtain ⟨i, hi⟩ := curveZetaProjectiveSpace_coordinates_cover k 1 q
    fin_cases i
    · exact hi
    · exact (hq hi).elim
  apply curveZetaProjectiveSpace_coordinateAxis_unique k 1 0 q (p default)
  · exact hq₀
  · exact hp₀
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact not_not.mp hq
  · exact fun l hl ↦ not_not.mp (hp' l hl)

private theorem curveZetaEllipticExample_infinity (k : Type u) [Field k] :
    let E := curveZetaEllipticExample k
    let i := curveZetaEllipticExampleInclusion k
    let A := homogeneousSubmodule (Fin 3) k
    ∃ p : Spec (.of k) ⟶ E.left, p ≫ E.hom = 𝟙 _ ∧
      ((i ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (Fin.last 2)) : Set E.left)ᶜ) = {p default} := by
  classical
  intro E i A
  let x := MvPolynomial.X (R := k) (0 : Fin 3)
  let y := MvPolynomial.X (R := k) (1 : Fin 3)
  let z := MvPolynomial.X (R := k) (2 : Fin 3)
  let F := curveZetaEllipticExampleEquation k
  let Z := (Proj.basicOpen A F).compl
  have hi : Set.range i = (Z : Set (Proj A)) := by
    change Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hi_inj : Function.Injective i := by
    change Function.Injective (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
    exact (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.isClosedEmbedding.injective
  obtain ⟨p₀, hp₀k, hpy, hp₀⟩ := curveZetaProjectiveSpace_coordinateAxis_point k 2 1
  let a := p₀ default
  let Ia := a.asHomogeneousIdeal.toIdeal
  have hx : x ∈ Ia := by
    change x ∈ a.asHomogeneousIdeal
    exact not_not.mp (hp₀ 0 (by decide))
  have hz : z ∈ Ia := by
    change z ∈ a.asHomogeneousIdeal
    exact not_not.mp (hp₀ 2 (by decide))
  have hF : F ∈ Ia := by
    change y ^ 2 * z - x ^ 3 + x * z ^ 2 ∈ Ia
    exact Ia.add_mem (Ia.sub_mem (Ia.mul_mem_left _ hz) (Ia.pow_mem_of_mem hx 3 (by decide)))
      (Ia.mul_mem_right _ hx)
  have hp₀z : Set.range p₀ ⊆ (Z : Set (Proj A)) := by
    rintro _ ⟨b, rfl⟩
    rw [Subsingleton.elim b default]
    change ¬ F ∉ Ia
    exact fun h ↦ h hF
  have hp₀closed : IsClosedImmersion p₀ :=
    isClosedImmersion_of_comp_eq_id (curveZetaProjectiveSpace k 2).hom p₀ hp₀k
  obtain ⟨p, hp⟩ := curveZeta_liftToVanishingIdeal p₀ Z hp₀z
  have hp' : p ≫ i = p₀ := hp
  refine ⟨p, ?_, Set.ext fun q ↦ ?_⟩
  · change p ≫ i ≫ (curveZetaProjectiveSpace k 2).hom = 𝟙 _
    exact (Category.assoc p i _).symm.trans ((reassoc_of% hp') _ |>.trans hp₀k)
  · change i q ∉ Proj.basicOpen A z ↔ q = p default
    have hpa : i (p default) = a := congrArg (fun f : Spec (.of k) ⟶ Proj A ↦ f default) hp'
    refine ⟨fun hq ↦ hi_inj ?_, fun h ↦ ?_⟩
    · rw [hpa]
      let v := i q
      let I := v.asHomogeneousIdeal.toIdeal
      have hqz : z ∈ I := not_not.mp hq
      have hqF : F ∈ I := by
        have hv : v ∈ (Z : Set (Proj A)) := hi ▸ Set.mem_range_self q
        exact not_not.mp hv
      have hqx : x ∈ I := by
        apply v.isPrime.mem_of_pow_mem 3
        have e : x ^ 3 = y ^ 2 * z + x * z ^ 2 - F := by
          dsimp only [F, curveZetaEllipticExampleEquation, x, y, z]
          ring
        rw [e]
        exact I.sub_mem (I.add_mem (I.mul_mem_left _ hqz)
          (I.mul_mem_left _ (I.pow_mem_of_mem hqz 2 (by decide)))) hqF
      have hqy : y ∉ I := by
        obtain ⟨l, hl⟩ := curveZetaProjectiveSpace_coordinates_cover k 2 v
        fin_cases l
        · exact (hl hqx).elim
        · exact hl
        · exact (hl hqz).elim
      apply curveZetaProjectiveSpace_coordinateAxis_unique k 2 1 v a hqy hpy ?_ (fun l hl ↦ not_not.mp (hp₀ l hl))
      intro l hl
      fin_cases l
      · exact hqx
      · exact (hl rfl).elim
      · exact hqz
    · rw [h, hpa]
      exact hp₀ 2 (by decide)

end Infinity

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem curveZetaQuadraticArtinProduct_eq_quotient_of_charts (s : {s : ℂ // 1 < s.re}) :
    let k := GaloisField 3 2
    let E := curveZetaEllipticExample k
    let L := curveZetaProjectiveSpace k 1
    let x : Polynomial k := Polynomial.X
    let P := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    let B := AdjoinRoot P
    let e := curveZetaEllipticExample_curve k
    let l := curveZetaProjectiveLine_curve k
    letI := e.1
    letI := e.2.1
    letI := e.2.2
    letI := l.1
    letI := l.2.1
    letI := l.2.2
    ∀ (j : Spec (.of B) ⟶ E.left) (lPt : Spec (.of (Polynomial k)) ⟶ L.left)
      [IsOpenImmersion j] [IsOpenImmersion lPt],
      (Set.range j)ᶜ = ((curveZetaEllipticExampleInclusion k ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) k)
          (MvPolynomial.X (Fin.last 2))) : Set E.left)ᶜ →
      (Set.range lPt)ᶜ = ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k)
          (MvPolynomial.X (Fin.last 1))) :
          Set (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)))ᶜ →
      curveZetaQuadraticArtinProduct s =
        curveZetaEulerProduct E.hom s / curveZetaEulerProduct L.hom s := by
  classical
  intro k E L x P B e l j lPt hj hl hE hL
  have : SmoothOfRelativeDimension 1 E.hom := e.1
  have : IsProper E.hom := e.2.1
  have : GeometricallyConnected E.hom := e.2.2
  have : SmoothOfRelativeDimension 1 L.hom := l.1
  have : IsProper L.hom := l.2.1
  have : GeometricallyConnected L.hom := l.2.2
  obtain ⟨p, hp, hpRange⟩ := curveZetaEllipticExample_infinity k
  obtain ⟨q, hq, hqRange⟩ := curveZetaProjectiveLine_infinity k
  have hE' := curveZetaAffineChart_hasProd E.hom j p hp (hE.trans hpRange) s
  have hL' := curveZetaAffineChart_hasProd L.hom lPt q hq (hL.trans hqRange) s
  let C := (1 - (Nat.card k : ℂ) ^ (-s.val))⁻¹
  have hC : C ≠ 0 := curveZetaEulerFactor_ne_zero_of_card_ne_one (Nat.card k) Finite.one_lt_card.ne' s
  have hL₀ : curveZetaEulerProduct L.hom s ≠ 0 := curveZetaEulerProduct_ne_zero L.hom s
  have hL'₀ : curveZetaEulerProduct L.hom s / C ≠ 0 := div_ne_zero hL₀ hC
  let π := Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))
  have hPm : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have : IsFinite π := by
    apply (IsFinite.SpecMap_iff _).mpr
    change (algebraMap (Polynomial k) B).Finite
    exact RingHom.finite_algebraMap.mpr hPm.finite_adjoinRoot
  have hfiniteType : LocallyOfFiniteType (Spec.map
      (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : JacobsonSpace (Spec (.of (Polynomial k))) :=
    LocallyOfFiniteType.jacobsonSpace (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
  let g (v : closedPoints (Spec (.of B))) : closedPoints (Spec (.of (Polynomial k))) :=
    ⟨π v.val, π.closedPoints_subset_preimage_closedPoints v.prop⟩
  obtain ⟨ep, hep⟩ := curveZeta_polynomialClosedPoints k
  have hg : ∀ v, (g v).val = PrimeSpectrum.comap (AdjoinRoot.of P) v.val := fun _ ↦ rfl
  have hprod := curveZeta_hasProd_fiberwise_div
    (fun v : closedPoints (Spec (.of B)) ↦ curveZetaEulerFactor v s.val)
    (fun v : closedPoints (Spec (.of (Polynomial k))) ↦ curveZetaEulerFactor v s.val)
    g hE'.2 hE'.1 hL'.2 hL'₀
  have h := ep.hasProd_iff.mpr hprod
  have h' := h.congr_fun (fun p ↦ (curveZetaEllipticExample_finiteArtinFactor s ep hep g hg p).symm)
  change curveZetaQuadraticArtinProduct s =
    curveZetaEulerProduct E.hom s / curveZetaEulerProduct L.hom s
  rw [curveZetaQuadraticArtinProduct, h'.tprod_eq]
  change (curveZetaEulerProduct E.hom s / C) / (curveZetaEulerProduct L.hom s / C) = _
  field_simp

/-- Paper: §15.2, p. 627. Over the field of nine elements the quadratic
Artin product is the quotient of the zeta functions of the cubic and the line. -/
theorem curveZetaQuadraticArtinProduct_eq_quotient (s : {s : ℂ // 1 < s.re}) :
    let E := (curveZetaEllipticExample (GaloisField 3 2)).hom
    let L := (curveZetaProjectiveSpace (GaloisField 3 2) 1).hom
    let e := curveZetaEllipticExample_curve (GaloisField 3 2)
    let l := curveZetaProjectiveLine_curve (GaloisField 3 2)
    letI := e.1
    letI := e.2.1
    letI := e.2.2
    letI := l.1
    letI := l.2.1
    letI := l.2.2
    curveZetaQuadraticArtinProduct s = curveZetaEulerProduct E s / curveZetaEulerProduct L s := by
  obtain ⟨_, j, hj, _, hE⟩ := curveZetaEllipticExample_chart
  let k := GaloisField 3 2
  let l := curveZetaAffineChartPoint k (fun _ : Fin 1 ↦ Polynomial.X (R := k))
  obtain ⟨hl, hL⟩ := curveZetaProjectiveLine_affineChart k
  have : IsOpenImmersion l := hl
  exact curveZetaQuadraticArtinProduct_eq_quotient_of_charts s j l
    (congrArg (fun S : Set _ ↦ Sᶜ) hE) (congrArg (fun S : Set _ ↦ Sᶜ) hL)

end QuadraticArtinProduct

/-- Paper: §15.2, p. 627. The quadratic Artin product agrees on its
convergence half-plane with the entire function `(1 + 3 · 9⁻ˢ)²`. -/
theorem curveZetaQuadraticArtinProduct_eq_sq (s : {s : ℂ // 1 < s.re}) :
    curveZetaQuadraticArtinProduct s = (1 + 3 * (9 : ℂ) ^ (-s.val)) ^ 2 := by
  let k := GaloisField 3 2
  let E := (curveZetaEllipticExample k).hom
  let L := (curveZetaProjectiveSpace k 1).hom
  let e := curveZetaEllipticExample_curve k
  let l := curveZetaProjectiveLine_curve k
  let := e.1
  let := e.2.1
  let := e.2.2
  let := l.1
  let := l.2.1
  let := l.2.2
  have hk : Nat.card k = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  have hmax : curveZetaIsMaximal L 3 := by
    refine ⟨hk, ?_⟩
    rw [curveZetaProjectiveLine_card k, curveZetaProjectiveLine_genus k, hk]
  let u : ℂ := (Nat.card k : ℂ) ^ (-s.val)
  let D : ℂ := (1 - u) * (1 - (Nat.card k : ℂ) * u)
  have hL := curveZeta_maximal_eulerProduct L 3 hmax s
  change curveZetaEulerProduct L s = (1 + (3 : ℂ) * u) ^ (2 * curveZetaGenus L) / D at hL
  rw [curveZetaProjectiveLine_genus k, mul_zero, pow_zero] at hL
  have hE := curveZetaEllipticExample_frobenius_nine.2.2 s
  change curveZetaEulerProduct E s * (1 - u) * (1 - (Nat.card k : ℂ) * u) =
    ((Polynomial.X + 3 : Polynomial ℂ) ^ 2).reverse.eval u at hE
  rw [← Polynomial.C_ofNat (R := ℂ) 3,
    curveZeta_eval_reverse_X_add_C_pow, mul_assoc] at hE
  have hU : u = (9 : ℂ) ^ (-s.val) := by
    dsimp only [u]
    rw [hk]
    norm_num
  have hQ : curveZetaQuadraticArtinProduct s = curveZetaEulerProduct E s / curveZetaEulerProduct L s :=
    curveZetaQuadraticArtinProduct_eq_quotient s
  rw [hQ, hL, div_div_eq_mul_div, div_one, ← hU]
  exact hE

/-- Paper: §15.2, p. 627. The continued quadratic factor has a double zero
at every preimage of `-1/3` under `s ↦ 9⁻ˢ`. -/
theorem curveZetaQuadraticArtin_zero_order (s : ℂ) (hs : (9 : ℂ) ^ (-s) = -1 / 3) :
    meromorphicOrderAt (fun z : ℂ ↦ (1 + 3 * (9 : ℂ) ^ (-z)) ^ 2) s = 2 := by
  let L : ℂ := Real.log 9
  have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  let f (z : ℂ) := 1 + 3 * Complex.exp (-(z * L))
  have hfun (z : ℂ) : 1 + 3 * (9 : ℂ) ^ (-z) = f z := by
    rw [show (9 : ℂ) ^ (-z) = Complex.exp (-(z * L)) from
      natCast_cpow_eq_exp 9 (by decide) z]
  have hf : AnalyticAt ℂ f s := by dsimp only [f]; fun_prop
  have hzero : f s = 0 := by rw [← hfun, hs]; norm_num
  have hderiv : deriv f s ≠ 0 := by
    have hd : HasDerivAt f (3 * (Complex.exp (-(s * L)) * (-L))) s := by
      simpa only [f, id_eq, Pi.neg_apply, one_mul] using
        (((hasDerivAt_id s).mul_const L).neg.cexp.const_mul 3).const_add 1
    rw [hd.deriv]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr hL))
  have horder : meromorphicOrderAt f s = 1 := by
    have h := meromorphicOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := fun z : ℂ ↦ z)
      (g := f) (x := s) hf hderiv
    change meromorphicOrderAt f s = meromorphicOrderAt id (f s) at h
    rw [hzero, meromorphicOrderAt_id] at h
    exact h
  rw [show (fun z : ℂ ↦ (1 + 3 * (9 : ℂ) ^ (-z)) ^ 2) = f ^ 2 from
    funext fun z ↦ congrArg (fun a : ℂ ↦ a ^ 2) (hfun z)]
  rw [meromorphicOrderAt_pow hf.meromorphicAt, horder]
  norm_num

/-- Paper: §15.2, p. 627. A finite preimage of the double root in the complex
parameter is `1/2 + πi/log 9`. -/
theorem curveZetaQuadraticArtin_zero_parameter :
    (9 : ℂ) ^ (-(1 / 2 + Real.pi * Complex.I / Real.log 9)) = -1 / 3 := by
  change (↑(9 : ℕ) : ℂ) ^ (-(1 / 2 + Real.pi * Complex.I / Real.log 9)) = -1 / 3
  rw [natCast_cpow_eq_exp 9 (by decide)]
  have hL : (Real.log 9 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  have hlog : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have harg : -((1 / 2 + Real.pi * Complex.I / Real.log 9) * (Real.log 9 : ℂ)) =
      -(Real.log 3 : ℂ) + -(Real.pi * Complex.I) := by
    rw [add_mul, div_mul_cancel₀ _ hL, hlog, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  change Complex.exp (-((1 / 2 + Real.pi * Complex.I / Real.log 9) *
    (Real.log 9 : ℂ))) = -1 / 3
  rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

end RiemannMasullo
