module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2

/-! # Evaluation at the zero finite adele on rational theta representatives -/

@[expose] public noncomputable section

namespace RiemannMasullo.RatThetaZeroSlice

open IsDedekindDomain NumberField Set
open scoped Classical NumberField.AdeleRing

set_option quotPrecheck false

local notation "A" => SAdeleRing ℚ ∅
local notation "E" => SchwartzBruhat (Multiplicative A)
local notation "B" => SchwartzBruhat (Multiplicative 𝔸[ℚ])
local notation "G" => exists_ratGaussian_sLocalAdelicTheta_ne_adelicTheta.choose
local notation "iG" => sAdeleSchwartzToGlobal ℚ ∅ G
local notation "pUnit(" p ")" => Units.mk0 ((p).val : ℚ) (Nat.cast_ne_zero.mpr (p).property.ne_zero)
local notation "diag(" p ")" => Units.map (algebraMap ℚ 𝔸[ℚ]).toMonoidHom (pUnit(p))
local notation "finitePart(" y ")" =>
  ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
    (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)).indicator (fun _ ↦ (1 : ℂ)) (y v)
local notation "Φ" => sLocalAdelicTheta ℚ ∅

private theorem gaussian_apply (x : A) :
    G (.ofAdd x) = (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) :=
  exists_ratGaussian_sLocalAdelicTheta_ne_adelicTheta.choose_spec.1 x

/-- Paper: Example 4.2.1.2, p. 157. Insertion multiplies the real Gaussian
by the product of the indicators of the finite integer rings. -/
theorem inserted_gaussian (x : 𝔸[ℚ]) :
    iG (.ofAdd x) = (Real.exp (-Real.pi * (ratRealPart x) ^ 2) : ℂ) * finitePart(x.2) := by
  rw [sAdeleSchwartzToGlobal_apply]
  have hg := gaussian_apply (adeleProjection ℚ ∅ x)
  change G (.ofAdd (adeleProjection ℚ ∅ x)) =
    (Real.exp (-Real.pi * ‖x.1 Rat.infinitePlace‖ ^ 2) : ℂ) at hg
  let e := InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
  have he : ‖ratRealPart x‖ = ‖x.1 Rat.infinitePlace‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace).norm_map_of_map_zero (map_zero e) _
  rw [← he, Real.norm_eq_abs, sq_abs] at hg
  rw [hg]
  by_cases hx : ∀ v : HeightOneSpectrum (𝓞 ℚ), x.2 v ∈ v.adicCompletionIntegers ℚ
  · have hp : finitePart(x.2) = 1 :=
      finprod_eq_one_of_forall_eq_one fun v ↦ indicator_of_mem (hx v) _
    rw [ite_eq_left (fun v _ ↦ hx v), hp, mul_one]
  · obtain ⟨v, hv⟩ := not_forall.mp hx
    have hp : finitePart(x.2) = 0 := by
      refine finprod_eq_zero _ v (indicator_of_notMem hv _) ?_
      exact Filter.eventually_cofinite.mp <|
        x.2.cofinite_mem_adicCompletionIntegers.mono fun w hw ↦ indicator_of_mem hw _
    rw [ite_eq_right (fun h ↦ hv (h v (Finset.notMem_empty v))), hp, mul_zero]

private theorem diagonalPrime_inv_val (p : Nat.Primes) :
    (diag(p))⁻¹.val = algebraMap ℚ 𝔸[ℚ] (pUnit(p))⁻¹.val := by
  rw [← map_inv]
  rfl

/-- Paper: Example 4.2.1.2, p. 157. In the orbit sum for the dilated
insertion the term at ξ is the original term at p⁻¹ξ. -/
theorem orbit_reindex (p : Nat.Primes) (ξ : ℚˣ) (a : (𝔸[ℚ])ˣ) :
    schwartzBruhatUnitTranslate (diag(p)) iG
        (.ofAdd (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * a.val)) =
      iG (.ofAdd (algebraMap ℚ 𝔸[ℚ] (↑((pUnit(p))⁻¹ * ξ) : ℚ) * a.val)) := by
  rw [schwartzBruhatUnitTranslate_apply]
  apply congrArg (fun z : 𝔸[ℚ] ↦ iG (.ofAdd z))
  rw [diagonalPrime_inv_val, Units.val_mul, map_mul, mul_assoc]

/-- Paper: Example 4.2.1.2, p. 157. The difference of the prime translate
of the inserted Gaussian and the insertion itself is in the global theta kernel. -/
theorem difference_mem_ker (p : Nat.Primes) :
    schwartzBruhatUnitTranslate (diag(p)) iG - iG ∈ (adelicThetaLinearMap ℚ).ker := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, adelicThetaLinearMap_apply, adelicThetaLinearMap_apply]
  ext a
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  rw [adelicTheta_mk, adelicTheta_mk]
  exact (tsum_congr fun ξ ↦ orbit_reindex p ξ a).trans
    ((Equiv.mulLeft (pUnit(p))⁻¹).tsum_eq fun ξ : ℚˣ ↦
      iG (.ofAdd (algebraMap ℚ 𝔸[ℚ] (ξ : ℚ) * a.val)))

/-- Paper: Example 4.2.1.2, p. 157. The inserted finite factor at the
zero finite adele is one. -/
theorem finitePart_zero : finitePart((0 : 𝔸ᶠ[ℚ])) = 1 := by
  exact finprod_eq_one_of_forall_eq_one fun v ↦
    indicator_of_mem ((v.adicCompletionIntegers ℚ).zero_mem) _

/-- Paper: Example 4.2.1.2, p. 157. The dilated finite factor also takes
value one at the zero finite adele. -/
theorem dilated_finitePart_zero (p : Nat.Primes) :
    finitePart((((diag(p))⁻¹.val.2 * (0 : 𝔸ᶠ[ℚ])) : 𝔸ᶠ[ℚ])) = 1 := by
  simpa only [mul_zero] using finitePart_zero

/-- Paper: Example 4.2.1.2, p. 157. Restriction of a global test to the
real line evaluates its finite variables at zero. -/
def zeroFiniteSlice (f : B) : E :=
  (sAdeleSchwartz_exists_zeroTailRestriction ℚ ∅ f).choose

private theorem adeleProjection_finite_zero (x : A) :
    adeleProjection ℚ ∅ ((x.1, 0) : 𝔸[ℚ]) = x :=
  Prod.ext rfl (Subsingleton.elim _ _)

/-- Paper: Example 4.2.1.2, p. 157. The slice at a real argument evaluates
the global test at that argument and the zero finite adele. -/
theorem zeroFiniteSlice_apply (f : B) (x : A) :
    zeroFiniteSlice f (.ofAdd x) = f (.ofAdd ((x.1, 0) : 𝔸[ℚ])) := by
  have htail : finiteAdeleTailProjection ℚ ∅ (0 : 𝔸ᶠ[ℚ]) = 0 := by
    apply RestrictedProduct.ext
    intro v
    rfl
  exact adeleProjection_finite_zero x ▸
    (sAdeleSchwartz_exists_zeroTailRestriction ℚ ∅ f).choose_spec (x.1, 0) htail

local notation "D(" p ")" => schwartzBruhatUnitTranslate (diag(p)) iG - iG
local notation "h(" p ")" => zeroFiniteSlice (D(p))

/-- Paper: Example 4.2.1.2, p. 157. Evaluation of the global difference at
finite zero gives g(x/p) − g(x) in the real variable. -/
theorem difference_slice (p : Nat.Primes) (x : A) :
    h(p) (.ofAdd x) =
      G (.ofAdd (algebraMap ℚ A (p.val : ℚ)⁻¹ * x)) - G (.ofAdd x) := by
  let z : 𝔸[ℚ] := (x.1, 0)
  have heval (y : 𝔸[ℚ]) (hy : y.2 = 0) :
      iG (.ofAdd y) = G (.ofAdd (adeleProjection ℚ ∅ y)) := by
    rw [sAdeleSchwartzToGlobal_apply, ite_eq_left]
    intro v _
    rw [hy]
    exact (v.adicCompletionIntegers ℚ).zero_mem
  have hzero : (((diag(p))⁻¹.val : 𝔸[ℚ]) * z).2 = 0 :=
    mul_zero _
  have hscalar : (adeleProjection ℚ ∅).comp (algebraMap ℚ 𝔸[ℚ]) = algebraMap ℚ A :=
    RingHom.ext_rat _ _
  have hproj : adeleProjection ℚ ∅ ((diag(p))⁻¹.val * z) =
      algebraMap ℚ A (p.val : ℚ)⁻¹ * x := by
    rw [diagonalPrime_inv_val, map_mul]
    exact congrArg₂ (· * ·)
      (DFunLike.congr_fun hscalar ((p.val : ℚ)⁻¹)) (adeleProjection_finite_zero x)
  rw [zeroFiniteSlice_apply]
  change schwartzBruhatUnitTranslate (diag(p)) iG (.ofAdd z) - iG (.ofAdd z) = _
  rw [schwartzBruhatUnitTranslate_apply, heval _ hzero, heval z rfl, hproj,
    adeleProjection_finite_zero x]

local notation "U" =>
  (Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ

private theorem sUnit_eq_one_or_neg_one (u : U) : u = 1 ∨ u = -1 := by
  let R := Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ
  have hR : R = ⊥ := by simp only [R, Finset.coe_empty, integer_empty]
  let e : R ≃+* ℤ := ((Subalgebra.equivOfEq R ⊥ hR).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ))).toRingEquiv.trans
      Rat.ringOfIntegersEquiv
  let m := Units.map e.toMonoidHom
  have hm : Function.Injective m := Units.map_injective e.injective
  rcases Int.units_eq_one_or (m u) with h | h
  · exact Or.inl (hm (h.trans (map_one m).symm))
  · exact Or.inr (hm (h.trans (Units.map_neg_one e).symm))

private theorem sUnitEmbedding_neg_one : sUnitEmbedding ℚ ∅ (-1 : U) = -1 := by
  apply Units.ext
  simp

/-- Paper: Example 4.2.1.2, p. 157. The local orbit consists of the two
rational S-units, represented by the signs. -/
theorem sUnits : Set.range (sUnitEmbedding ℚ ∅) = ({1, -1} : Set Aˣ) := by
  ext a
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases sUnit_eq_one_or_neg_one u with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr sUnitEmbedding_neg_one
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, sUnitEmbedding_neg_one⟩

/-- Paper: Example 4.2.1.2, p. 157. The difference on the real line is even. -/
theorem slice_even (p : Nat.Primes) (x : A) :
    h(p) (.ofAdd (-x)) = h(p) (.ofAdd x) := by
  have hg (y : A) : G (.ofAdd (-y)) = G (.ofAdd y) := by
    rw [gaussian_apply, gaussian_apply]
    change (Real.exp (-Real.pi * ‖-(y.1 Rat.infinitePlace)‖ ^ 2) : ℂ) = _
    rw [norm_neg]
  simp only [difference_slice, mul_neg, hg]

/-- Paper: Example 4.2.1.2, p. 157. The local theta value at one is the sum
of the two values at the signs. -/
theorem theta_at_one (p : Nat.Primes) :
    Φ (h(p)) 1 = h(p) (.ofAdd (1 : A)) + h(p) (.ofAdd (-1 : A)) := by
  let term (u : U) := h(p) (.ofAdd (sUnitEmbedding ℚ ∅ u).val)
  have hne : (1 : U) ≠ -1 := by
    intro h
    have hv : (1 : ℚ) = -1 := congrArg (fun u : U ↦ (u.val : ℚ)) h
    norm_num at hv
  rw [sLocalAdelicTheta_apply]
  simp only [mul_one]
  change (∑' u : U, term u) = _
  rw [tsum_eq_sum (s := {1, -1}), Finset.sum_pair hne]
  · simp only [term, map_one, sUnitEmbedding_neg_one, Units.val_neg, Units.val_one]
  · intro u hu
    exact (hu (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      sUnit_eq_one_or_neg_one u)).elim

/-- Paper: Example 4.2.1.2, p. 157. The two terms sum to twice the
difference of the Gaussian values exp(−π/p²) and exp(−π). -/
theorem theta_at_one_value (p : Nat.Primes) :
    Φ (h(p)) 1 = (2 * (Real.exp (-Real.pi / (p.val : ℝ) ^ 2) - Real.exp (-Real.pi)) : ℝ) := by
  have gaussian_at_rational (q : ℚ) :
      G (.ofAdd (algebraMap ℚ A q)) = (Real.exp (-Real.pi * (q : ℝ) ^ 2) : ℂ) := by
    rw [exists_ratGaussian_sLocalAdelicTheta_ne_adelicTheta.choose_spec.1]
    change (Real.exp (-Real.pi * ‖algebraMap ℚ Rat.infinitePlace.Completion q‖ ^ 2) : ℂ) = _
    rw [eq_ratCast (algebraMap ℚ Rat.infinitePlace.Completion),
      InfinitePlace.Completion.Rat.norm_infinitePlace_completion, Rat.cast_abs, sq_abs]
  have gaussian_at_one : G (.ofAdd (1 : A)) = (Real.exp (-Real.pi) : ℂ) := by
    simpa only [map_one, Rat.cast_one, one_pow, mul_one] using gaussian_at_rational 1
  rw [theta_at_one, slice_even p (1 : A), difference_slice, mul_one, gaussian_at_rational,
    gaussian_at_one]
  simp only [Rat.cast_inv, Rat.cast_natCast, inv_pow, div_eq_mul_inv, two_mul,
    Complex.ofReal_add, Complex.ofReal_sub]

/-- Paper: Example 4.2.1.2, p. 157. The local theta value at one is nonzero. -/
theorem theta_at_one_ne_zero (p : Nat.Primes) : Φ (h(p)) 1 ≠ 0 := by
  have hp : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp_sq : 1 < (p.val : ℝ) ^ 2 := one_lt_pow₀ hp two_ne_zero
  have harg : -Real.pi < -Real.pi / (p.val : ℝ) ^ 2 := by
    apply (lt_div_iff₀ (zero_lt_one.trans hp_sq)).2
    simpa only [mul_one] using mul_lt_mul_of_neg_left hp_sq (neg_lt_zero.mpr Real.pi_pos)
  rw [theta_at_one_value]
  exact Complex.ofReal_ne_zero.mpr (mul_pos two_pos (sub_pos.mpr (Real.exp_lt_exp.mpr harg))).ne'

/-- Paper: Example 4.2.1.2, p. 157. The difference and zero represent the
zero global class, and their finite-zero evaluations give distinct local classes. -/
theorem classes_of_representatives (p : Nat.Primes) :
    (Submodule.Quotient.mk (D(p)) : GlobalAdelicThetaSpace ℚ) = 0 ∧
      (Submodule.Quotient.mk (h(p)) : SLocalAdelicThetaSpace ℚ ∅) ≠
        Submodule.Quotient.mk (zeroFiniteSlice 0) := by
  refine ⟨(Submodule.Quotient.mk_eq_zero _).mpr (difference_mem_ker p), ?_⟩
  have hzero : zeroFiniteSlice (0 : B) = (0 : E) := by
    apply SchwartzBruhat.ext
    intro x
    change zeroFiniteSlice (0 : B) (.ofAdd x.toAdd) = _
    rw [zeroFiniteSlice_apply]
    rfl
  rw [hzero, Submodule.Quotient.mk_zero]
  intro heq
  have hker : h(p) ∈ (Φ).ker := (Submodule.Quotient.mk_eq_zero (Φ).ker).mp heq
  exact theta_at_one_ne_zero p (DFunLike.congr_fun (LinearMap.mem_ker.mp hker) (1 : Aˣ))

/-- Paper: Example 4.2.1.2, p. 157. Finite-zero evaluation cannot induce
a map from global theta classes to real-place theta classes. -/
theorem zeroFiniteSlice_does_not_descend :
    ¬ ∃ R : GlobalAdelicThetaSpace ℚ → SLocalAdelicThetaSpace ℚ ∅,
      ∀ f : B, R (Submodule.Quotient.mk f) = Submodule.Quotient.mk (zeroFiniteSlice f) := by
  rintro ⟨R, hR⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨hglobal, hlocal⟩ := classes_of_representatives p
  apply hlocal
  calc
    (Submodule.Quotient.mk (h(p)) : SLocalAdelicThetaSpace ℚ ∅) =
        R (Submodule.Quotient.mk (D(p))) := (hR (D(p))).symm
    _ = R (Submodule.Quotient.mk (0 : B)) := by rw [hglobal, Submodule.Quotient.mk_zero]
    _ = Submodule.Quotient.mk (zeroFiniteSlice 0) := hR 0

end RiemannMasullo.RatThetaZeroSlice
