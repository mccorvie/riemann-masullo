module

public import RiemannMasullo.Ch02_AdelicTheta.Sec2b
public import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Integer lattice shells and a rational tensor with vanishing polar values -/

@[expose] public noncomputable section

open Asymptotics Filter MeasureTheory NumberField Set
open scoped Classical NNReal NumberField.AdeleRing Pointwise Topology

namespace RiemannMasullo

section Shells

variable {N : ℕ}

local notation "realVec" => fun z i ↦ ((z i : ℤ) : ℝ)

/-- Paper: Example 2.2.1.3, p. 35. The shell indices are the integer vectors
whose images in real coordinate space belong to the half-open sup-norm shell. -/
def integerSupNormShell (N m : ℕ) : Set (Fin N → ℤ) :=
  realVec ⁻¹' euclideanSupNormShell N m

/-- Paper: Example 2.2.1.3, p. 35. On the integer shell every absolute coordinate
is at most the radius and at least one attains it. -/
theorem mem_integerSupNormShell (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m) (z : Fin N → ℤ) :
    z ∈ integerSupNormShell N m ↔ (∃ i, |z i| = (m : ℤ)) ∧ ∀ i, |z i| ≤ (m : ℤ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  change ((m : ℝ) ≤ ‖(realVec z : Fin N → ℝ)‖ ∧
    ‖(realVec z : Fin N → ℝ)‖ < (m : ℝ) + 1) ↔ _
  rw [← not_lt, pi_norm_lt_iff hm', pi_norm_lt_iff (by positivity : 0 < (m : ℝ) + 1)]
  simp only [Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_succ, not_forall, not_lt]
  norm_cast
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨⟨i, by have := h i; omega⟩, fun j ↦ by have := h j; omega⟩
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨⟨i, hi.ge⟩, fun j ↦ by have := h j; omega⟩

/-- The integer cube of radius `r` is a product of finite intervals. -/
private theorem integerCube_card (N r : ℕ) :
    let S : Set (Fin N → ℤ) := {z | ∀ i, |z i| ≤ (r : ℤ)}
    S.Finite ∧ S.ncard = (2 * r + 1) ^ N := by
  let B := Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(r : ℤ)) (r : ℤ))
  have hB : (B : Set (Fin N → ℤ)) = {z | ∀ i, |z i| ≤ (r : ℤ)} := by
    ext z
    simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq, abs_le]
  have hcard : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  exact ⟨hB ▸ B.finite_toSet, by
    rw [← hB, Set.ncard_coe_finset]
    dsimp only [B]
    rw [Fintype.card_piFinset_const, hcard]⟩

/-- An integer shell is the outer cube with the preceding cube removed. -/
private theorem integerSupNormShell_eq_sdiff (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    integerSupNormShell N m =
      {z | ∀ i, |z i| ≤ (m : ℤ)} \ {z | ∀ i, |z i| ≤ ((m - 1 : ℕ) : ℤ)} := by
  ext z
  rw [mem_integerSupNormShell hN hm]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_le]
  constructor
  · rintro ⟨⟨i, hi⟩, hz⟩
    exact ⟨hz, i, by omega⟩
  · rintro ⟨hz, i, hi⟩
    exact ⟨⟨i, by have := hz i; omega⟩, hz⟩

/-- Paper: Example 2.2.1.3, p. 35. Subtracting the two cube counts gives the
exact cardinality of the integer shell. -/
theorem integerSupNormShell_card (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    (integerSupNormShell N m).ncard = (2 * m + 1) ^ N - (2 * m - 1) ^ N := by
  have hsub : {z : Fin N → ℤ | ∀ i, |z i| ≤ ((m - 1 : ℕ) : ℤ)} ⊆
      {z | ∀ i, |z i| ≤ (m : ℤ)} := fun z hz i ↦ (hz i).trans (by omega)
  rw [integerSupNormShell_eq_sdiff hN hm, Set.ncard_sdiff' hsub (integerCube_card N m).1,
    (integerCube_card N m).2, (integerCube_card N (m - 1)).2]
  congr 2
  omega

/-- Paper: Example 2.2.1.3, p. 35. Every positive integer shell in dimension one has two points. -/
theorem integerSupNormShell_card_one {m : ℕ} (hm : 1 ≤ m) :
    (integerSupNormShell 1 m).ncard = 2 := by
  rw [integerSupNormShell_card (N := 1) le_rfl hm, pow_one, pow_one]
  omega

/-- The coefficients in the binomial expansion of the linear cube factor. -/
private theorem coeff_two_X_add_C_pow (a : ℤ) (n k : ℕ) :
    ((2 * Polynomial.X + Polynomial.C a) ^ n).coeff k =
      (2 : ℤ) ^ k * a ^ (n - k) * (n.choose k : ℤ) := by
  rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, add_pow,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single k, Polynomial.coeff_X_pow_self, mul_one]
  · intro i _ hi
    simp [Polynomial.coeff_X_pow, hi.symm]
  · intro hk
    have hnk : n < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt hnk]

/-- The top powers cancel in the cube difference, and the next coefficient is positive. -/
private theorem integerShellPolynomial_lead (hN : 1 ≤ N) :
    let p : Polynomial ℤ := (2 * Polynomial.X + 1) ^ N - (2 * Polynomial.X - 1) ^ N
    p.natDegree = N - 1 ∧ p.leadingCoeff = (N : ℤ) * 2 ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let p : Polynomial ℤ := (2 * Polynomial.X + 1) ^ (n + 1) - (2 * Polynomial.X - 1) ^ (n + 1)
  have hc (k : ℕ) :
      p.coeff k = (2 : ℤ) ^ k * (1 ^ (n + 1 - k) - (-1) ^ (n + 1 - k)) *
        ((n + 1).choose k : ℤ) := by
    dsimp only [p]
    rw [show (1 : Polynomial ℤ) = Polynomial.C 1 from rfl, sub_eq_add_neg (2 * Polynomial.X),
      ← map_neg, Polynomial.coeff_sub, coeff_two_X_add_C_pow, coeff_two_X_add_C_pow]
    ring
  have hd : p.natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hc]
    by_cases he : k = n + 1
    · simp [he]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
      simp
  have hlead : p.coeff n = ((n + 1 : ℕ) : ℤ) * 2 ^ (n + 1) := by
    rw [hc, show n + 1 - n = 1 by omega, Nat.choose_succ_self_right, pow_succ]
    norm_num
    ring
  have hdegree : p.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (hlead ▸ by positivity)
  change p.natDegree = n ∧ p.leadingCoeff = _
  exact ⟨hdegree, by rw [Polynomial.leadingCoeff, hdegree, hlead]⟩

/-- Paper: Example 2.2.1.3, p. 35. In dimension at least two the cube-difference
polynomial giving the shell count has degree one less than the dimension. -/
theorem integerSupNormShell_polynomial_degree (hN : 2 ≤ N) :
    ((2 * Polynomial.X + 1) ^ N - (2 * Polynomial.X - 1) ^ N : Polynomial ℤ).natDegree =
      N - 1 := by
  exact (integerShellPolynomial_lead (by omega : 1 ≤ N)).1

/-- The shell count has the same leading term as its cube-difference polynomial. -/
private theorem integerSupNormShell_card_asymptotic (hN : 1 ≤ N) :
    (fun m : ℕ ↦ ((integerSupNormShell N m).ncard : ℝ)) ~[atTop]
      (fun m : ℕ ↦ (N : ℝ) * 2 ^ N * (m : ℝ) ^ (N - 1)) := by
  let p : Polynomial ℤ := (2 * Polynomial.X + 1) ^ N - (2 * Polynomial.X - 1) ^ N
  let q := p.map (Int.castRingHom ℝ)
  have hcast : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  obtain ⟨hd, hl⟩ := integerShellPolynomial_lead hN
  have hqd : q.natDegree = N - 1 :=
    (Polynomial.natDegree_map_eq_of_injective hcast p).trans hd
  have hql : q.leadingCoeff = (N : ℝ) * 2 ^ N := by
    rw [Polynomial.leadingCoeff_map_of_injective hcast p, show p.leadingCoeff = _ from hl]
    simp
  have h := q.isEquivalent_atTop_lead.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)
  rw [hqd, hql] at h
  refine h.congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 1 ≤ 2 * m := by omega
  have hpow : (2 * m - 1) ^ N ≤ (2 * m + 1) ^ N :=
    Nat.pow_le_pow_left (by omega) _
  change q.eval (m : ℝ) = _
  rw [integerSupNormShell_card hN hm, Nat.cast_sub hpow]
  simp [q, p, Nat.cast_sub hm']

/-- Paper: Example 2.2.1.3, p. 35. The shell count admits no power bound of
order strictly smaller than `N - 1`. -/
theorem integerSupNormShell_exponent_sharp (hN : 1 ≤ N) (a : ℝ) (ha : a < (N : ℝ) - 1) :
    ¬ (fun m : ℕ ↦ ((integerSupNormShell N m).ncard : ℝ)) =O[atTop] (fun m ↦ (m : ℝ) ^ a) := by
  intro h
  have hd : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  have ha' : 0 < ((N - 1 : ℕ) : ℝ) - a := by linarith
  have hevent : ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun m hm ↦ by exact_mod_cast hm
  have hsmall : (fun m : ℕ ↦ (m : ℝ) ^ a) =o[atTop] (fun m ↦ (m : ℝ) ^ (N - 1)) := by
    refine isLittleO_of_tendsto' (hevent.mono fun m hm hz ↦ (pow_ne_zero _ hm.ne' hz).elim) ?_
    refine ((tendsto_rpow_neg_atTop ha').comp
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)).congr' ?_
    filter_upwards [hevent] with m hm
    change (m : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) - a)) = (m : ℝ) ^ a / (m : ℝ) ^ (N - 1)
    rw [neg_sub, Real.rpow_sub hm, Real.rpow_natCast]
  have hc : (N : ℝ) * 2 ^ N ≠ 0 := by positivity
  exact (hsmall.const_mul_right hc).not_isBigO
    (hevent.frequently.mono fun m hm ↦ (Real.rpow_pos_of_pos hm a).ne')
    ((integerSupNormShell_card_asymptotic hN).symm.trans_isBigO h)

variable (K : Set (Fin N → ℝ))

local notation "retained" => fun m ↦ integerSupNormShell N m \ (realVec ⁻¹' (-K))

/-- On a positive integer shell the supremum norm equals its index. -/
private theorem integerSupNormShell_norm (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m)
    {z : Fin N → ℤ} (hz : z ∈ integerSupNormShell N m) :
    ‖(realVec z : Fin N → ℝ)‖ = (m : ℝ) := by
  obtain ⟨⟨i, hi⟩, hle⟩ := (mem_integerSupNormShell hN hm z).mp hz
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)]
    intro j
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast hle j
  · have hi' : ‖(realVec z : Fin N → ℝ) i‖ = (m : ℝ) := by
      rw [Real.norm_eq_abs, ← Int.cast_abs, hi, Int.cast_natCast]
    exact hi' ▸ norm_le_pi_norm (realVec z : Fin N → ℝ) i

/-- Paper: Example 2.2.1.3, p. 35. At shift zero every retained shell point
contributes the same inverse power of the radius. -/
theorem integerSupNormShell_contribution (hN : 1 ≤ N) (hK : IsCompact K) (h0 : 0 ∈ K)
    {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) (_hσ : 0 < σ) :
    HasSum (fun z : retained m ↦ ‖(realVec z.val : Fin N → ℝ)‖ ^ (-σ))
      ((m : ℝ) ^ (-σ) * ((retained m).ncard : ℝ)) := by
  have hfinite : (retained m).Finite := by
    refine (integerCube_card N m).1.subset fun z hz ↦ ?_
    exact ((mem_integerSupNormShell hN hm z).mp hz.1).2
  let := hfinite.fintype
  simp_rw [fun z : retained m ↦ integerSupNormShell_norm hN hm z.property.1]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, mul_comm] using
    (hasSum_fintype (fun _ : retained m ↦ (m : ℝ) ^ (-σ)))

/-- Paper: Example 2.2.1.3, p. 35. At the dimension exponent the retained
shell contribution is asymptotic to `N * 2 ^ N / m`. -/
theorem integerSupNormShell_boundary_asymptotic (hN : 1 ≤ N) (hK : IsCompact K) (h0 : 0 ∈ K) :
    (fun m : ℕ ↦ ∑' z : retained m, ‖(realVec z.val : Fin N → ℝ)‖ ^ (-(N : ℝ))) ~[atTop]
      (fun m ↦ (N : ℝ) * 2 ^ N / (m : ℝ)) := by
  obtain ⟨B, hB⟩ := hK.neg.exists_bound_of_continuousOn continuous_norm.continuousOn
  have hlarge : ∀ᶠ m : ℕ in atTop, B < (m : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually
      (eventually_gt_atTop B)
  have h := (IsEquivalent.refl :
      (fun m : ℕ ↦ (m : ℝ) ^ (-(N : ℝ))) ~[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(N : ℝ)))).mul
    (integerSupNormShell_card_asymptotic hN)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1, hlarge] with m hm hBm
    have hr : retained m = integerSupNormShell N m := by
      refine Set.Subset.antisymm Set.sdiff_subset (fun z hz ↦ ⟨hz, fun hzK ↦ ?_⟩)
      change (realVec z : Fin N → ℝ) ∈ -K at hzK
      have hb := hB (realVec z : Fin N → ℝ) hzK
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), integerSupNormShell_norm hN hm hz] at hb
      exact hBm.not_ge hb
    symm
    rw [(integerSupNormShell_contribution K hN hK h0 hm (N : ℝ) (by positivity)).tsum_eq, hr, Pi.mul_apply]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    change (m : ℝ) ^ (-(N : ℝ)) * ((N : ℝ) * 2 ^ N * (m : ℝ) ^ (N - 1)) = _
    rw [mul_left_comm, ← Real.rpow_natCast (m : ℝ) (N - 1), ← Real.rpow_add hm',
      show -(N : ℝ) + ((N - 1 : ℕ) : ℝ) = -1 by rw [Nat.cast_sub hN, Nat.cast_one]; ring,
      Real.rpow_neg_one, div_eq_mul_inv]

/-- Paper: Example 2.2.1.3, p. 35. The inverse-power series outside the negative
compact set diverges at shift zero and exponent equal to the dimension. -/
theorem integerLattice_boundary_not_summable (hN : 1 ≤ N) (hK : IsCompact K) (h0 : 0 ∈ K) :
    ¬ Summable (fun z : {z : Fin N → ℤ // realVec z ∉ -K} ↦
      ‖(realVec z.val : Fin N → ℝ)‖ ^ (-(N : ℝ))) := by
  intro hs
  let inclusion : (Σ m : ℕ, ↥(retained m)) → {z : Fin N → ℤ // realVec z ∉ -K} :=
    fun p ↦ ⟨p.2.val, p.2.property.2⟩
  have hradius (m : ℕ) (z : retained m) : ⌊‖(realVec z.val : Fin N → ℝ)‖⌋₊ = m :=
    (Nat.floor_eq_iff (norm_nonneg _)).mpr z.property.1
  have hinj : Function.Injective inclusion := by
    rintro ⟨m, z⟩ ⟨n, w⟩ h
    have he : z.val = w.val := congrArg Subtype.val h
    have hfloors := congrArg (fun z : Fin N → ℤ ↦ ⌊‖(realVec z : Fin N → ℝ)‖⌋₊) he
    have hmn : m = n := (hradius m z).symm.trans (hfloors.trans (hradius n w))
    subst n
    exact congrArg (Sigma.mk m) (Subtype.ext he)
  let term (p : Σ m : ℕ, ↥(retained m)) := ‖(realVec p.2.val : Fin N → ℝ)‖ ^ (-(N : ℝ))
  have hcomp := hs.comp_injective hinj
  have hgroup : Summable term := hcomp.congr (fun _ ↦ rfl)
  have hnonneg (p : Σ m : ℕ, ↥(retained m)) : 0 ≤ term p := Real.rpow_nonneg (norm_nonneg _) _
  have hshell := ((summable_sigma_of_nonneg hnonneg).mp hgroup).2
  have hharmonic := (integerSupNormShell_boundary_asymptotic K hN hK h0).summable_iff_nat.mp hshell
  have hc : (N : ℝ) * 2 ^ N ≠ 0 := by positivity
  refine Real.not_summable_one_div_natCast
    ((summable_mul_left_iff (f := fun m : ℕ ↦ 1 / (m : ℝ)) hc).mp ?_)
  simpa only [mul_one_div] using hharmonic

end Shells

section Gaussians

local notation "RatTest" => SchwartzBruhat (Multiplicative 𝔸[ℚ])
local notation "zeroAdele" => Multiplicative.ofAdd (0 : 𝔸[ℚ])
local notation "integralSet" => (integralAdelesOutside ℚ ∅ : Set 𝔸[ℚ])

/-- Paper: Example 2.2.5.5, p. 61. The real factor combines Gaussians of parameters
π, 4π and 16π with coefficients 1, −3 and 2. -/
def ratThreeGaussianReal : SchwartzMap ℝ ℝ :=
  SchwartzMap.gaussian Real.pi Real.pi_pos -
    3 • SchwartzMap.gaussian (4 * Real.pi) (mul_pos Nat.ofNat_pos Real.pi_pos) +
    2 • SchwartzMap.gaussian (16 * Real.pi) (mul_pos Nat.ofNat_pos Real.pi_pos)

/-- Paper: Example 2.2.5.5, p. 61. Evaluation of the real Schwartz factor gives
the three exponentials of the example. -/
theorem ratThreeGaussianReal_apply (x : ℝ) :
    ratThreeGaussianReal x = Real.exp (-Real.pi * x ^ 2) -
      3 * Real.exp (-4 * Real.pi * x ^ 2) + 2 * Real.exp (-16 * Real.pi * x ^ 2) := by
  rw [ratThreeGaussianReal, add_apply, sub_apply, smul_apply, smul_apply,
    SchwartzMap.gaussian_apply, SchwartzMap.gaussian_apply, SchwartzMap.gaussian_apply,
    Real.norm_eq_abs, sq_abs]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, neg_mul]

local notation "tensorValue" => Set.indicator integralSet (fun a ↦ (ratThreeGaussianReal (ratRealPart a) : ℂ))

open IsDedekindDomain Topology in
open scoped IsDedekindDomain.FiniteAdeleRing RestrictedProduct TensorProduct in
/-- Paper: Example 2.2.5.5, p. 61. Multiplying the real Gaussian combination
by the finite integrality indicator gives an adelic Schwartz–Bruhat function. -/
theorem ratThreeGaussian_mem :
    (fun x : Multiplicative 𝔸[ℚ] ↦ tensorValue x.toAdd) ∈
      schwartzBruhatSubmodule (Multiplicative 𝔸[ℚ]) := by
  let V := IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)
  let O (v : V) := (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))
  let B : Set (FiniteAdeleRing (𝓞 ℚ) ℚ) := {y | ∀ v : V, y v ∈ O v}
  let j := RestrictedProduct.structureMap (fun v : V ↦ v.adicCompletion ℚ) O cofinite
  have hj : IsOpenEmbedding j :=
    RestrictedProduct.isOpenEmbedding_structureMap (fun v : V ↦
      Valued.isOpen_valuationSubring (v.adicCompletion ℚ))
  have hB : Set.range j = B := RestrictedProduct.range_structureMap _ _
  have (v : V) : CompactSpace (O v) := compactSpace_adicCompletionIntegers v
  have hc : IsCompact B := hB ▸ isCompact_range hj.continuous
  let : T2Space (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
    inferInstanceAs (T2Space (Πʳ v : V, [v.adicCompletion ℚ, O v]))
  let χ := B.indicator (fun _ ↦ (1 : ℂ))
  have hcl : IsClopen B := ⟨hc.isClosed, hB ▸ hj.isOpen_range⟩
  have hl : IsLocallyConstant χ :=
    ((LocallyConstant.const _ (1 : ℂ)).indicator hcl).isLocallyConstant
  have hs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset
  obtain ⟨b, hb⟩ := (mem_ratFiniteAdeleSchwartz_iff χ).mpr ⟨hl, hs⟩
  obtain ⟨e, he⟩ := ratAdeleSchwartz_inductiveTensor_equiv
  let a := ratThreeGaussianReal.postcompCLM Complex.ofRealCLM
  let f : RatTest := e (a ⊗ₜ[ℂ] b)
  have hval (x : 𝔸[ℚ]) : f (Multiplicative.ofAdd x) = tensorValue x := by
    change e (a ⊗ₜ[ℂ] b) (Multiplicative.ofAdd x) = _
    rw [he, hb]
    change (ratThreeGaussianReal (ratRealPart x) : ℂ) * χ x.2 = _
    have hi : x ∈ integralSet ↔ x.2 ∈ B := mem_ratIntegralAdeles x
    rw [show χ x.2 = if x.2 ∈ B then 1 else 0 from Set.indicator_apply _ _ _,
      Set.indicator_apply, hi]
    split_ifs <;> simp only [mul_one, mul_zero]
  have hmem : (f : Multiplicative 𝔸[ℚ] → ℂ) ∈ schwartzBruhatSubmodule (Multiplicative 𝔸[ℚ]) := by
    simpa only [SchwartzBruhat.coe_toSubmodule] using (SchwartzBruhat.toSubmodule _ f).property
  exact (funext fun x : Multiplicative 𝔸[ℚ] ↦ hval x.toAdd) ▸ hmem

/-- Paper: Example 2.2.5.5, p. 61. The rational tensor uses the three Gaussians
at infinity and the integer ring indicator at each prime. -/
def ratThreeGaussian : RatTest := ⟨fun x ↦ tensorValue x.toAdd, ratThreeGaussian_mem⟩

/-- Paper: Example 2.2.5.5, p. 61. At an adele integral at all primes the
tensor evaluates to the real factor. It vanishes elsewhere. -/
theorem ratThreeGaussian_apply (x : 𝔸[ℚ]) :
    ratThreeGaussian (Multiplicative.ofAdd x) = tensorValue x := by
  rfl

/-- Paper: Example 2.2.5.5, p. 61. Evaluation at zero gives the cancellation
`1 - 3 + 2 = 0`. -/
theorem ratThreeGaussian_zero :
    ratThreeGaussian zeroAdele = 1 - 3 + 2 ∧ ratThreeGaussian zeroAdele = 0 := by
  have hzero : ratRealPart (0 : 𝔸[ℚ]) = 0 :=
    map_zero (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
  rw [ratThreeGaussian_apply, Set.indicator_of_mem (integralAdelesOutside ℚ ∅).zero_mem,
    hzero, ratThreeGaussianReal_apply]
  norm_num

/-- Paper: Example 2.2.5.5, p. 61. The p-adic integer ring has mass one
for the local additive Tamagawa measure. -/
theorem ratThreeGaussian_padic_mass (p : ℕ) [Fact p.Prime] :
    padicTamagawaMeasure p (PadicInt.subring p : Set ℚ_[p]) = 1 := by
  have hset : (PadicInt.subring p : Set ℚ_[p]) = Metric.closedBall 0 1 := by
    ext x
    simp only [SetLike.mem_coe, PadicInt.mem_subring_iff, Metric.mem_closedBall, dist_zero_right]
  rw [hset, padicTamagawaMeasure]
  exact (padicTamagawaMeasure_existsUnique p).exists.choose_spec.2.2

/-- Paper: Example 2.2.5.5, p. 61. The real Gaussian scaled by `a > 0`
has Lebesgue integral `1 / a`. -/
theorem ratThreeGaussian_scaled_integral (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, Real.exp (-Real.pi * a ^ 2 * x ^ 2)) = 1 / a := by
  have hunit : (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2)) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  calc
    (∫ x : ℝ, Real.exp (-Real.pi * a ^ 2 * x ^ 2)) =
        ∫ x : ℝ, Real.exp (-Real.pi * (a * x) ^ 2) := by
      congr 1
      funext x
      congr 1
      ring
    _ = 1 / a := by
      rw [Measure.integral_comp_mul_left (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2)),
        hunit, abs_of_pos (inv_pos.mpr ha), smul_eq_mul, mul_one, one_div]

/-- Lebesgue integration of the real factor gives the three scaled Gaussian integrals. -/
private theorem ratThreeGaussianReal_integral :
    (∫ x : ℝ, ratThreeGaussianReal x) = 1 - 3 / 2 + 2 / 4 := by
  let I : SchwartzMap ℝ ℝ →L[ℝ] ℝ := SchwartzMap.integralCLM ℝ volume
  have hscale (a : ℝ) (ha : 0 < a) {b : ℝ} {hb : 0 < b}
      (hab : b = Real.pi * a ^ 2) : I (SchwartzMap.gaussian b hb) = 1 / a := by
    change (∫ x : ℝ, SchwartzMap.gaussian b hb x) = _
    calc
      _ = ∫ x : ℝ, Real.exp (-Real.pi * a ^ 2 * x ^ 2) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          rw [SchwartzMap.gaussian_apply, Real.norm_eq_abs, sq_abs, hab]
          simp only [neg_mul])
      _ = _ := ratThreeGaussian_scaled_integral a ha
  change I ratThreeGaussianReal = _
  rw [ratThreeGaussianReal, map_add, map_sub, map_nsmul, map_nsmul,
    hscale 1 one_pos (b := Real.pi) (by ring),
    hscale 2 (by norm_num) (b := 4 * Real.pi) (by ring),
    hscale 4 (by norm_num) (b := 16 * Real.pi) (by ring)]
  norm_num [nsmul_eq_mul]

open IsDedekindDomain InfinitePlace.Completion in
/-- On the integral finite cylinder the real coordinate has Lebesgue pushforward. -/
private theorem ratThreeGaussian_realPart_measurePreserving :
    @MeasurePreserving 𝔸[ℚ] ℝ (borel 𝔸[ℚ]) _ ratRealPart
      ((additiveTamagawaMeasure ℚ).restrict integralSet) volume := by
  let : MeasurableSpace 𝔸[ℚ] := borel _
  let : BorelSpace 𝔸[ℚ] := ⟨rfl⟩
  let t : InfiniteAdeleRing ℚ → ℝ := fun a ↦
    extensionEmbeddingOfIsReal Rat.isReal_infinitePlace (a Rat.infinitePlace)
  have ht : Continuous t :=
    (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous.comp (continuous_apply _)
  let (v : InfinitePlace ℚ) : MeasurableSpace v.Completion := borel _
  let : MeasurableSpace (InfiniteAdeleRing ℚ) :=
    inferInstanceAs (MeasurableSpace ((v : InfinitePlace ℚ) → v.Completion))
  let μ := infiniteLocalAdditiveTamagawaMeasure ℚ
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let (v : InfinitePlace ℚ) : BorelSpace v.Completion := ⟨rfl⟩
  let (v : InfinitePlace ℚ) : SecondCountableTopology v.Completion :=
    (isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let : BorelSpace (InfiniteAdeleRing ℚ) :=
    inferInstanceAs (BorelSpace ((v : InfinitePlace ℚ) → v.Completion))
  let e := (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (μ Rat.infinitePlace) volume := by
    refine ⟨e.measurable, ?_⟩
    change (infiniteLocalAdditiveTamagawaMeasure ℚ Rat.infinitePlace).map e = _
    rw [infiniteLocalAdditiveTamagawaMeasure, dite_eq_left Rat.isReal_infinitePlace]
    change (Measure.map e.symm volume).map e = _
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hπ : MeasurePreserving t (Measure.pi μ) volume :=
    he.comp (measurePreserving_piUnique μ)
  have hm : Measurable ratRealPart :=
    Continuous.measurable (α := 𝔸[ℚ]) (ht.comp continuous_fst)
  refine ⟨hm, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  have hset : ratRealPart ⁻¹' B ∩ integralSet =
      {a : 𝔸[ℚ] | a.1 ∈ t ⁻¹' B ∧
        (∀ v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
          a.2 v.val ∈ (Set.univ : Set (v.val.adicCompletion ℚ))) ∧ a ∈ integralAdelesOutside ℚ ∅} := by
    ext a
    simp [t, ratRealPart]
  rw [hset]
  have hrect := additiveTamagawaMeasure_restrictedProduct ℚ ∅ _ (ht.measurable hB) _
    (fun _ ↦ MeasurableSet.univ)
  refine hrect.trans ?_
  let mass (v : HeightOneSpectrum (𝓞 ℚ)) :=
    finiteLocalAdditiveTamagawaMeasure ℚ v (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))
  simp_rw [← finiteLocalAdditiveTamagawaMeasure_integers ℚ]
  rw [finprod_subtype_eq_finprod_cond (f := mass)
    (fun v ↦ v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))))]
  simpa [mass, finiteLocalAdditiveTamagawaMeasure_integers, finiteLocalTamagawaMass_finprod] using
    hπ.measure_preimage hB.nullMeasurableSet

/-- Paper: Example 2.2.5.5, p. 61. The self-dual transform at zero gives
the cancellation `1 - 3 / 2 + 2 / 4 = 0`. -/
theorem ratThreeGaussian_fourier_zero :
    adeleSchwartzFourier ratThreeGaussian zeroAdele = 1 - 3 / 2 + 2 / 4 ∧
    adeleSchwartzFourier ratThreeGaussian zeroAdele = 0 := by
  let : MeasurableSpace 𝔸[ℚ] := borel _
  let : BorelSpace 𝔸[ℚ] := ⟨rfl⟩
  let g : ℝ → ℂ := fun x ↦ (ratThreeGaussianReal x : ℂ)
  have hg : AEStronglyMeasurable g volume :=
    (Complex.continuous_ofReal.comp ratThreeGaussianReal.continuous).aestronglyMeasurable
  have hmp := ratThreeGaussian_realPart_measurePreserving
  have hmap := integral_map hmp.measurable.aemeasurable (f := g) (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at hmap
  have hv : adeleSchwartzFourier ratThreeGaussian zeroAdele = (∫ x : ℝ, g x) := by
    rw [(adeleSchwartzFourier_apply_zero ratThreeGaussian).2]
    simp_rw [ratThreeGaussian_apply]
    rw [integral_indicator (isOpen_integralAdelesOutside ℚ ∅).measurableSet]
    exact hmap.symm
  have hgIntegral : (∫ x : ℝ, g x) = Complex.ofReal (∫ x : ℝ, ratThreeGaussianReal x) :=
    Complex.ofRealCLM.integral_comp_comm ratThreeGaussianReal.integrable
  rw [hv, hgIntegral, ratThreeGaussianReal_integral]
  norm_num

set_option quotPrecheck false in
local notation "τ" => (⟨ratIdeleNormSection, ratIdeleNormSection_continuous⟩ :
  ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ)

/-- Paper: Example 2.2.5.5, p. 61. For the section supported at the real
place, the norm derivative replaces the real factor by `x h'(x)`. -/
theorem ratThreeGaussian_directionalDeriv (x : 𝔸[ℚ]) :
    adeleDirectionalDeriv τ ratThreeGaussian (Multiplicative.ofAdd x) =
      (integralSet).indicator (fun a ↦
        ((ratRealPart a * deriv (⇑ratThreeGaussianReal) (ratRealPart a) : ℝ) : ℂ)) x := by
  let E (s : ℝ) : ℝ≥0ˣ := (Nonneg.unitsHomeomorphPos ℝ).symm (Real.expOrderIso s)
  let orbit (s : ℝ) := (τ (E s)).val * x
  change deriv (fun s : ℝ ↦ ratThreeGaussian (Multiplicative.ofAdd (orbit s))) 0 = _
  have hfinite (s : ℝ) : (orbit s).2 = x.2 := by
    change (τ (E s)).val.2 * x.2 = x.2
    rw [adeleOneParameter_finite_eq_one τ (E s), one_mul]
  have hmem (s : ℝ) : orbit s ∈ integralSet ↔ x ∈ integralSet := by
    rw [mem_ratIntegralAdeles, mem_ratIntegralAdeles, hfinite]
  by_cases hx : x ∈ integralSet
  · have hreal (s : ℝ) : ratRealPart (orbit s) = Real.exp s * ratRealPart x := by
      let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
      change e ((ratIdeleNormSection (E s)).val.1 Rat.infinitePlace * x.1 Rat.infinitePlace) = _
      rw [map_mul]
      congr 1
      change e (Pi.mulSingle Rat.infinitePlace (e.symm (Real.exp s)) Rat.infinitePlace) = _
      rw [Pi.mulSingle_eq_same, e.apply_symm_apply]
    have hform (s : ℝ) :
        ratThreeGaussian (Multiplicative.ofAdd (orbit s)) =
          (ratThreeGaussianReal (Real.exp s * ratRealPart x) : ℂ) := by
      rw [ratThreeGaussian_apply, Set.indicator_of_mem ((hmem s).mpr hx), hreal]
    have hdilation : HasDerivAt (fun s : ℝ ↦ Real.exp s * ratRealPart x) (ratRealPart x) 0 := by
      simpa only [Real.exp_zero, one_mul] using (Real.hasDerivAt_exp 0).mul_const (ratRealPart x)
    have hfactor :
        HasDerivAt (⇑ratThreeGaussianReal) (deriv (⇑ratThreeGaussianReal) (ratRealPart x))
          (Real.exp 0 * ratRealPart x) := by
      rw [Real.exp_zero, one_mul]
      exact (ratThreeGaussianReal.differentiable _).hasDerivAt
    rw [funext hform, Set.indicator_of_mem hx]
    simpa only [Function.comp_apply,
      mul_comm (deriv (⇑ratThreeGaussianReal) (ratRealPart x)) (ratRealPart x)] using
      ((hfactor.comp 0 hdilation).ofReal_comp).deriv
  · have hform (s : ℝ) : ratThreeGaussian (Multiplicative.ofAdd (orbit s)) = 0 :=
      (ratThreeGaussian_apply _).trans (Set.indicator_of_notMem (fun h ↦ hx ((hmem s).mp h)) _)
    simp only [hform, deriv_const, Set.indicator_of_notMem hx]

/-- Paper: Example 2.2.5.5, p. 61. The real factor of the norm derivative vanishes at zero. -/
theorem ratThreeGaussianReal_euler_zero :
    (fun x : ℝ ↦ x * deriv (⇑ratThreeGaussianReal) x) 0 = 0 := by
  exact zero_mul _

/-- Paper: Example 2.2.5.5, p. 61. The boundary term `x h(x)` tends to zero
at both ends of the real line. -/
theorem ratThreeGaussianReal_boundary :
    Tendsto (fun x : ℝ ↦ x * ratThreeGaussianReal x) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ x * ratThreeGaussianReal x) atTop (𝓝 0) := by
  let b := SchwartzMap.smulLeftCLM ℝ (id : ℝ → ℝ) ratThreeGaussianReal
  have h : Tendsto (fun x : ℝ ↦ x * ratThreeGaussianReal x) (cocompact ℝ) (𝓝 0) :=
    b.tendsto_cocompact.congr fun x ↦ by
      dsimp only [b]
      rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id]
      rfl
  exact ⟨h.mono_left atBot_le_cocompact, h.mono_left atTop_le_cocompact⟩

/-- Paper: Example 2.2.5.5, p. 61. Integration by parts gives minus the
integral of the original real factor for the integral of its norm derivative. -/
theorem ratThreeGaussianReal_euler_integral :
    (∫ x : ℝ, x * deriv (⇑ratThreeGaussianReal) x) = -(∫ x : ℝ, ratThreeGaussianReal x) := by
  have hd : Integrable (fun x : ℝ ↦ x * deriv (⇑ratThreeGaussianReal) x) volume := by
    refine (ratThreeGaussianReal.integrable_pow_mul_iteratedFDeriv volume 1 1).mono'
      (continuous_id.mul (ratThreeGaussianReal.smooth 1).continuous_deriv_one).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp only [norm_mul, pow_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, le_rfl]
  have hf : Integrable (fun x : ℝ ↦ (1 : ℝ) * ratThreeGaussianReal x) volume := by
    simpa only [one_mul] using ratThreeGaussianReal.integrable
  obtain ⟨hbot, htop⟩ := ratThreeGaussianReal_boundary
  simpa only [one_mul, sub_self, zero_sub] using
    (integral_mul_deriv_eq_deriv_mul (u := fun x : ℝ ↦ x) (v := ⇑ratThreeGaussianReal)
      (u' := fun _ ↦ 1) (v' := deriv (⇑ratThreeGaussianReal))
      (fun x _ ↦ hasDerivAt_id x)
      (fun x _ ↦ (ratThreeGaussianReal.differentiable x).hasDerivAt) hd hf hbot htop)

/-- Paper: Example 2.2.5.5, p. 61. The real factor of the norm derivative has integral zero. -/
theorem ratThreeGaussianReal_euler_integral_zero :
    (∫ x : ℝ, x * deriv (⇑ratThreeGaussianReal) x) = 0 := by
  rw [ratThreeGaussianReal_euler_integral, ratThreeGaussianReal_integral]
  norm_num

/-- Paper: Example 2.2.5.5, p. 61. Both polar evaluations still vanish
after any number of differentiations along the rational section. -/
theorem ratThreeGaussian_iteratedDeriv_polar (j : ℕ) :
    (adeleDirectionalDeriv τ)^[j] ratThreeGaussian ∈ adelePolarSubspace ℚ := by
  have hbase : ratThreeGaussian ∈ adelePolarSubspace ℚ :=
    (mem_adelePolarSubspace ratThreeGaussian).mpr ⟨ratThreeGaussian_zero.2, ratThreeGaussian_fourier_zero.2⟩
  have hmaps : MapsTo (adeleDirectionalDeriv τ) (adelePolarSubspace ℚ : Set RatTest)
      (adelePolarSubspace ℚ : Set RatTest) :=
    fun _ hf ↦ adeleDirectionalDeriv_preserves_polarSubspace τ hf
  exact hmaps.iterate j hbase

/-- Paper: Example 2.2.5.5, p. 61. On the trivial isotype, the average and
all its log-norm derivatives satisfy the small-norm bound of every order. -/
theorem ratThreeGaussian_logProfile_decay (j N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, s ≤ 0 →
      ‖iteratedDeriv j (homogeneousAdelicTheta_logProfile τ 1 ratThreeGaussian) s‖ ≤
        C * Real.exp ((N : ℝ) * s) := by
  obtain ⟨C, hC, h⟩ := homogeneousAdelicTheta_logProfile_deriv_decay τ
    ratIdeleNormSection_rightInverse ratThreeGaussian j N
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have hpolar : ratThreeGaussian ∈ adelePolarSubspace ℚ := ratThreeGaussian_iteratedDeriv_polar 0
  simpa only [abs_of_nonpos hs, neg_mul_neg] using h 1 (Or.inl hpolar) s

end Gaussians

end RiemannMasullo

namespace RiemannMasullo

/-- Paper: Example 2.2.1.3, p. 35. Every sufficiently large sup-norm shell
is disjoint from the negative of the fixed compact set. -/
theorem euclideanSupNormShell_eventually_disjoint_neg {N : ℕ} (_hN : 1 ≤ N)
    (K : Set (Fin N → ℝ)) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in atTop, Disjoint (euclideanSupNormShell N m) (-K) := by
  obtain ⟨B, hB⟩ := hK.neg.isBounded.exists_norm_le
  have hlarge : ∀ᶠ m : ℕ in atTop, B < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)
  filter_upwards [hlarge] with m hm
  exact Set.disjoint_left.mpr fun x hx hxK ↦ hm.not_ge (hx.1.trans (hB x hxK))

/-- Paper: Example 2.2.1.3, p. 35. At shift zero the retained integer shell
equals the full integer shell for all sufficiently large radii. -/
theorem integerSupNormShell_eventually_retained_eq {N : ℕ} (_hN : 1 ≤ N)
    (K : Set (Fin N → ℝ)) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in atTop, integerSupNormShell N m \
      ((fun (z : Fin N → ℤ) i ↦ (z i : ℝ)) ⁻¹' (-K)) = integerSupNormShell N m := by
  filter_upwards [euclideanSupNormShell_eventually_disjoint_neg _hN K hK] with m hm
  exact (hm.preimage (fun (z : Fin N → ℤ) i ↦ (z i : ℝ))).sdiff_eq_left

end RiemannMasullo
