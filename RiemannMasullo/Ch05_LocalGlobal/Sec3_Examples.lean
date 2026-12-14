module

public import RiemannMasullo.Ch05_LocalGlobal.Sec3
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The principal-value Mellin transform at 2 and 3 -/

@[expose] public noncomputable section

open Asymptotics Filter IsDedekindDomain NumberField Topology
open scoped Classical NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

local notation "place" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
local notation "S₀" => ({place ⟨2, Nat.prime_two⟩, place ⟨3, Nat.prime_three⟩} :
  Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "Test" => SchwartzBruhat (Multiplicative 𝔸[ℚ])
local notation "H(" f ")" => (fun s : ℂ ↦ globalIdelicZFunction f (ideleClassNormTwist (F := ℚ) 1 s))
local notation "D" => reciprocalPartialHeckeEulerProduct (F := ℚ) 1 S₀
local notation "log₂" => (Real.log 2 : ℂ)
local notation "log₃" => (Real.log 3 : ℂ)

/-- Paper: Example 5.3.2.3, p. 276. This is the Mellin transform G on the trivial
norm-one isotype after applying the principal-value operators at 2 and 3. -/
def ratTwoThreePVMellin (f : Test) : ℂ → ℂ :=
  H(adelePrincipalValue ℚ S₀ f)

private theorem ratTwoThreePV_absNorm (p : Nat.Primes) :
    (place p).asIdeal.absNorm = p.val := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h : Ideal.span {(p.val : 𝓞 ℚ)} = (place p).asIdeal := by
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hgen := congrArg (fun q : Nat.Primes ↦ q.val)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)
    change Rat.HeightOneSpectrum.natGenerator (place p) = p.val at hgen
    exact (congrArg (fun n : ℕ ↦ Ideal.span {(n : ℤ)}) hgen.symm).trans
      (Rat.HeightOneSpectrum.span_natGenerator (place p))
  rw [← h, RatRingOfIntegers.absNorm_span_natCast]

private theorem ratTwoThreePV_multiplier (s : ℂ) :
    D s = (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) := by
  have hχ : ideleClassNormTwist (F := ℚ) 1 0 = 1 := by
    ext1 g
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    simp
  have hfactor (p : Nat.Primes) :
      (finiteHeckeEulerFactor (F := ℚ) 1 (place p) s)⁻¹ = 1 - (p.val : ℂ) ^ (-s) := by
    let v := place p
    have hunit (u : (v.adicCompletion ℚ)ˣ) :
        (1 : HeckeCharacter (𝓞 ℚ) ℚ).restrict v u = 1 := by
      rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
      rfl
    have hu : (1 : HeckeCharacter (𝓞 ℚ) ℚ).IsUnramifiedAt v :=
      HeckeCharacter.isUnramifiedAt_iff.mpr fun x ↦
        hunit (Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom x)
    let val : Valuation (v.adicCompletion ℚ) (WithZero (Multiplicative ℤ)) := Valued.v
    let u := Units.mk0 (val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose :
      v.adicCompletion ℚ) val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec.ne_zero
    have hval : (1 : HeckeCharacter (𝓞 ℚ) ℚ).localValue v = 1 := hunit u
    change (finiteHeckeEulerFactor (F := ℚ) 1 v s)⁻¹ = _
    rw [finiteHeckeEulerFactor, hχ, ite_eq_left hu, inv_inv, hval, one_mul, ratTwoThreePV_absNorm p]
  have hne : place ⟨2, Nat.prime_two⟩ ≠ place ⟨3, Nat.prime_three⟩ := by
    intro h
    have he := congrArg (fun q : Nat.Primes ↦ q.val)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h)
    change (2 : ℕ) = 3 at he
    norm_num at he
  rw [reciprocalPartialHeckeEulerProduct, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
    Finset.prod_singleton]
  exact congrArg₂ (· * ·) (hfactor ⟨2, Nat.prime_two⟩) (hfactor ⟨3, Nat.prime_three⟩)

/-- Paper: Example 5.3.2.3, p. 276. The two principal values multiply the primitive
transform H by the Euler polynomials at 2 and 3.
Deviation: The equality is between meromorphic functions and the input is a representative
of the theta class, as in the Mellin identity of Theorem 5.3.2.2. -/
theorem ratTwoThreePVMellin_eq (f : Test) :
    ratTwoThreePVMellin f =ᶠ[codiscrete ℂ]
      (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) * H(f) s) := by
  filter_upwards [globalPrincipalValueConverse_mellin S₀ 1 f] with s hs
  exact hs.trans (congrArg (· * H(f) s) (ratTwoThreePV_multiplier s))

private theorem ratEulerFactor_hasDerivAt (p : ℕ) (hp : p ≠ 0) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * (Real.log p : ℂ)) s := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h := (((hasDerivAt_id' s).neg).const_cpow (Or.inl hp')).const_sub 1
  simpa only [Pi.neg_apply, Complex.natCast_log, mul_neg, mul_one, neg_neg] using h

private theorem ratEulerFactor_analyticAt (p : ℕ) (hp : p ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s :=
  (show Differentiable ℂ (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) from
    fun z ↦ (ratEulerFactor_hasDerivAt p hp z).differentiableAt).analyticAt s

private theorem ratMellin_linear_remainder {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hzero : F 0 = 0) :
    (fun s ↦ F s - s * deriv F 0) =O[𝓝 0] (fun s ↦ s ^ 2) := by
  obtain ⟨R, hR, hTaylor⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 2
  have hBig := (isBigO_refl (fun s : ℂ ↦ s ^ 2) (𝓝 0)).mul
    (hR.continuousAt.tendsto.isBigO_one ℂ)
  change (fun s ↦ s ^ 2 * R s) =O[𝓝 0] (fun s ↦ s ^ 2 * 1) at hBig
  simp only [mul_one] at hBig
  refine hBig.congr' ?_ EventuallyEq.rfl
  filter_upwards [hTaylor] with s hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul,
    iteratedDeriv_zero, iteratedDeriv_one, hzero] at hs
  rw [hs]
  ring

private theorem ratEulerFactor_linear (p : ℕ) (hp : p ≠ 0) :
    (fun s : ℂ ↦ (1 - (p : ℂ) ^ (-s)) - s * (Real.log p : ℂ))
      =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  have hzero : (1 - (p : ℂ) ^ (-(0 : ℂ))) = 0 := by simp
  simpa only [(ratEulerFactor_hasDerivAt p hp 0).deriv, neg_zero, Complex.cpow_zero, one_mul]
    using ratMellin_linear_remainder (ratEulerFactor_analyticAt p hp 0) hzero

/-- Paper: Example 5.3.2.3, p. 276. The linear term of the factor at 2 is s log 2. -/
theorem ratEulerFactorTwo_linear :
    (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (-s)) - s * log₂) =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  exact ratEulerFactor_linear 2 (by decide)

/-- Paper: Example 5.3.2.3, p. 276. The linear term of the factor at 3 is s log 3. -/
theorem ratEulerFactorThree_linear :
    (fun s : ℂ ↦ (1 - (3 : ℂ) ^ (-s)) - s * log₃) =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  exact ratEulerFactor_linear 3 (by decide)

/-- Small circles about the center only use the punctured germ. -/
private theorem ratMellin_residue_congr {F G : ℂ → ℂ} {a : ℂ}
    (h : F =ᶠ[𝓝[≠] a] G) : complexResidue F a = complexResidue G a := by
  obtain ⟨R, hR, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp h
  unfold complexResidue Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  congr 1
  apply circleIntegral.integral_congr hr.1.le
  intro z hz
  have hdist := Metric.mem_sphere.mp hz
  refine hEq ⟨Metric.mem_ball.mpr (hdist.trans_lt hr.2), ?_⟩
  rintro rfl
  exact hr.1.ne (by simpa using hdist)

/-- Multiplication by the local coordinate removes the possible simple pole of the primitive
transform, with the residue as the value of the analytic numerator. -/
private theorem ratPrimitiveMellin_simplePole (f : Test) (a : ℂ) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K a ∧
      H(f) =ᶠ[𝓝[≠] a] (fun s ↦ K s / (s - a)) ∧ K a = complexResidue H(f) a := by
  let P (s : ℂ) := (s - a) * H(f) s
  have hcoord : AnalyticAt ℂ (fun s : ℂ ↦ s - a) a := by fun_prop
  have hH := (globalIdelicZFunction_meromorphic f 1 (Set.mem_univ a)).meromorphicAt
  have hP : MeromorphicAt P a := hcoord.meromorphicAt.mul hH
  have horder : 0 ≤ meromorphicOrderAt P a := by
    change 0 ≤ meromorphicOrderAt ((fun s : ℂ ↦ s - a) * H(f)) a
    rw [meromorphicOrderAt_mul hcoord.meromorphicAt hH, meromorphicOrderAt_id_sub_const]
    calc
      0 = 1 + (-1 : WithTop ℤ) := by decide
      _ ≤ _ := add_le_add le_rfl ((globalIdelicZFunction_poles f 1).2 a)
  let K := toMeromorphicNFAt P a
  have hK : AnalyticAt ℂ K a :=
    hP.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp horder
  have heq : H(f) =ᶠ[𝓝[≠] a] (fun s ↦ K s / (s - a)) := by
    filter_upwards [hP.eq_nhdsNE_toMeromorphicNFAt, self_mem_nhdsWithin] with s hs hsa
    change s ≠ a at hsa
    change (s - a) * H(f) s = K s at hs
    rw [eq_div_iff (sub_ne_zero.mpr hsa), mul_comm]
    exact hs
  exact ⟨K, hK, heq, ((ratMellin_residue_congr heq).trans (complexResidue_div_sub hK)).symm⟩

/-- Paper: Example 5.3.2.3, p. 276. If A is the residue of H at zero, then
H(s) − A/s is bounded near zero. -/
theorem ratPrimitiveMellin_polarTerm_zero (f : Test) :
    (fun s : ℂ ↦ H(f) s - complexResidue H(f) 0 / s) =O[𝓝[≠] 0] (fun _ : ℂ ↦ (1 : ℂ)) := by
  obtain ⟨K, hK, heq, hres⟩ := ratPrimitiveMellin_simplePole f 0
  have hbounded : dslope K 0 =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) :=
    ((hK.dslope 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  refine hbounded.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq, self_mem_nhdsWithin] with s hs hs0
  rw [dslope_of_ne K (show s ≠ 0 from hs0), slope_def_field, sub_div, hres, hs, sub_zero]

/-- After one Euler zero cancels the pole, the other contributes the remaining factor of `s`. -/
private theorem ratTwoThreePVMellin_firstOrder (f : Test) :
    AnalyticAt ℂ (ratTwoThreePVMellin f) 0 ∧ ratTwoThreePVMellin f 0 = 0 ∧
      HasDerivAt (ratTwoThreePVMellin f) (complexResidue H(f) 0 * log₂ * log₃) 0 := by
  obtain ⟨K, hK, hH, hres⟩ := ratPrimitiveMellin_simplePole f 0
  let E (p : ℕ) (s : ℂ) := 1 - (p : ℂ) ^ (-s)
  let e (p : ℕ) := dslope (E p) 0
  have hE (p : ℕ) (s : ℂ) : s * e p s = E p s := by
    have hzero : E p 0 = 0 := by simp [E]
    simpa only [e, smul_eq_mul, sub_zero, hzero] using sub_smul_dslope (E p) 0 s
  have he (p : ℕ) (hp : p ≠ 0) : AnalyticAt ℂ (e p) 0 :=
    (ratEulerFactor_analyticAt p hp 0).dslope 0
  have he₀ (p : ℕ) (hp : p ≠ 0) : e p 0 = (Real.log p : ℂ) := by
    change dslope (E p) 0 0 = _
    rw [dslope_same, (ratEulerFactor_hasDerivAt p hp 0).deriv]
    simp only [neg_zero, Complex.cpow_zero, one_mul]
  let L (s : ℂ) := K s * e 2 s * e 3 s
  let J (s : ℂ) := L s * s
  have hL : AnalyticAt ℂ L 0 := (hK.mul (he 2 (by decide))).mul (he 3 (by decide))
  have hJ : AnalyticAt ℂ J 0 := hL.mul analyticAt_id
  have hgerm : ratTwoThreePVMellin f =ᶠ[𝓝[≠] 0] J := by
    filter_upwards [nhdsNE_le_codiscrete 0 (ratTwoThreePVMellin_eq f), hH,
      self_mem_nhdsWithin] with s hs hHs hs0
    have hne : s ≠ 0 := hs0
    change ratTwoThreePVMellin f s = E 2 s * E 3 s * H(f) s at hs
    change H(f) s = K s / (s - 0) at hHs
    change ratTwoThreePVMellin f s = K s * e 2 s * e 3 s * s
    rw [hs, ← hE 2 s, ← hE 3 s, hHs, sub_zero]
    field_simp [hne]
  have hGnf : MeromorphicNFAt (ratTwoThreePVMellin f) 0 :=
    globalIdelicZFunction_meromorphic (adelePrincipalValue ℚ S₀ f) 1 (Set.mem_univ 0)
  have heq := (hGnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hJ.meromorphicNFAt).mp hgerm
  have hzero : ratTwoThreePVMellin f 0 = J 0 := heq.eq_of_nhds
  have hL₀ : L 0 = complexResidue H(f) 0 * log₂ * log₃ := by
    change K 0 * e 2 0 * e 3 0 = _
    rw [hres, he₀ 2 (by decide), he₀ 3 (by decide)]
    rfl
  have hd : HasDerivAt J (complexResidue H(f) 0 * log₂ * log₃) 0 := by
    change HasDerivAt (L * fun s : ℂ ↦ s) _ _
    simpa only [mul_zero, mul_one, zero_add, hL₀] using
      hL.differentiableAt.hasDerivAt.mul (hasDerivAt_id' (0 : ℂ))
  exact ⟨hJ.congr heq.symm, hzero.trans (mul_zero _), hd.congr_of_eventuallyEq heq⟩

/-- Paper: Example 5.3.2.3, p. 276. G has linear term A (log 2)(log 3) s
with a remainder of order at least two. -/
theorem ratTwoThreePVMellin_linear (f : Test) :
    (fun s : ℂ ↦ ratTwoThreePVMellin f s - complexResidue H(f) 0 * log₂ * log₃ * s)
      =O[𝓝 0] (fun s : ℂ ↦ s ^ 2) := by
  obtain ⟨ha, hz, hd⟩ := ratTwoThreePVMellin_firstOrder f
  refine (ratMellin_linear_remainder ha hz).congr_left fun s ↦ ?_
  rw [hd.deriv, mul_comm s]

/-- Paper: Example 5.3.2.3, p. 276. Every transformed class has value zero at zero. -/
theorem ratTwoThreePVMellin_zero (f : Test) : ratTwoThreePVMellin f 0 = 0 := by
  exact (ratTwoThreePVMellin_firstOrder f).2.1

/-- Paper: Example 5.3.2.3, p. 276. G is holomorphic at zero and dividing its derivative
there by (log 2)(log 3) recovers A. -/
theorem ratTwoThreePVMellin_deriv_zero (f : Test) :
    AnalyticAt ℂ (ratTwoThreePVMellin f) 0 ∧
      deriv (ratTwoThreePVMellin f) 0 / (log₂ * log₃) = complexResidue H(f) 0 := by
  obtain ⟨ha, _, hd⟩ := ratTwoThreePVMellin_firstOrder f
  have h₂ : log₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have h₃ : log₃ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  refine ⟨ha, ?_⟩
  rw [hd.deriv, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero h₂ h₃)]

/-- Paper: Example 5.3.2.3, p. 276. At one the multiplier is
(1 − 1/2)(1 − 1/3) = 1/3. -/
theorem ratTwoThreePV_multiplier_one :
    D 1 = (1 - 1 / 2) * (1 - 1 / 3) ∧ (1 - 1 / 2) * (1 - 1 / 3) = (1 / 3 : ℂ) := by
  constructor
  · simpa only [Complex.cpow_neg_one, one_div] using ratTwoThreePV_multiplier 1
  · norm_num

private theorem ratTwoThreePV_multiplier_analyticAt (a : ℂ) : AnalyticAt ℂ D a := by
  rw [funext ratTwoThreePV_multiplier]
  exact (ratEulerFactor_analyticAt 2 (by decide) a).mul
    (ratEulerFactor_analyticAt 3 (by decide) a)

/-- Paper: Example 5.3.2.3, p. 276. The primitive residue B at one is three times
the residue of G there. -/
theorem ratTwoThreePVMellin_residue_one (f : Test) :
    complexResidue H(f) 1 = 3 * complexResidue (ratTwoThreePVMellin f) 1 := by
  obtain ⟨K, hK, heq, hres⟩ := ratPrimitiveMellin_simplePole f 1
  have hG : ratTwoThreePVMellin f =ᶠ[𝓝[≠] 1] (fun s ↦ (D s * K s) / (s - 1)) := by
    filter_upwards [nhdsNE_le_codiscrete 1 (globalPrincipalValueConverse_mellin S₀ 1 f), heq]
      with s hs hKs
    change ratTwoThreePVMellin f s = D s * H(f) s at hs
    exact hs.trans ((congrArg (D s * ·) hKs).trans (mul_div_assoc _ _ _).symm)
  have hresG := (ratMellin_residue_congr hG).trans
    (complexResidue_div_sub ((ratTwoThreePV_multiplier_analyticAt 1).mul hK))
  change complexResidue (ratTwoThreePVMellin f) 1 = D 1 * K 1 at hresG
  rw [hresG, hres, ratTwoThreePV_multiplier_one.1, ratTwoThreePV_multiplier_one.2]
  ring

/-- Paper: Example 5.3.2.3, p. 276. The quotient map takes the residues of G/D in
the order zero, one. These coordinates are G′(0)/((log 2)(log 3)) and three times
the residue of G at one. -/
theorem ratTwoThreePVMellin_divided_coordinates (f : Test) :
    let G := ratTwoThreePVMellin f
    let divided := fun s ↦ G s / D s
    (complexResidue divided 0, complexResidue divided 1) =
      (deriv G 0 / (log₂ * log₃), 3 * complexResidue G 1) := by
  dsimp only
  have hD : AnalyticOnNhd ℂ D Set.univ := fun s _ ↦ ratTwoThreePV_multiplier_analyticAt s
  have hD₁ : D 1 ≠ 0 := by
    rw [ratTwoThreePV_multiplier_one.1, ratTwoThreePV_multiplier_one.2]
    norm_num
  have hne : ∀ᶠ s in codiscrete ℂ, D s ≠ 0 :=
    (hD.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      (fun h ↦ hD₁ (h (Set.mem_univ 1)))
  have hdiv : (fun s ↦ ratTwoThreePVMellin f s / D s) =ᶠ[codiscrete ℂ] H(f) := by
    filter_upwards [globalPrincipalValueConverse_mellin S₀ 1 f, hne] with s hs hDs
    change ratTwoThreePVMellin f s = D s * H(f) s at hs
    exact (congrArg (· / D s) hs).trans (mul_div_cancel_left₀ _ hDs)
  exact Prod.ext
    ((ratMellin_residue_congr (nhdsNE_le_codiscrete 0 hdiv)).trans
      (ratTwoThreePVMellin_deriv_zero f).2.symm)
    ((ratMellin_residue_congr (nhdsNE_le_codiscrete 1 hdiv)).trans
      (ratTwoThreePVMellin_residue_one f))

end RiemannMasullo
