module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3_RhoGrowth
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.UniformStripRatio
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.VerticalStripRatio
import Mathlib.Analysis.Complex.Liouville
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Complex
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# The Tate phase on the critical line, uniformly in the character

`exists_norm_iteratedDeriv_criticalPhase_le` (`Sec3_RhoGrowth.lean`) bounds the derivatives of
the Tate phase `ξ ↦ ρ_S(χ |·|^{1/2 - 2πiξ})` for one unitary character `χ` of the S-idele class
group, with a constant that depends on `χ`. Summing the projection defects of Theorem 12.4.1.1 over
the angular types of a test (#7354) needs the dependence on `χ`. This file proves
(`exists_norm_iteratedDeriv_criticalPhase_le_uniform`): for every finite family of unitary
characters `Φfin v` of the finite places `v ∈ S` and every `k` there is `C` such that
`|∂^k phase(χ)(ξ)| ≤ C (1 + R + |ξ|)^{d/2}`, `d` the number of infinite places, for every `χ`
whose restriction to each `v ∈ S` is an unramified twist of a member of `Φfin v` and whose
archimedean parameters (the exponents `t_w` and, at complex places, the weights `n_w`) are at most
`R`.

The proof is that of `Sec3_RhoGrowth.lean`, with the constants tracked:

* at a real place the quotient of Euler factors is `Γ_ℝ(z + t + a) / Γ_ℝ(1 - z - t + a)`, and at a
  complex place `Γ_ℂ(z + t + |n|/2) / Γ_ℂ(1 - z - t + |n|/2)`. Both are bounded on the strip
  `1/4 ≤ Re z ≤ 3/4` by a constant times `(1 + R + |Im z|)^{1/2}` by the uniform gamma ratio
  `exists_norm_Gamma_mk_div_Gamma_mk_le`, which is uniform in the weight;
* at a finite place the Euler factors are bounded uniformly in the character, and the epsilon factor
  of an unramified twist of `η₀` is the epsilon factor of `η₀` at a vertically shifted point, so its
  bound on the strip (`exists_norm_finiteLocalEpsilonFactor_chart_le`) is uniform in the twist;
* Cauchy's estimate on discs of radius `1/8` around the critical line bounds the derivatives.

On the narrower strip `|Re z - 1/2| ≤ δ` the same argument gives `(1 + R + |Im z|)^{2δd}`, hence
`|∂^k phase(χ)(ξ)| ≤ C (1 + R + |ξ|)^ε` for any `ε > 0`
(`exists_norm_iteratedDeriv_criticalPhase_le_uniform_rpow`). The row bounds of the projection
defect need an exponent below `1/2`.

Several private lemmas of `Sec3_RhoGrowth.lean` are repeated here (with the suffix `_u`).
-/

@[expose] public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology ComplexConjugate

namespace RiemannMasullo

section UniformTatePhase

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "Jₛ" => SIdeleQuotient F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "classOf" => (QuotientGroup.mk : Iₛ → Jₛ)
local notation "modℂ[" m "," g "]" => (((m g : ℝ≥0) : ℝ) : ℂ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "m∞(" w ")" => ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
  (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ)
local notation "m𝔭(" v ")" => (Units.map nnNormHom.toMonoidHom :
  (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
local notation "h∞(" w ")" => continuous_infiniteLocalModule w
local notation "h𝔭(" v ")" => continuous_finiteLocalModule v
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "chart∞[" w "," χ "]" =>
  quasiCharacterNormTwist m∞(w) h∞(w) ((circleToComplex).comp χ)
local notation "chart𝔭[" v "," χ "]" =>
  quasiCharacterNormTwist m𝔭(v) h𝔭(v) ((circleToComplex).comp χ)
local notation "q(" v ")" => (Ideal.absNorm (HeightOneSpectrum.asIdeal v))
local notation "eProd" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "eArch" => ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
local notation "eFin" => ContinuousMulEquiv.piUnits
  (M := fun v : S ↦ HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "archAt(" w ")" => fun x ↦
  classOf ((eProd).symm ((eArch).symm (@Pi.mulSingle _ _ _ (Classical.decEq _) w x), 1))
local notation "finAt(" v ")" => fun x ↦
  classOf ((eProd).symm (1, (eFin).symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v x)))
local notation "realModel(" hw ")" => InfinitePlace.Completion.ringEquivRealOfIsReal hw
local notation "complexModel(" hw ")" => InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
local notation "realShape[" hw "," c "," z "," a "]" => (∀ x : ℝˣ,
  c (Units.map (realModel(hw)).symm.toMonoidHom x) =
    (‖(x : ℝ)‖ : ℂ) ^ (z : ℂ) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ (a : Fin 2).val)
local notation "complexShape[" hw "," c "," z "," r "]" => (∀ x : ℂˣ,
  c (Units.map (complexModel(hw)).symm.toMonoidHom x) =
    ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z : ℂ) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ (r : ℤ))
local notation "unit(" χ ")" => (circleToComplex).comp χ

/-- Restriction of a unitary S-local chart to an archimedean place is the chart of one
unitary character of the place, given by composing with a fixed insertion. -/
private theorem exists_infiniteInsertion_chart_u (w : InfinitePlace F) :
    ∃ i : w.Completionˣ →ₜ* Jₛ, ∀ (χ : PontryaginDual Jₛ) (s : ℂ),
      sLocalInfiniteRestriction w (chartₛ(χ) s) = chart∞[w, χ.comp i] s := by
  let h := sLocalInfiniteInsertion_properties (S := S) w
  let i : w.Completionˣ →ₜ* Jₛ := ⟨⟨⟨archAt(w), h.1⟩, h.2.1⟩, h.2.2⟩
  refine ⟨i, fun χ s ↦ ?_⟩
  ext1 g
  change (χ (i g) : ℂ) * (modℂ[mₛ, i g]) ^ s = (χ (i g) : ℂ) * _ ^ s
  have hm := sLocalInfiniteRestriction_norm (S := S) w g
  change ((1 : PontryaginDual Jₛ) (i g) : ℂ) * (modℂ[mₛ, i g]) ^ (1 : ℂ) = _ at hm
  simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using
    congrArg (fun t : ℂ ↦ (χ (i g) : ℂ) * t ^ s) hm

/-- Restriction of a unitary S-local chart to a finite place of `S` is the chart of one
unitary character of the place, given by composing with a fixed insertion. -/
private theorem exists_finiteInsertion_chart_u (v : S) :
    ∃ i : (v.val.adicCompletion F)ˣ →ₜ* Jₛ, ∀ (χ : PontryaginDual Jₛ) (s : ℂ),
      sLocalFiniteRestriction v (chartₛ(χ) s) = chart𝔭[v.val, χ.comp i] s := by
  let h := sLocalFiniteInsertion_properties v
  let i : (v.val.adicCompletion F)ˣ →ₜ* Jₛ := ⟨⟨⟨finAt(v), h.1⟩, h.2.1⟩, h.2.2⟩
  refine ⟨i, fun χ s ↦ ?_⟩
  ext1 g
  change (χ (i g) : ℂ) * (modℂ[mₛ, i g]) ^ s = (χ (i g) : ℂ) * _ ^ s
  have hm := sLocalFiniteRestriction_norm v g
  change ((1 : PontryaginDual Jₛ) (i g) : ℂ) * (modℂ[mₛ, i g]) ^ (1 : ℂ) = _ at hm
  simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using
    congrArg (fun t : ℂ ↦ (χ (i g) : ℂ) * t ^ s) hm

/-- The dual of a unitary S-local chart has the inverse unitary base and the reflected
parameter. -/
private theorem dual_sLocal_chart_u (χ : PontryaginDual Jₛ) (s : ℂ) :
    dualQuasiCharacter (G := Jₛ) mₛ hmₛ (chartₛ(χ) s) = chartₛ(χ⁻¹) (1 - s) := by
  ext1 u
  let N : ℂ := (((mₛ u : ℝ≥0) : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (mₛ u).ne_zero)
  change N * chartₛ(χ) s u⁻¹ = (χ⁻¹ u : ℂ) * N ^ (1 - s)
  rw [map_inv]
  change N * ((χ u : ℂ) * N ^ s)⁻¹ = (χ u : ℂ)⁻¹ * N ^ (1 - s)
  rw [mul_inv_rev, Complex.cpow_sub 1 s hN, Complex.cpow_one, div_eq_mul_inv]
  ac_rfl

/-- A unitary character of a real place has a purely imaginary exponent and a parity. -/
private theorem real_unitary_shape_u (w : InfinitePlace F) (hw : w.IsReal)
    (χ : PontryaginDual w.Completionˣ) :
    ∃ (t : ℂ) (a : Fin 2), t.re = 0 ∧ realShape[hw, unit(χ), t, a] := by
  let e := (realModel(hw)).symm
  let i : ℝˣ →ₜ* w.Completionˣ := ⟨Units.map e.toMonoidHom,
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous.units_map _⟩
  obtain ⟨p, ht, hp⟩ := (existsUnique_realUnits_character_parameters ((unit(χ)).comp i)
    (fun _ ↦ Circle.norm_coe _)).exists
  exact ⟨p.1, p.2, ht, hp⟩

/-- A unitary character of a complex place has a purely imaginary exponent and an angular
weight. -/
private theorem complex_unitary_shape_u (w : InfinitePlace F) (hw : w.IsComplex)
    (χ : PontryaginDual w.Completionˣ) :
    ∃ (t : ℂ) (r : ℤ), t.re = 0 ∧ complexShape[hw, unit(χ), t, r] := by
  let e := (complexModel(hw)).symm
  let i : ℂˣ →ₜ* w.Completionˣ := ⟨Units.map e.toMonoidHom,
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous.units_map _⟩
  obtain ⟨p, ht, hp⟩ := (existsUnique_complexUnits_character_parameters ((unit(χ)).comp i)
    (fun _ ↦ Circle.norm_coe _)).exists
  exact ⟨p.1, p.2, ht, hp⟩

private theorem real_module_model_u (w : InfinitePlace F) (hw : w.IsReal) (x : ℝˣ) :
    (((m∞(w) (Units.map (realModel(hw)).symm.toMonoidHom x) : ℝ≥0) : ℝ)) = ‖x.val‖ := by
  have hn : ‖(realModel(hw)).symm x.val‖ = ‖x.val‖ :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
      (map_zero (realModel(hw)).symm) x.val
  simp [InfinitePlace.mult, hw, hn]

private theorem complex_module_model_u (w : InfinitePlace F) (hw : w.IsComplex) (x : ℂˣ) :
    (((m∞(w) (Units.map (complexModel(hw)).symm.toMonoidHom x) : ℝ≥0) : ℝ)) = ‖x.val‖ ^ 2 := by
  have hn : ‖(complexModel(hw)).symm x.val‖ = ‖x.val‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
      (map_zero (complexModel(hw)).symm) x.val
  simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw, hn]

private theorem real_chart_shape_u (w : InfinitePlace F) (hw : w.IsReal)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (a : Fin 2) (hc : realShape[hw, unit(χ), t, a])
    (z : ℂ) : realShape[hw, chart∞[w, χ] z, z + t, a] := by
  intro x
  let u := Units.map (realModel(hw)).symm.toMonoidHom x
  change unit(χ) u * ((((m∞(w) u : ℝ≥0) : ℝ)) : ℂ) ^ z = _
  rw [hc x, real_module_model_u, Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
  ring

private theorem complex_chart_shape_u (w : InfinitePlace F) (hw : w.IsComplex)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (r : ℤ) (hc : complexShape[hw, unit(χ), t, r])
    (z : ℂ) : complexShape[hw, chart∞[w, χ] z, z + t, r] := by
  intro x
  let u := Units.map (complexModel(hw)).symm.toMonoidHom x
  change unit(χ) u * ((((m∞(w) u : ℝ≥0) : ℝ)) : ℂ) ^ z = _
  rw [hc x, complex_module_model_u, Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr x.ne_zero)))]
  ring

/-- The inverse of a real unitary character has the negated exponent and the same parity. -/
private theorem real_inv_shape_u (w : InfinitePlace F) (hw : w.IsReal)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (a : Fin 2) (hc : realShape[hw, unit(χ), t, a]) :
    realShape[hw, unit(χ⁻¹), -t, a] := by
  intro x
  have h := hc x
  change ((χ (Units.map (realModel(hw)).symm.toMonoidHom x) : Circle) : ℂ) = _ at h
  change ((χ (Units.map (realModel(hw)).symm.toMonoidHom x) : Circle) : ℂ)⁻¹ = _
  rw [h, mul_inv, Complex.cpow_neg]
  congr 1
  fin_cases a <;> by_cases hx : 0 < (x : ℝ) <;> simp [hx]

/-- The inverse of a complex unitary character has the negated exponent and weight. -/
private theorem complex_inv_shape_u (w : InfinitePlace F) (hw : w.IsComplex)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (r : ℤ)
    (hc : complexShape[hw, unit(χ), t, r]) :
    complexShape[hw, unit(χ⁻¹), -t, -r] := by
  intro x
  have h := hc x
  change ((χ (Units.map (complexModel(hw)).symm.toMonoidHom x) : Circle) : ℂ) = _ at h
  change ((χ (Units.map (complexModel(hw)).symm.toMonoidHom x) : Circle) : ℂ)⁻¹ = _
  rw [h, mul_inv, Complex.cpow_neg, zpow_neg]

private theorem real_euler_of_shape_u (w : InfinitePlace F) (hw : w.IsReal)
    (c : QuasiCharacter w.Completionˣ) (z : ℂ) (a : Fin 2) (h : realShape[hw, c, z, a]) :
    infiniteLocalEulerFactor w c = Complex.Gammaℝ (z + a.val) := by
  have hp := (realLocalEulerParameters w hw c).unique
    (realLocalEulerParameters w hw c).exists.choose_spec (y₂ := (z, a)) h
  simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hp]

private theorem complex_euler_of_shape_u (w : InfinitePlace F) (hw : w.IsComplex)
    (c : QuasiCharacter w.Completionˣ) (z : ℂ) (r : ℤ) (h : complexShape[hw, c, z, r]) :
    infiniteLocalEulerFactor w c = Complex.Gammaℂ (z + r.natAbs / 2) / 2 := by
  have hp := (complexLocalEulerParameters w hw c).unique
    (complexLocalEulerParameters w hw c).exists.choose_spec (y₂ := (z, r)) h
  simp only [infiniteLocalEulerFactor, InfinitePlace.not_isReal_iff_isComplex.mpr hw,
    ↓reduceDIte, hp]


/-- Along the critical line `ξ ↦ 1/2 - 2π i ξ`, the real-variable derivatives of the correcting
factor are the complex derivatives times powers of `-2π i`. -/
private theorem iteratedDeriv_criticalPhase_u (χ : PontryaginDual Jₛ) (k : ℕ) :
    iteratedDeriv k (fun ξ : ℝ ↦
        sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I))) =
      fun ξ : ℝ ↦ (-(2 * Real.pi : ℂ) * I) ^ k *
        iteratedDeriv k (fun z ↦ sLocalRhoFactor (chartₛ(χ) z))
          ((1 / 2 : ℂ) + (-(2 * Real.pi : ℂ) * I) * (ξ : ℂ)) := by
  set c : ℂ := -(2 * Real.pi : ℂ) * I
  let f : ℂ → ℂ := fun z ↦ sLocalRhoFactor (chartₛ(χ) z)
  have hre (ξ : ℝ) : 0 < ((1 / 2 : ℂ) + c * (ξ : ℂ)).re := by simp [c]
  have hstep (j : ℕ) (ξ : ℝ) :
      HasDerivAt (fun y : ℝ ↦ c ^ j * iteratedDeriv j f ((1 / 2 : ℂ) + c * (y : ℂ)))
        (c ^ (j + 1) * iteratedDeriv (j + 1) f ((1 / 2 : ℂ) + c * (ξ : ℂ))) ξ := by
    have hA : AnalyticAt ℂ (iteratedDeriv j f) ((1 / 2 : ℂ) + c * (ξ : ℂ)) :=
      sLocalRhoFactor_iteratedDeriv_analyticOn χ j _ (hre ξ)
    have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f ((1 / 2 : ℂ) + c * (ξ : ℂ)))
        ((1 / 2 : ℂ) + c * (ξ : ℂ)) := by
      rw [iteratedDeriv_succ]
      exact hA.differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) + c * w) c (ξ : ℂ) := by
      simpa using ((hasDerivAt_id (ξ : ℂ)).const_mul c).const_add (1 / 2 : ℂ)
    have hcomp := (hd.comp (ξ : ℂ) hlin).const_mul (c ^ j)
    have hreal := hcomp.comp_ofReal
    simp only [Function.comp_def] at hreal
    convert hreal using 1
    ring
  induction k with
  | zero =>
    funext ξ
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    congr 2
    simp only [c]
    push_cast
    ring
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext ξ
    exact (hstep j ξ).deriv


local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I))

/-! ### Gamma quotients of the archimedean Euler factors -/

/-- `T^e ≤ 65^{1/4} (1 + T)^δ` for `T ≥ 1/64`, `|e| ≤ δ` and `δ ≤ 1/4`. -/
private theorem rpow_le_one_add_rpow_of_abs_le_δu {T e δ : ℝ} (hT : 1 / 64 ≤ T) (hδ : δ ≤ 1 / 4)
    (he : |e| ≤ δ) : T ^ e ≤ 65 ^ (1 / 4 : ℝ) * (1 + T) ^ δ := by
  have hT0 : 0 < T := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg e).trans he
  have h1T : 1 ≤ (1 + T) ^ δ := Real.one_le_rpow (by linarith) hδ0
  have h65 : 1 ≤ (65 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have he' := abs_le.mp he
  rcases le_total 0 e with h0 | h0
  · calc T ^ e ≤ (1 + T) ^ e := Real.rpow_le_rpow hT0.le (by linarith) h0
      _ ≤ (1 + T) ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) he'.2
      _ ≤ 65 ^ (1 / 4 : ℝ) * (1 + T) ^ δ := le_mul_of_one_le_left (by positivity) h65
  · calc T ^ e ≤ (1 / 64) ^ e := Real.rpow_le_rpow_of_nonpos (by norm_num) hT h0
      _ = 64 ^ (-e) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      _ ≤ 64 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 65 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1T

/-- `(2 W²)^δ ≤ 2 W^{2δ}` for `W ≥ 0` and `0 ≤ δ ≤ 1/4`. -/
private theorem two_mul_sq_rpow_le_δu {W δ : ℝ} (hW : 0 ≤ W) (hδ : δ ≤ 1 / 4) :
    (2 * W ^ 2) ^ δ ≤ 2 * W ^ (2 * δ) := by
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast W 2,
    ← Real.rpow_mul hW]
  have h2 : (2 : ℝ) ^ δ ≤ 2 := by
    calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hc : ((2 : ℕ) : ℝ) * δ = 2 * δ := by norm_num
  rw [hc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The quotient of the real gamma factors of a real place, uniformly in the exponent: for
`|Re z - 1/2| ≤ δ` with `0 ≤ δ ≤ 1/4`, `Re t = 0` and a parity `a ≤ 1`,
`|Γ_ℝ(z + t + a) / Γ_ℝ(1 - z - t + a)| ≤ 4 · 65^{1/4} C₀ (1 + |t| + |Im z|)^{2δ}`. -/
private theorem norm_Gammaℝ_div_le_δu {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hΓ : ∀ x x' y : ℝ, 1 / 8 ≤ x → 1 / 8 ≤ x' → |x - x'| ≤ 1 / 2 →
      ‖Complex.Gamma ⟨x, y⟩ / Complex.Gamma ⟨x', y⟩‖ ≤ C₀ * (x' ^ 2 + y ^ 2) ^ ((x - x') / 2))
    {z t : ℂ} (ht : t.re = 0) {a : ℕ} (ha : a ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hz : |z.re - 1 / 2| ≤ δ) :
    ‖Complex.Gammaℝ (z + t + a) / Complex.Gammaℝ (1 - z + -t + a)‖ ≤
      4 * 65 ^ (1 / 4 : ℝ) * C₀ * (1 + ‖t‖ + |z.im|) ^ (2 * δ) := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have h0 : 1 / 4 ≤ z.re := by linarith
  have h1 : z.re ≤ 3 / 4 := by linarith
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set x : ℝ := (z.re + a) / 2 with hx
  set x' : ℝ := (1 - z.re + a) / 2 with hx'
  set Y : ℝ := (z.im + t.im) / 2 with hY
  have eA : (z + t + a) / 2 = ⟨x, Y⟩ := by
    apply Complex.ext <;> simp [hx, hY, ht]
  have eB : ‖Complex.Gamma ((1 - z + -t + a) / 2)‖ = ‖Complex.Gamma ⟨x', Y⟩‖ := by
    have e1 : (1 - z + -t + a) / 2 = ⟨x', -Y⟩ := by
      apply Complex.ext <;> simp [hx', hY, ht]; ring
    have e2 : (⟨x', -Y⟩ : ℂ) = (starRingEnd ℂ) ⟨x', Y⟩ := by
      apply Complex.ext <;> simp
    rw [e1, e2, Complex.Gamma_conj, Complex.norm_conj]
  have hπ : ‖(Real.pi : ℂ) ^ (-(z + t + a) / 2)‖ / ‖(Real.pi : ℂ) ^ (-(1 - z + -t + a) / 2)‖ ≤
      2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
    have hre : (-(z + t + a) / 2).re - (-(1 - z + -t + a) / 2).re = (1 - 2 * z.re) / 2 := by
      simp [ht]
      ring
    rw [hre]
    calc Real.pi ^ ((1 - 2 * z.re) / 2) ≤ Real.pi ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ ≤ 16 ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow Real.pi_pos.le (by linarith [Real.pi_lt_four]) (by norm_num)
      _ = 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hG := hΓ x x' Y (by rw [hx]; linarith) (by rw [hx']; linarith)
    (by rw [hx, hx', abs_le]; constructor <;> linarith)
  have hT : 1 / 64 ≤ x' ^ 2 + Y ^ 2 := by
    have : 1 / 8 ≤ x' := by rw [hx']; linarith
    nlinarith [sq_nonneg Y]
  have he : |(x - x') / 2| ≤ δ := by
    rw [hx, hx', abs_le]; constructor <;> linarith
  have hq := rpow_le_one_add_rpow_of_abs_le_δu hT hδ he
  set W : ℝ := 1 + ‖t‖ + |z.im| with hW
  have hW0 : 0 ≤ W := by positivity
  have htim : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
  have hY2 : Y ^ 2 ≤ (‖t‖ + |z.im|) ^ 2 := by
    rw [← sq_abs Y]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hY, abs_div, abs_two]
    have := abs_add_le z.im t.im
    have := abs_nonneg z.im
    have := abs_nonneg (z.im + t.im)
    linarith
  have hx'1 : x' ≤ 1 := by rw [hx']; linarith
  have hx'0 : 0 ≤ x' := by rw [hx']; linarith
  have hU : 1 + (x' ^ 2 + Y ^ 2) ≤ 2 * W ^ 2 := by
    rw [hW]
    nlinarith [norm_nonneg t, abs_nonneg z.im]
  have hU' : (1 + (x' ^ 2 + Y ^ 2)) ^ δ ≤ 2 * W ^ (2 * δ) :=
    (Real.rpow_le_rpow (by positivity) hU hδ0).trans (two_mul_sq_rpow_le_δu hW0 hδ)
  rw [norm_div] at hG
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_div, norm_mul, norm_mul, eA, eB,
    mul_div_mul_comm]
  calc _ ≤ 2 * (C₀ * (65 ^ (1 / 4 : ℝ) * (2 * W ^ (2 * δ)))) := by
        refine mul_le_mul hπ (hG.trans (mul_le_mul_of_nonneg_left (hq.trans
          (mul_le_mul_of_nonneg_left hU' (by positivity))) hC₀.le)) (by positivity) (by norm_num)
    _ = _ := by ring

/-- The quotient of the complex gamma factors of a complex place, uniformly in the exponent and
the weight: for `|Re z - 1/2| ≤ δ` with `0 ≤ δ ≤ 1/4`, `Re t = 0` and every `n`,
`|Γ_ℂ(z + t + n/2) / Γ_ℂ(1 - z - t + n/2)| ≤ 6 · 65^{1/4} C₀ (1 + |t| + n + |Im z|)^{2δ}`. -/
private theorem norm_Gammaℂ_div_le_δu {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hΓ : ∀ x x' y : ℝ, 1 / 8 ≤ x → 1 / 8 ≤ x' → |x - x'| ≤ 1 / 2 →
      ‖Complex.Gamma ⟨x, y⟩ / Complex.Gamma ⟨x', y⟩‖ ≤ C₀ * (x' ^ 2 + y ^ 2) ^ ((x - x') / 2))
    {z t : ℂ} (ht : t.re = 0) (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hz : |z.re - 1 / 2| ≤ δ) :
    ‖(Complex.Gammaℂ (z + t + n / 2) / 2) / (Complex.Gammaℂ (1 - z + -t + n / 2) / 2)‖ ≤
      6 * 65 ^ (1 / 4 : ℝ) * C₀ * (1 + ‖t‖ + n + |z.im|) ^ (2 * δ) := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have h0 : 1 / 4 ≤ z.re := by linarith
  have h1 : z.re ≤ 3 / 4 := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x : ℝ := z.re + n / 2 with hx
  set x' : ℝ := 1 - z.re + n / 2 with hx'
  set Y : ℝ := z.im + t.im with hY
  have eA : z + t + n / 2 = ⟨x, Y⟩ := by
    apply Complex.ext <;> simp [hx, hY, ht]
  have eB : ‖Complex.Gamma (1 - z + -t + n / 2)‖ = ‖Complex.Gamma ⟨x', Y⟩‖ := by
    have e1 : 1 - z + -t + n / 2 = ⟨x', -Y⟩ := by
      apply Complex.ext <;> simp [hx', hY, ht]; ring
    have e2 : (⟨x', -Y⟩ : ℂ) = (starRingEnd ℂ) ⟨x', Y⟩ := by
      apply Complex.ext <;> simp
    rw [e1, e2, Complex.Gamma_conj, Complex.norm_conj]
  have h2π : 0 < 2 * Real.pi := by positivity
  have hπ : ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(⟨x, Y⟩ : ℂ))‖ /
      ‖((2 * Real.pi : ℝ) : ℂ) ^ (-(1 - z + -t + n / 2))‖ ≤ 3 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h2π, Complex.norm_cpow_eq_rpow_re_of_pos h2π,
      ← Real.rpow_sub h2π]
    have hre : (-(⟨x, Y⟩ : ℂ)).re - (-(1 - z + -t + n / 2)).re = 1 - 2 * z.re := by
      simp [ht, hx]
      ring
    rw [hre]
    calc (2 * Real.pi) ^ (1 - 2 * z.re) ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ ≤ 9 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow h2π.le (by linarith [Real.pi_lt_four]) (by norm_num)
      _ = 3 := by
          rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hG := hΓ x x' Y (by rw [hx]; linarith) (by rw [hx']; linarith)
    (by rw [hx, hx', abs_le]; constructor <;> linarith)
  have hT : 1 / 64 ≤ x' ^ 2 + Y ^ 2 := by
    have : 1 / 8 ≤ x' := by rw [hx']; linarith
    nlinarith [sq_nonneg Y]
  have he : |(x - x') / 2| ≤ δ := by
    rw [hx, hx', abs_le]; constructor <;> linarith
  have hq := rpow_le_one_add_rpow_of_abs_le_δu hT hδ he
  set W : ℝ := 1 + ‖t‖ + n + |z.im| with hW
  have hW0 : 0 ≤ W := by positivity
  have htim : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
  have hYa : |Y| ≤ ‖t‖ + |z.im| := by
    rw [hY]
    have := abs_add_le z.im t.im
    linarith
  have hY2 : Y ^ 2 ≤ (‖t‖ + |z.im|) ^ 2 := by
    rw [← sq_abs Y]
    exact pow_le_pow_left₀ (abs_nonneg _) hYa 2
  have hx'1 : x' ≤ 1 + n := by rw [hx']; linarith
  have hx'0 : 0 ≤ x' := by rw [hx']; linarith
  have hU : 1 + (x' ^ 2 + Y ^ 2) ≤ 2 * W ^ 2 := by
    rw [hW]
    nlinarith [norm_nonneg t, abs_nonneg z.im, mul_le_mul hx'1 hx'1 hx'0 (by linarith)]
  have hU' : (1 + (x' ^ 2 + Y ^ 2)) ^ δ ≤ 2 * W ^ (2 * δ) :=
    (Real.rpow_le_rpow (by positivity) hU hδ0).trans (two_mul_sq_rpow_le_δu hW0 hδ)
  have hform (s : ℂ) : Complex.Gammaℂ s / 2 = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s := by
    rw [Complex.Gammaℂ_def]
    push_cast
    ring
  rw [norm_div] at hG
  rw [hform, hform, eA, norm_div, norm_mul, norm_mul, eB, mul_div_mul_comm]
  calc _ ≤ 3 * (C₀ * (65 ^ (1 / 4 : ℝ) * (2 * W ^ (2 * δ)))) := by
        refine mul_le_mul hπ (hG.trans (mul_le_mul_of_nonneg_left (hq.trans
          (mul_le_mul_of_nonneg_left hU' (by positivity))) hC₀.le)) (by positivity) (by norm_num)
    _ = _ := by ring

/-! ### Local bounds, uniform in the character -/

/-- At an archimedean place the quotient of the Euler factors of the chart at `z` and of the dual
chart at `1 - z` is at most a constant times `(1 + R + |Im z|)^{2δ}` on the strip
`|Re z - 1/2| ≤ δ`, `0 ≤ δ ≤ 1/4`, for every unitary character whose exponent (and weight) is at
most `R`. -/
private theorem exists_infinite_euler_ratio_le_δu (w : InfinitePlace F) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ),
      (∀ (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ z : ℂ, |z.re - 1 / 2| ≤ δ →
        ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ) z))‖ /
          ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ⁻¹) (1 - z)))‖ ≤
        C * (1 + R + |z.im|) ^ (2 * δ) := by
  obtain ⟨C₀, hC₀, hΓ⟩ := exists_norm_Gamma_mk_div_Gamma_mk_le
  refine ⟨6 * 65 ^ (1 / 4 : ℝ) * C₀, by positivity, fun χ R hR hC z hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_infiniteInsertion_chart_u (S := S) w
  have hinv : (χ⁻¹).comp i = (χ.comp i)⁻¹ := ContinuousMonoidHom.ext fun _ ↦ rfl
  by_cases hw : w.IsReal
  · obtain ⟨t, a, ht, hsh⟩ := real_unitary_shape_u w hw (χ.comp i)
    have hsh' := real_inv_shape_u w hw (χ.comp i) t a hsh
    have h00 := real_chart_shape_u w hw _ t a hsh 0
    simp only [zero_add] at h00
    have htR : ‖t‖ ≤ R := hR hw t a (by rw [hi χ 0]; exact h00)
    rw [hi χ z]
    erw [hi χ⁻¹ (1 - z)]
    rw [hinv, real_euler_of_shape_u w hw _ _ _ (real_chart_shape_u w hw _ t a hsh z),
      real_euler_of_shape_u w hw _ _ _ (real_chart_shape_u w hw _ (-t) a hsh' (1 - z)),
      ← norm_div]
    have hb := norm_Gammaℝ_div_le_δu hC₀ hΓ ht (a := a.val) (Nat.le_of_lt_succ a.isLt) hδ0 hδ hz
    refine hb.trans ?_
    have hW : 1 + ‖t‖ + |z.im| ≤ 1 + R + |z.im| := by linarith
    have hX : 0 ≤ 65 ^ (1 / 4 : ℝ) * C₀ := by positivity
    exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow (by positivity) hW (by linarith))
      (by positivity) (by positivity)
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    obtain ⟨t, r, ht, hsh⟩ := complex_unitary_shape_u w hc (χ.comp i)
    have hsh' := complex_inv_shape_u w hc (χ.comp i) t r hsh
    have h00 := complex_chart_shape_u w hc _ t r hsh 0
    simp only [zero_add] at h00
    have htR : ‖t‖ + |(r : ℝ)| ≤ R := hC hc t r (by rw [hi χ 0]; exact h00)
    rw [hi χ z]
    erw [hi χ⁻¹ (1 - z)]
    rw [hinv, complex_euler_of_shape_u w hc _ _ _ (complex_chart_shape_u w hc _ t r hsh z),
      complex_euler_of_shape_u w hc _ _ _
        (complex_chart_shape_u w hc _ (-t) (-r) hsh' (1 - z)), Int.natAbs_neg, ← norm_div]
    have hb := norm_Gammaℂ_div_le_δu hC₀ hΓ ht r.natAbs hδ0 hδ hz
    have hn : ((r.natAbs : ℕ) : ℝ) = |(r : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    refine hb.trans ?_
    have hW : 1 + ‖t‖ + (r.natAbs : ℝ) + |z.im| ≤ 1 + R + |z.im| := by rw [hn]; linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hW (by linarith))
      (by positivity)

/-- If the restriction of a unitary chart to a finite place is the unitary character `η₀`
twisted by `|·|^{iτ}`, the restriction of the chart at `z` is the chart of `η₀` at `z + iτ`. -/
private theorem sLocalFiniteRestriction_chart_eq_u (v : S) (χ : PontryaginDual Jₛ)
    (η₀ : PontryaginDual (v.val.adicCompletion F)ˣ) (τ : ℝ)
    (h : sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) (z : ℂ) :
    sLocalFiniteRestriction v (chartₛ(χ) z) = chart𝔭[v.val, η₀] (z + (τ : ℂ) * I) := by
  obtain ⟨i, hi⟩ := exists_finiteInsertion_chart_u (S := S) v
  rw [hi χ z]
  rw [hi χ 0] at h
  ext1 g
  have hg := DFunLike.congr_fun h g
  have hne : (modℂ[m𝔭(v.val), g]) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (m𝔭(v.val) g).ne_zero)
  change (((χ.comp i) g : Circle) : ℂ) * (modℂ[m𝔭(v.val), g]) ^ (0 : ℂ) =
    ((η₀ g : Circle) : ℂ) * (modℂ[m𝔭(v.val), g]) ^ ((τ : ℂ) * I) at hg
  change (((χ.comp i) g : Circle) : ℂ) * (modℂ[m𝔭(v.val), g]) ^ z =
    ((η₀ g : Circle) : ℂ) * (modℂ[m𝔭(v.val), g]) ^ (z + (τ : ℂ) * I)
  rw [Complex.cpow_zero, mul_one] at hg
  rw [hg, Complex.cpow_add _ _ hne]
  ring

/-- At a finite place the epsilon factor is bounded on the strip `1/4 ≤ Re z ≤ 3/4`, uniformly
over the unramified twists of one unitary character `η₀`. -/
private theorem exists_norm_finiteEpsilon_le_u (v : S)
    (η₀ : PontryaginDual (v.val.adicCompletion F)ˣ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (τ : ℝ),
      sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I) →
      ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ 3 / 4 →
        ‖finiteLocalEpsilonFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) z))‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_finiteLocalEpsilonFactor_chart_le v.val η₀ (1 / 4) (3 / 4)
  refine ⟨max C 0, le_max_right _ _, fun χ τ h z h0 h1 ↦ ?_⟩
  rw [sLocalFiniteRestriction_chart_eq_u v χ η₀ τ h z]
  exact (hC _ (by simpa using h0) (by simpa using h1)).trans (le_max_left _ _)

/-- At a finite place the quotient of the Euler factors of the chart at `z` and of the dual chart
at `1 - z` is bounded on the strip `1/4 ≤ Re z ≤ 3/4`, uniformly in the character. -/
private theorem finite_euler_ratio_le_u (v : S) (χ : PontryaginDual Jₛ) (z : ℂ)
    (h0 : 1 / 4 ≤ z.re) (h1 : z.re ≤ 3 / 4) :
    ‖finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) z))‖ /
      ‖finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ⁻¹) (1 - z)))‖ ≤
    (1 - (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (1 + (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hq1 : (1 : ℝ) < q(v.val) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hlt : (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
  obtain ⟨i, hi⟩ := exists_finiteInsertion_chart_u (S := S) v
  rw [hi χ z]
  erw [hi χ⁻¹ (1 - z)]
  rw [div_eq_mul_inv, ← norm_inv]
  apply mul_le_mul
  · refine (norm_finiteLocalEulerFactor_chart_le v.val _ (by linarith)).trans ?_
    apply inv_anti₀ (sub_pos.mpr hlt)
    have : (q(v.val) : ℝ) ^ (-z.re) ≤ (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    linarith
  · refine (norm_inv_finiteLocalEulerFactor_chart_le v.val _ (1 - z)).trans ?_
    have hre : -(1 - z).re = z.re - 1 := by simp
    rw [hre]
    have : (q(v.val) : ℝ) ^ (z.re - 1) ≤ (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    linarith
  · exact norm_nonneg _
  · have := sub_pos.mpr hlt
    positivity

/-! ### The correcting factor on the strip -/

/-- Where the factorization `sLocalRhoFactor_eq_epsilon_mul` holds, the S-local correcting factor
on the strip `|Re z - 1/2| ≤ δ`, `0 ≤ δ ≤ 1/4`, is at most `C (1 + R + |Im z|)^{2δd}`, uniformly
over the characters whose finite components are unramified twists of members of `Φfin` and whose
archimedean parameters are at most `R`. -/
private theorem exists_rho_bound_δu
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ z : ℂ, |z.re - 1 / 2| ≤ δ →
        sLocalRhoFactor (chartₛ(χ) z) = sLocalEpsilonFactor (chartₛ(χ) z) *
          (sLocalHeckeL (chartₛ(χ) z) /
            sLocalHeckeL (dualQuasiCharacter (G := Jₛ) mₛ hmₛ (chartₛ(χ) z))) →
        ‖sLocalRhoFactor (chartₛ(χ) z)‖ ≤
          C * (1 + R + |z.im|) ^ (2 * δ * (Fintype.card (InfinitePlace F) : ℝ)) := by
  classical
  choose Cw hCw hbw using fun w : InfinitePlace F ↦
    exists_infinite_euler_ratio_le_δu (S := S) w hδ0 hδ
  choose Cε hCε hbε using fun (v : S) (η₀ : PontryaginDual (v.val.adicCompletion F)ˣ) ↦
    exists_norm_finiteEpsilon_le_u v η₀
  let Ce (v : S) : ℝ := ∑ η ∈ Φfin v, Cε v η
  have hCe (v : S) : 0 ≤ Ce v := Finset.sum_nonneg fun η _ ↦ hCε v η
  have hq1 (v : S) : (1 : ℝ) < q(v.val) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  let Q (v : S) : ℝ :=
    (1 - (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * (1 + (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)))
  have hQ (v : S) : 0 ≤ Q v := by
    have : (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (hq1 v) (by norm_num)
    have : 0 < 1 - (q(v.val) : ℝ) ^ (-(1 / 4 : ℝ)) := sub_pos.mpr this
    positivity
  have hCeP : 0 ≤ ∏ v, Ce v := Finset.prod_nonneg fun v _ ↦ hCe v
  have hCwP : 0 ≤ ∏ w, Cw w := Finset.prod_nonneg fun w _ ↦ hCw w
  have hQP : 0 ≤ ∏ v, Q v := Finset.prod_nonneg fun v _ ↦ hQ v
  refine ⟨(∏ v, Ce v) * ((∏ w, Cw w) * ∏ v, Q v), by positivity, ?_⟩
  intro χ R hR hfin hreal hcplx z hz heq
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have h0 : 1 / 4 ≤ z.re := by linarith
  have h1 : z.re ≤ 3 / 4 := by linarith
  rw [heq, dual_sLocal_chart_u, sLocalEpsilonFactor, sLocalHeckeL, sLocalHeckeL, norm_mul,
    norm_div, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod, norm_prod, norm_prod, norm_prod,
    norm_prod, Finset.prod_eq_one (fun w _ ↦ norm_infiniteLocalEpsilonFactor w _), one_mul,
    mul_div_mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  set W : ℝ := 1 + R + |z.im| with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hW : ∏ w, ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ) z))‖ /
        ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ⁻¹) (1 - z)))‖ ≤
      (∏ w, Cw w) * W ^ (2 * δ * (Fintype.card (InfinitePlace F) : ℝ)) := by
    calc _ ≤ ∏ w, (Cw w * W ^ (2 * δ)) :=
          Finset.prod_le_prod₀ (fun w _ ↦ by positivity)
            (fun w _ ↦ hbw w χ R (fun hw ↦ hreal w hw) (fun hw ↦ hcplx w hw) z hz)
      _ = (∏ w, Cw w) * W ^ (2 * δ * (Fintype.card (InfinitePlace F) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
            ← Real.rpow_mul hW0]
  have hE : ∏ v : S,
      ‖finiteLocalEpsilonFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) z))‖ ≤
        ∏ v, Ce v :=
    Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) (fun v _ ↦ by
      obtain ⟨η₀, hη, τ, hτ⟩ := hfin v
      exact (hbε v η₀ χ τ hτ z h0 h1).trans (Finset.single_le_sum (fun η _ ↦ hCε v η) hη))
  have hV : ∏ v : S,
      ‖finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) z))‖ /
        ‖finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ⁻¹) (1 - z)))‖ ≤
      ∏ v, Q v :=
    Finset.prod_le_prod₀ (fun v _ ↦ by positivity)
      (fun v _ ↦ finite_euler_ratio_le_u v χ z h0 h1)
  calc _ ≤ (∏ v, Ce v) * (((∏ w, Cw w) * W ^ (2 * δ * (Fintype.card (InfinitePlace F) : ℝ))) *
        ∏ v, Q v) :=
        mul_le_mul hE (mul_le_mul hW hV (Finset.prod_nonneg fun v _ ↦ by positivity)
          (by positivity)) (by positivity) hCeP
    _ = _ := by ring

/-- The bound of `exists_rho_bound_δu` on the open strip `|Re z - 1/2| < δ`, where the
factorization holds off a discrete set and the correcting factor is continuous. -/
private theorem exists_norm_sLocalRhoFactor_le_δu
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ z : ℂ, |z.re - 1 / 2| < δ →
        ‖sLocalRhoFactor (chartₛ(χ) z)‖ ≤
          C * (1 + R + |z.im|) ^ (2 * δ * (Fintype.card (InfinitePlace F) : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_rho_bound_δu Φfin hδ0 hδ
  refine ⟨C, hC, fun χ R hR hfin hreal hcplx z hz ↦ ?_⟩
  set d : ℝ := 2 * δ * (Fintype.card (InfinitePlace F) : ℝ)
  let B : ℂ → ℝ := fun y ↦ C * (1 + R + |y.im|) ^ d
  have hU : ∀ᶠ y in 𝓝 z, |y.re - 1 / 2| < δ :=
    (continuous_abs.comp (Complex.continuous_re.sub continuous_const)).continuousAt.eventually_lt
      continuousAt_const hz
  have hgood := (sLocalRhoFactor_eq_epsilon_mul (S := S) χ).filter_mono (nhdsNE_le_codiscrete z)
  have hev : ∀ᶠ y in 𝓝[≠] z, ‖sLocalRhoFactor (chartₛ(χ) y)‖ ≤ B y := by
    filter_upwards [hgood, nhdsWithin_le_nhds hU] with y hy hyU
    exact hb χ R hR hfin hreal hcplx y hyU.le hy
  have hzpos : 0 < z.re := by linarith [(abs_lt.mp hz).1]
  have hA : AnalyticOnNhd ℂ (fun y ↦ sLocalRhoFactor (chartₛ(χ) y)) (Complex.re ⁻¹' Ioi 0) := by
    simpa only [iteratedDeriv_zero] using sLocalRhoFactor_iteratedDeriv_analyticOn χ 0
  have hρ : ContinuousAt (fun y ↦ ‖sLocalRhoFactor (chartₛ(χ) y)‖) z :=
    (hA z hzpos).continuousAt.norm
  have hB : ContinuousAt B z := by
    apply continuousAt_const.mul
    exact (continuousAt_const.add
      (continuous_abs.comp Complex.continuous_im).continuousAt).rpow_const (Or.inr (by positivity))
  exact le_of_tendsto_of_tendsto (hρ.tendsto.mono_left nhdsWithin_le_nhds)
    (hB.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- The bound of `exists_norm_sLocalRhoFactor_le_δu` on the open strip `1/4 < Re z < 3/4`. -/
private theorem exists_norm_sLocalRhoFactor_le_u
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ z : ℂ, 1 / 4 < z.re → z.re < 3 / 4 →
        ‖sLocalRhoFactor (chartₛ(χ) z)‖ ≤
          C * (1 + R + |z.im|) ^ ((Fintype.card (InfinitePlace F) : ℝ) / 2) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_sLocalRhoFactor_le_δu Φfin (δ := 1 / 4) (by norm_num) le_rfl
  refine ⟨C, hC, fun χ R hR hfin hreal hcplx z h0 h1 ↦ ?_⟩
  have h := hb χ R hR hfin hreal hcplx z (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rwa [show 2 * (1 / 4 : ℝ) * (Fintype.card (InfinitePlace F) : ℝ) =
    (Fintype.card (InfinitePlace F) : ℝ) / 2 by ring] at h

/-- Paper: Proposition 3.3.1.5(3), (3.3.1.11), p. 132, on the critical line, uniformly in the
character. Let `Φfin v` be a finite set of unitary characters of the units of the completion at
each `v ∈ S`, and `k : ℕ`. There is `C ≥ 0` such that for every unitary character `χ` of the
S-idele class group and every `R ≥ 0` with
* the restriction of `χ` to each `v ∈ S` equal to a member of `Φfin v` twisted by `|·|^{iτ}`,
* every exponent `t` of the restriction of `χ` to a real place satisfying `|t| ≤ R`, and
* every exponent `t` and weight `n` of the restriction to a complex place satisfying
  `|t| + |n| ≤ R`,
the `k`th derivative of the Tate phase `ξ ↦ ρ_S(χ |·|^{1/2 - 2πiξ})` satisfies
`|∂^k phase(ξ)| ≤ C (1 + R + |ξ|)^{d/2}` for all real `ξ`, where `d` is the number of infinite
places.
Reconstruction: the paper bounds the derivatives for one character (with a constant depending on
it). Summing the projection defects of Theorem 12.4.1.1 over the angular types of a test (#7354)
needs the dependence on the character, which is polynomial in its archimedean parameters. -/
theorem exists_norm_iteratedDeriv_criticalPhase_le_uniform
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ ξ : ℝ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤
        C * (1 + R + |ξ|) ^ ((Fintype.card (InfinitePlace F) : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_sLocalRhoFactor_le_u Φfin
  set d : ℝ := (Fintype.card (InfinitePlace F) : ℝ) / 2 with hd
  have hd0 : 0 ≤ d := by positivity
  refine ⟨(2 * Real.pi) ^ k * (k.factorial * (C₀ * 8 ^ d) / (1 / 8) ^ k), by positivity, ?_⟩
  intro χ R hR hfin hreal hcplx ξ
  rw [iteratedDeriv_criticalPhase_u]
  set c : ℂ := -(2 * Real.pi : ℂ) * I with hc
  let f : ℂ → ℂ := fun z ↦ sLocalRhoFactor (chartₛ(χ) z)
  set p : ℂ := (1 / 2 : ℂ) + c * (ξ : ℂ) with hp
  have hpre : p.re = 1 / 2 := by simp [hp, hc]
  have hpim : p.im = -(2 * Real.pi * ξ) := by simp [hp, hc]
  have hA : AnalyticOnNhd ℂ f (Complex.re ⁻¹' Ioi 0) := by
    simpa only [iteratedDeriv_zero] using sLocalRhoFactor_iteratedDeriv_analyticOn χ 0
  have hsub : Metric.closedBall p (1 / 8) ⊆ Complex.re ⁻¹' Ioi (0 : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h := (Complex.abs_re_le_norm (w - p)).trans hw
    rw [Complex.sub_re, hpre, abs_le] at h
    show 0 < w.re
    linarith
  have hD : DiffContOnCl ℂ f (Metric.ball p (1 / 8)) := hA.differentiableOn.diffContOnCl_ball hsub
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hW1 : (0 : ℝ) ≤ 1 + R + |ξ| := by positivity
  have hsphere : ∀ w ∈ Metric.sphere p (1 / 8), ‖f w‖ ≤ C₀ * 8 ^ d * (1 + R + |ξ|) ^ d := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - p)).trans hw.le
    have him := (Complex.abs_im_le_norm (w - p)).trans hw.le
    rw [Complex.sub_re, hpre, abs_le] at hre
    rw [Complex.sub_im, hpim] at him
    have hwim : |w.im| ≤ 2 * Real.pi * |ξ| + 1 / 8 := by
      have := abs_sub_abs_le_abs_sub w.im (-(2 * Real.pi * ξ))
      rw [abs_neg, abs_mul, abs_of_pos hpi] at this
      linarith
    have hbw := hb χ R hR hfin hreal hcplx w (by linarith) (by linarith)
    have hle : 1 + R + |w.im| ≤ 8 * (1 + R + |ξ|) := by
      nlinarith [Real.pi_lt_four, abs_nonneg ξ]
    calc ‖f w‖ ≤ C₀ * (1 + R + |w.im|) ^ d := hbw
      _ ≤ C₀ * (8 * (1 + R + |ξ|)) ^ d :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hd0) hC₀
      _ = C₀ * 8 ^ d * (1 + R + |ξ|) ^ d := by
          rw [Real.mul_rpow (by norm_num) hW1]
          ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0 : ℝ) < 1 / 8) hD hsphere
  have hnc : ‖c‖ = 2 * Real.pi := by
    rw [hc, norm_mul, norm_neg, Complex.norm_I, mul_one]
    exact_mod_cast Real.norm_of_nonneg hpi.le
  change ‖c ^ k * iteratedDeriv k f p‖ ≤ _
  rw [norm_mul, norm_pow, hnc]
  calc (2 * Real.pi) ^ k * ‖iteratedDeriv k f p‖
      ≤ (2 * Real.pi) ^ k * (k.factorial * (C₀ * 8 ^ d * (1 + R + |ξ|) ^ d) / (1 / 8) ^ k) :=
        mul_le_mul_of_nonneg_left hcauchy (by positivity)
    _ = _ := by ring

/-- Paper: Proposition 3.3.1.5(3), (3.3.1.11), p. 132, on the critical line, uniformly in the
character, with an arbitrarily small exponent. Let `Φfin v` be a finite set of unitary characters
of the units of the completion at each `v ∈ S`, `k : ℕ` and `ε > 0`. There is `C ≥ 0` such that
for every unitary character `χ` of the S-idele class group and every `R ≥ 0` satisfying the
hypotheses of `exists_norm_iteratedDeriv_criticalPhase_le_uniform`, the `k`th derivative of the
Tate phase satisfies `|∂^k phase(ξ)| ≤ C (1 + R + |ξ|)^ε` for all real `ξ`.
Reconstruction: as for `exists_norm_iteratedDeriv_criticalPhase_le_uniform`. The row bounds of the
projection defect need an exponent below `1/2`, since their inputs have one derivative only. The
proof is the same on the strip `|Re z - 1/2| ≤ δ`, where the correcting factor is at most a
constant times `(1 + R + |Im z|)^{2δd}`, with Cauchy's estimate on discs of radius `δ/2` and
`2δd ≤ ε`. -/
theorem exists_norm_iteratedDeriv_criticalPhase_le_uniform_rpow
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ ξ : ℝ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤ C * (1 + R + |ξ|) ^ ε := by
  set n : ℝ := (Fintype.card (InfinitePlace F) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set δ : ℝ := min (1 / 4) (ε / (2 * (n + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ : δ ≤ 1 / 4 := min_le_left _ _
  set a : ℝ := 2 * δ * n with ha
  have ha0 : 0 ≤ a := by positivity
  have haε : a ≤ ε := by
    have h1 : δ ≤ ε / (2 * (n + 1)) := min_le_right _ _
    have h2 : δ * (2 * (n + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_sLocalRhoFactor_le_δu Φfin hδ0.le hδ
  refine ⟨(2 * Real.pi) ^ k * (k.factorial * (C₀ * 8 ^ a) / (δ / 2) ^ k), by positivity, ?_⟩
  intro χ R hR hfin hreal hcplx ξ
  rw [iteratedDeriv_criticalPhase_u]
  set c : ℂ := -(2 * Real.pi : ℂ) * I with hc
  let f : ℂ → ℂ := fun z ↦ sLocalRhoFactor (chartₛ(χ) z)
  set p : ℂ := (1 / 2 : ℂ) + c * (ξ : ℂ) with hp
  have hpre : p.re = 1 / 2 := by simp [hp, hc]
  have hpim : p.im = -(2 * Real.pi * ξ) := by simp [hp, hc]
  have hA : AnalyticOnNhd ℂ f (Complex.re ⁻¹' Ioi 0) := by
    simpa only [iteratedDeriv_zero] using sLocalRhoFactor_iteratedDeriv_analyticOn χ 0
  have hsub : Metric.closedBall p (δ / 2) ⊆ Complex.re ⁻¹' Ioi (0 : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h := (Complex.abs_re_le_norm (w - p)).trans hw
    rw [Complex.sub_re, hpre, abs_le] at h
    show 0 < w.re
    linarith
  have hD : DiffContOnCl ℂ f (Metric.ball p (δ / 2)) :=
    hA.differentiableOn.diffContOnCl_ball hsub
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hW1 : (1 : ℝ) ≤ 1 + R + |ξ| := by linarith [abs_nonneg ξ]
  have hsphere : ∀ w ∈ Metric.sphere p (δ / 2), ‖f w‖ ≤ C₀ * 8 ^ a * (1 + R + |ξ|) ^ a := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - p)).trans hw.le
    have him := (Complex.abs_im_le_norm (w - p)).trans hw.le
    rw [Complex.sub_re, hpre] at hre
    rw [Complex.sub_im, hpim] at him
    have hwim : |w.im| ≤ 2 * Real.pi * |ξ| + 1 / 8 := by
      have := abs_sub_abs_le_abs_sub w.im (-(2 * Real.pi * ξ))
      rw [abs_neg, abs_mul, abs_of_pos hpi] at this
      linarith
    have hbw := hb χ R hR hfin hreal hcplx w (by linarith)
    have hle : 1 + R + |w.im| ≤ 8 * (1 + R + |ξ|) := by
      nlinarith [Real.pi_lt_four, abs_nonneg ξ]
    calc ‖f w‖ ≤ C₀ * (1 + R + |w.im|) ^ a := hbw
      _ ≤ C₀ * (8 * (1 + R + |ξ|)) ^ a :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ha0) hC₀
      _ = C₀ * 8 ^ a * (1 + R + |ξ|) ^ a := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by positivity : (0 : ℝ) < δ / 2) hD hsphere
  have hnc : ‖c‖ = 2 * Real.pi := by
    rw [hc, norm_mul, norm_neg, Complex.norm_I, mul_one]
    exact_mod_cast Real.norm_of_nonneg hpi.le
  have hε' : (1 + R + |ξ|) ^ a ≤ (1 + R + |ξ|) ^ ε := Real.rpow_le_rpow_of_exponent_le hW1 haε
  change ‖c ^ k * iteratedDeriv k f p‖ ≤ _
  rw [norm_mul, norm_pow, hnc]
  calc (2 * Real.pi) ^ k * ‖iteratedDeriv k f p‖
      ≤ (2 * Real.pi) ^ k * (k.factorial * (C₀ * 8 ^ a * (1 + R + |ξ|) ^ a) / (δ / 2) ^ k) :=
        mul_le_mul_of_nonneg_left hcauchy (by positivity)
    _ ≤ (2 * Real.pi) ^ k * (k.factorial * (C₀ * 8 ^ a * (1 + R + |ξ|) ^ ε) / (δ / 2) ^ k) := by
        gcongr
    _ = _ := by ring

end UniformTatePhase

end RiemannMasullo
