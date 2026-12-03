module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_UniformDefectConstants
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle

/-!
# The parameters of the character extending an angular type

Row B5, character step, of the uniform domination of the projection defects over the angular types
in Theorem 12.4.1.1 (#7354). The bounds B4 hold uniformly over the characters `χ` of `Jₛ` whose
archimedean parameters are at most `R` (and whose finite parts lie in a fixed finite family). For
the character `χ₀` extending an angular type `ω` and trivial on the section, this file expresses
the archimedean parameters through `ω` along one-parameter subgroups.

* `exists_frequencies_archimedeanShape_le`. Let `γ_w(s)` be the class of `e^s` inserted at an
  archimedean place `w` and, at a complex place, `β_w(θ)` the class of `e^{iθ}`. Then
  `χ₀(γ_w(s)) = e^{i c_w s}` and `χ₀(β_w(θ)) = e^{i c'_w θ}` for real frequencies `c_w`, `c'_w`, and
  every archimedean shape exponent and weight of `χ₀` is bounded by `R = Σ_w (|c_w| + |c'_w|)`: the
  archimedean hypotheses of `exists_norm_iteratedDeriv_criticalPhase_le_uniform` hold with this `R`.
* `pontryaginDual_apply_eq_of_val_eq`. If `χ₀` restricts to `ω` on `J₁` and is trivial on the
  section `τ`, then `χ₀(g) = ω(k)` for `k = g τ(|g|)⁻¹ ∈ J₁`. So the frequencies are those of `ω`
  along the one-parameter subgroups `γ_w(s) τ(|γ_w(s)|)⁻¹` and `β_w(θ)` of `J₁`.
-/

@[expose] public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

section ArchimedeanParameters

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "classOf" => (QuotientGroup.mk : Iₛ → Jₛ)
local notation "modℂ[" m "," g "]" => (((m g : ℝ≥0) : ℝ) : ℂ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "eProd" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "eArch" => ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
local notation "archAt(" w ")" => fun x ↦
  classOf ((eProd).symm ((eArch).symm (@Pi.mulSingle _ _ _ (Classical.decEq _) w x), 1))
local notation "realModel(" hw ")" => InfinitePlace.Completion.ringEquivRealOfIsReal hw
local notation "complexModel(" hw ")" => InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
local notation "realShape[" hw "," c "," z "," a "]" => (∀ x : ℝˣ,
  c (Units.map (realModel(hw)).symm.toMonoidHom x) =
    (‖(x : ℝ)‖ : ℂ) ^ (z : ℂ) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ (a : Fin 2).val)
local notation "complexShape[" hw "," c "," z "," r "]" => (∀ x : ℂˣ,
  c (Units.map (complexModel(hw)).symm.toMonoidHom x) =
    ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z : ℂ) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ (r : ℤ))
local notation "expUnitℝ(" s ")" => (Units.mk0 (Real.exp s) (Real.exp_pos s).ne' : ℝˣ)
local notation "expUnitℂ(" z ")" => (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) : ℂˣ)
local notation "γℝ(" w "," hw "," s ")" =>
  archAt(w) (Units.map (realModel(hw)).symm.toMonoidHom expUnitℝ(s))
local notation "γℂ(" w "," hw "," s ")" =>
  archAt(w) (Units.map (complexModel(hw)).symm.toMonoidHom expUnitℂ((s : ℂ)))
local notation "βℂ(" w "," hw "," θ ")" =>
  archAt(w) (Units.map (complexModel(hw)).symm.toMonoidHom expUnitℂ((θ : ℂ) * I))

/-- A continuous homomorphism from the real line to the circle is `s ↦ e^{i c s}`. -/
private theorem exists_circle_eq_exp_mul (ψ : ℝ → Circle) (hψ : Continuous ψ)
    (hadd : ∀ s t, ψ (s + t) = ψ s * ψ t) :
    ∃ c : ℝ, ∀ s, (ψ s : ℂ) = Complex.exp (c * s * I) := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have he' (x : AddCircle (1 : ℝ)) : e x = AddCircle.toCircle x :=
    AddCircle.homeomorphCircle_apply one_ne_zero x
  have he (x y : AddCircle (1 : ℝ)) : e (x + y) = e x * e y := by
    rw [he', he', he', AddCircle.toCircle_add]
  let a : ℝ →+ AddCircle (1 : ℝ) :=
    { toFun := fun s ↦ e.symm (ψ s)
      map_zero' := by
        apply e.injective
        have h := hadd 0 0
        rw [add_zero] at h
        rw [e.apply_symm_apply, he', AddCircle.toCircle_zero]
        exact (mul_eq_left.mp h.symm)
      map_add' := fun s t ↦ by
        apply e.injective
        rw [he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, hadd] }
  obtain ⟨c, hc⟩ := exists_addCircle_coe_mul_eq a (e.symm.continuous.comp hψ)
  refine ⟨2 * Real.pi * c, fun s ↦ ?_⟩
  have h1 : ψ s = e (a s) := (e.apply_symm_apply (ψ s)).symm
  rw [h1, ← hc s]
  rw [he', AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- If `s ↦ e^{s a}` and `s ↦ e^{s b}` agree on the real line, then `a = b`. -/
private theorem eq_of_forall_exp_mul_eq {a b : ℂ}
    (h : ∀ s : ℝ, Complex.exp (s * a) = Complex.exp (s * b)) : a = b := by
  have hd (c : ℂ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * c)) c 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).cexp
    simpa using this
  have ha := hd a
  rw [funext h] at ha
  exact ha.unique (hd b)

/-- The archimedean insertion is a continuous homomorphism. -/
private theorem archAt_mul (w : InfinitePlace F) (x y : w.Completionˣ) :
    (archAt(w) (x * y) : Jₛ) = archAt(w) x * archAt(w) y :=
  (sLocalInfiniteInsertion_properties (S := S) w).2.1 x y

/-- The restriction of the unitary chart of `χ` at exponent `0` to an archimedean place is `χ`
composed with the insertion. -/
private theorem sLocalInfiniteRestriction_chart_zero (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (g : w.Completionˣ) :
    sLocalInfiniteRestriction w (chartₛ(χ) 0) g = (χ (archAt(w) g) : ℂ) := by
  change (χ (archAt(w) g) : ℂ) * (modℂ[mₛ, archAt(w) g]) ^ (0 : ℂ) = _
  rw [Complex.cpow_zero, mul_one]

/-- The frequency of a character along a one-parameter subgroup of an archimedean place. -/
private theorem exists_frequency_archAt (χ : PontryaginDual Jₛ) (w : InfinitePlace F)
    (u : ℝ → w.Completionˣ) (hu : Continuous u) (hadd : ∀ s t, u (s + t) = u s * u t) :
    ∃ c : ℝ, ∀ s, (χ (archAt(w) (u s)) : ℂ) = Complex.exp (c * s * I) :=
  exists_circle_eq_exp_mul (fun s ↦ χ (archAt(w) (u s)))
    (χ.continuous.comp ((sLocalInfiniteInsertion_properties (S := S) w).2.2.comp hu))
    fun s t ↦ by simp only [hadd, archAt_mul, map_mul]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The archimedean parameters of a unitary character of
`Jₛ` (row B5 of #7354). For every unitary character `χ₀` there are real frequencies `c_w`, `c'_w`
with `χ₀(γ_w(s)) = e^{i c_w s}` along the class `γ_w(s)` of `e^s` inserted at `w`, and, at a complex
place, `χ₀(β_w(θ)) = e^{i c'_w θ}` along the class of `e^{iθ}`, such that every exponent of the
real-place shape of `χ₀`, and every exponent and weight of its complex-place shape, are bounded by
`R = Σ_w (|c_w| + |c'_w|)`. These are the archimedean hypotheses of
`exists_norm_iteratedDeriv_criticalPhase_le_uniform` with this `R`.
Reconstruction: the paper does not track the dependence of its estimates on the character; the
frequencies are the derivatives of the angular type along one-parameter subgroups of the norm-one
group (`pontryaginDual_apply_eq_of_val_eq`). -/
theorem exists_frequencies_archimedeanShape_le (χ₀ : PontryaginDual Jₛ) :
    ∃ c c' : InfinitePlace F → ℝ,
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (s : ℝ),
        (χ₀ γℝ(w, hw, s) : ℂ) = Complex.exp (c w * s * I)) ∧
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (s : ℝ),
        (χ₀ γℂ(w, hw, s) : ℂ) = Complex.exp (c w * s * I)) ∧
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (θ : ℝ),
        (χ₀ βℂ(w, hw, θ) : ℂ) = Complex.exp (c' w * θ * I)) ∧
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ₀) 0), t, a] →
          ‖t‖ ≤ ∑ w', (|c w'| + |c' w'|)) ∧
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ₀) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ ∑ w', (|c w'| + |c' w'|)) := by
  classical
  have hexpℝ : Continuous fun s : ℝ ↦ expUnitℝ(s) :=
    Units.isEmbedding_val₀.continuous_iff.mpr Real.continuous_exp
  have hexpℂ (z : ℂ) : Continuous fun s : ℝ ↦ expUnitℂ((s : ℂ) * z) :=
    Units.isEmbedding_val₀.continuous_iff.mpr
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hfreq (w : InfinitePlace F) : ∃ c c' : ℝ,
      (∀ (hw : w.IsReal) (s : ℝ), (χ₀ γℝ(w, hw, s) : ℂ) = Complex.exp (c * s * I)) ∧
      (∀ (hw : w.IsComplex) (s : ℝ), (χ₀ γℂ(w, hw, s) : ℂ) = Complex.exp (c * s * I)) ∧
      (∀ (hw : w.IsComplex) (θ : ℝ), (χ₀ βℂ(w, hw, θ) : ℂ) = Complex.exp (c' * θ * I)) := by
    by_cases hw : w.IsReal
    · obtain ⟨c, hc⟩ := exists_frequency_archAt χ₀ w
        (fun s ↦ Units.map (realModel(hw)).symm.toMonoidHom expUnitℝ(s))
        (((InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous.units_map
          _).comp hexpℝ)
        (fun s t ↦ by rw [← map_mul]; congr 1; ext; simp [Real.exp_add])
      exact ⟨c, 0, fun _ ↦ hc, fun hc' ↦ absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr
        hc'), fun hc' ↦ absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc')⟩
    · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      have hcont := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
      obtain ⟨c, hc⟩ := exists_frequency_archAt χ₀ w
        (fun s ↦ Units.map (complexModel(hwc)).symm.toMonoidHom expUnitℂ((s : ℂ) * 1))
        ((hcont.units_map _).comp (hexpℂ 1))
        (fun s t ↦ by rw [← map_mul]; congr 1; ext; simp [Complex.exp_add])
      obtain ⟨c', hc'⟩ := exists_frequency_archAt χ₀ w
        (fun θ ↦ Units.map (complexModel(hwc)).symm.toMonoidHom expUnitℂ((θ : ℂ) * I))
        ((hcont.units_map _).comp (hexpℂ I))
        (fun s t ↦ by rw [← map_mul]; congr 1; ext; simp [add_mul, Complex.exp_add])
      exact ⟨c, c', fun h ↦ absurd h hw, fun _ s ↦ by simpa using hc s, fun _ ↦ hc'⟩
  choose c c' hc using hfreq
  have hR (w : InfinitePlace F) : |c w| + |c' w| ≤ ∑ w', (|c w'| + |c' w'|) :=
    Finset.single_le_sum (f := fun w' ↦ |c w'| + |c' w'|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ w)
  refine ⟨c, c', fun w ↦ (hc w).1, fun w ↦ (hc w).2.1, fun w ↦ (hc w).2.2, ?_, ?_⟩
  · intro w hw t a hsh
    have ht : t = c w * I := by
      refine eq_of_forall_exp_mul_eq fun s ↦ ?_
      have h1 := hsh expUnitℝ(s)
      rw [sLocalInfiniteRestriction_chart_zero, (hc w).1 hw s] at h1
      have hpos : (0 : ℝ) < Real.exp s := Real.exp_pos s
      have h2 : ((‖Real.exp s‖ : ℝ) : ℂ) ^ t = Complex.exp (s * t) := by
        rw [Real.norm_of_nonneg hpos.le, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hpos.le, Real.log_exp,
          mul_comm]
      simp only [Units.val_mk0, hpos, ite_true, one_pow, mul_one, h2] at h1
      rw [← h1]
      congr 1
      ring
    rw [ht, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hR w)
  · intro w hw t r hsh
    have ht : 2 * t = c w * I := by
      refine eq_of_forall_exp_mul_eq fun s ↦ ?_
      have h1 := hsh expUnitℂ((s : ℂ))
      rw [sLocalInfiniteRestriction_chart_zero, (hc w).2.1 hw s] at h1
      have hn : ‖Complex.exp (s : ℂ)‖ = Real.exp s := by
        rw [Complex.norm_exp, Complex.ofReal_re]
      have h2 : (((‖Complex.exp (s : ℂ)‖ ^ 2 : ℝ)) : ℂ) ^ t = Complex.exp (s * (2 * t)) := by
        rw [hn, ← Real.exp_nat_mul, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
          ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        push_cast
        ring_nf
      have h3 : Complex.exp (s : ℂ) / ((‖Complex.exp (s : ℂ)‖ : ℝ) : ℂ) = 1 := by
        rw [hn, Complex.ofReal_exp, div_self (Complex.exp_ne_zero _)]
      simp only [Units.val_mk0, h2, h3, one_zpow, mul_one] at h1
      rw [← h1]
      congr 1
      ring
    have hr : (r : ℂ) * I = c' w * I := by
      refine eq_of_forall_exp_mul_eq fun θ ↦ ?_
      have h1 := hsh expUnitℂ((θ : ℂ) * I)
      rw [sLocalInfiniteRestriction_chart_zero, (hc w).2.2 hw θ] at h1
      have hn : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      simp only [Units.val_mk0, hn, one_pow, Complex.ofReal_one, Complex.one_cpow, one_mul,
        div_one] at h1
      rw [← Complex.exp_int_mul] at h1
      calc Complex.exp (θ * (r * I)) = Complex.exp (r * (θ * I)) := by ring_nf
        _ = Complex.exp (c' w * θ * I) := h1.symm
        _ = _ := by ring_nf
    have hr' : (r : ℝ) = c' w := by
      have := congrArg Complex.im hr
      simpa using this
    have ht' : ‖t‖ = |c w| / 2 := by
      have h := congrArg (fun z : ℂ ↦ ‖z‖) ht
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat] at h
      linarith
    rw [ht', hr']
    have := hR w
    have := abs_nonneg (c w)
    linarith

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The extension of an angular type (row B5 of #7354). If
`χ₀` restricts to `ω` on the norm-one group `J₁` and is trivial on the section `τ`, then
`χ₀(g) = ω(k)` for every `g ∈ Jₛ` and `k ∈ J₁` with `k = g τ(|g|)⁻¹`. -/
theorem pontryaginDual_apply_eq_of_val_eq (τ : ℝ≥0ˣ →ₜ* Iₛ) {χ₀ : PontryaginDual Jₛ}
    {ω : PontryaginDual J₁}
    (hχ₀ : χ₀.comp include₁ = ω) (hsec : ∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) (g : Jₛ)
    (k : J₁) (hk : k.val = g * (QuotientGroup.mk (τ (sIdeleQuotientNorm F S g)) : Jₛ)⁻¹) :
    χ₀ g = ω k := by
  have hg : g = k.val * QuotientGroup.mk (τ (sIdeleQuotientNorm F S g)) := by
    rw [hk, inv_mul_cancel_right]
  rw [← hχ₀, hg, map_mul, hsec, mul_one]
  rfl

/-- The element `g τ(|g|)⁻¹` lies in the norm-one group. -/
theorem mul_inv_section_mem_ker (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (g : Jₛ) :
    g * (QuotientGroup.mk (τ (sIdeleQuotientNorm F S g)) : Jₛ)⁻¹ ∈ J₁ := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, sIdeleQuotientNorm_mk, hτ, mul_inv_cancel]

end ArchimedeanParameters

end RiemannMasullo
