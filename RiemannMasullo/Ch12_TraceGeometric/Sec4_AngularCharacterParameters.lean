module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_UniformDefectConstants
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularTrace
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle
import RiemannMasullo.ForMathlib.Analysis.Distribution.DixmierMalliavin.ElementaryLieGroup
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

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

The finite parts:

* `BruhatCompactSupport.exists_nhds_forall_subgroup_invariant`. Small subgroups act trivially on a
  compact Bruhat test, since it is realized on an elementary quotient and elementary groups have
  no small subgroups.
* `bruhatCompactAngularProjection_apply_eq_zero_of_ne_one`. The angular piece `Q(ω, Ψ)` vanishes
  when `Ψ` is invariant under a norm-one element `k` with `ω(k) ≠ 1`.
* `exists_finiteFamily_sLocalFiniteRestriction`. For a neighbourhood `V` of `1` there are open
  subgroups `U_v` of the norm-one units of `K_v` whose insertions lie in `V ∩ J₁`, and finite sets
  `Φfin v`, such that every unitary character trivial on the insertions of the `U_v` has finite
  parts `η₀ |·|^{iτ}` with `η₀ ∈ Φfin v`: the finite-place hypothesis of B3.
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
`Jₛ`, as in `exists_frequencies_archimedeanShape_le`, with the angular frequency `c'_w = 0` at
the real places, where there is no angular subgroup.
Reconstruction: as for `exists_frequencies_archimedeanShape_le`. -/
theorem exists_frequencies_archimedeanShape_le_and_eq_zero (χ₀ : PontryaginDual Jₛ) :
    ∃ c c' : InfinitePlace F → ℝ,
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (s : ℝ),
        (χ₀ γℝ(w, hw, s) : ℂ) = Complex.exp (c w * s * I)) ∧
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (s : ℝ),
        (χ₀ γℂ(w, hw, s) : ℂ) = Complex.exp (c w * s * I)) ∧
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (θ : ℝ),
        (χ₀ βℂ(w, hw, θ) : ℂ) = Complex.exp (c' w * θ * I)) ∧
      (∀ w : InfinitePlace F, w.IsReal → c' w = 0) ∧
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
      (∀ (hw : w.IsComplex) (θ : ℝ), (χ₀ βℂ(w, hw, θ) : ℂ) = Complex.exp (c' * θ * I)) ∧
      (w.IsReal → c' = 0) := by
    by_cases hw : w.IsReal
    · obtain ⟨c, hc⟩ := exists_frequency_archAt χ₀ w
        (fun s ↦ Units.map (realModel(hw)).symm.toMonoidHom expUnitℝ(s))
        (((InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous.units_map
          _).comp hexpℝ)
        (fun s t ↦ by rw [← map_mul]; congr 1; ext; simp [Real.exp_add])
      exact ⟨c, 0, fun _ ↦ hc, fun hc' ↦ absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr
        hc'), fun hc' ↦ absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc'), fun _ ↦ rfl⟩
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
      exact ⟨c, c', fun h ↦ absurd h hw, fun _ s ↦ by simpa using hc s, fun _ ↦ hc',
        fun h ↦ absurd h hw⟩
  choose c c' hc using hfreq
  have hR (w : InfinitePlace F) : |c w| + |c' w| ≤ ∑ w', (|c w'| + |c' w'|) :=
    Finset.single_le_sum (f := fun w' ↦ |c w'| + |c' w'|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ w)
  refine ⟨c, c', fun w ↦ (hc w).1, fun w ↦ (hc w).2.1, fun w ↦ (hc w).2.2.1,
    fun w ↦ (hc w).2.2.2, ?_, ?_⟩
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
      rw [sLocalInfiniteRestriction_chart_zero, (hc w).2.2.1 hw θ] at h1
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

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The archimedean parameters of a unitary character of
`Jₛ` (row B5 of #7354). For every unitary character `χ₀` there are real frequencies `c_w`, `c'_w`
with `χ₀(γ_w(s)) = e^{i c_w s}` along the class `γ_w(s)` of `e^s` inserted at `w`, and, at a complex
place, `χ₀(β_w(θ)) = e^{i c'_w θ}` along the class of `e^{iθ}`, such that every exponent of the
real-place shape of `χ₀`, and every exponent and weight of its complex-place shape, are bounded by
`R = Σ_w (|c_w| + |c'_w|)`. These are the archimedean hypotheses of
`exists_norm_iteratedDeriv_criticalPhase_le_uniform` with this `R`.
Reconstruction: the paper does not track the dependence of its estimates on the character. The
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
  obtain ⟨c, c', h₁, h₂, h₃, -, h₄, h₅⟩ := exists_frequencies_archimedeanShape_le_and_eq_zero χ₀
  exact ⟨c, c', h₁, h₂, h₃, h₄, h₅⟩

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

section SmallSubgroups

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

/-- Paper: Definition D.1.5.3(2), p. 762. Small subgroups act trivially on a compact Bruhat test
(row B5 of #7354): there is a neighbourhood `V` of `1` such that `Φ (h x) = Φ x` for every `h` in a
subgroup contained in `V`. The test is realized on one elementary quotient, and elementary groups
have no small subgroups (`elementaryLieGroup_eq_zero_of_forall_nsmul`).
Reconstruction: the finiteness of the local conductors of the angular types of a test, which the
paper does not discuss, rests on this. -/
theorem BruhatCompactSupport.exists_nhds_forall_subgroup_invariant (Φ : BruhatCompactSupport G) :
    ∃ V ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ V → ∀ h ∈ H, ∀ x,
      Φ.val (h * x) = Φ.val x := by
  classical
  obtain ⟨a, e, f, hf⟩ := (mem_schwartzBruhatSubmodule_iff Φ.val).mp Φ.mem_schwartz
  let ξ (x : a.val.1) := Multiplicative.toAdd (e.equiv (QuotientGroup.mk x))
  have hξc : Continuous ξ :=
    continuous_toAdd.comp (e.equiv.continuous.comp QuotientGroup.continuous_mk)
  have hξmul (x y : a.val.1) : ξ (x * y) = ξ x + ξ y := by
    simp only [ξ, QuotientGroup.mk_mul, map_mul, toAdd_mul]
  have hξpow (x : a.val.1) (k : ℕ) : ξ (x ^ k) = k • ξ x := by
    simp only [ξ, QuotientGroup.mk_pow, map_pow, toAdd_pow]
  let V₀ : Set (ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor) :=
    {y | ‖y.1‖ < 1 ∧ (∀ j, ‖y.2.1 j‖ < 1 / 4) ∧ y.2.2 = 0}
  have hξ1 : ξ 1 = 0 := by
    have := hξpow 1 0
    rwa [pow_zero, zero_smul] at this
  have h1 : ξ 1 ∈ V₀ := by
    rw [hξ1]
    refine ⟨?_, fun j ↦ ?_, rfl⟩
    · rw [Prod.fst_zero, norm_zero]
      exact one_pos
    · rw [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, norm_zero]
      norm_num
  refine ⟨Subtype.val '' (ξ ⁻¹' V₀), (a.property.1.isOpenMap_subtype_val _
    (isOpen_elementaryLieGroup_smallBox.preimage hξc)).mem_nhds ⟨1, h1, rfl⟩,
    fun H hH h hh x ↦ ?_⟩
  obtain ⟨⟨h', hh'⟩, -, rfl⟩ := hH hh
  have hpow (k : ℕ) : k • ξ ⟨h', hh'⟩ ∈ V₀ := by
    obtain ⟨y, hy, hyv⟩ := hH (H.pow_mem hh k)
    have hy' : y = ⟨h', hh'⟩ ^ k := Subtype.ext (hyv.trans (SubmonoidClass.coe_pow _ k).symm)
    rw [← hξpow, ← hy']
    exact hy
  have hzero := elementaryLieGroup_eq_zero_of_forall_nsmul _ hpow
  rw [← hf, schwartzBruhatStageRealization_apply, schwartzBruhatStageRealization_apply]
  by_cases hx : x ∈ a.val.1
  · have hhx : h' * x ∈ a.val.1 := a.val.1.mul_mem hh' hx
    rw [dite_eq_left hhx, dite_eq_left hx]
    have e1 := hξmul ⟨h', hh'⟩ ⟨x, hx⟩
    rw [hzero, zero_add] at e1
    exact congrArg _ e1
  · have hhx : h' * x ∉ a.val.1 := fun h ↦
      hx (by simpa using a.val.1.mul_mem (a.val.1.inv_mem hh') h)
    rw [dite_eq_right hhx, dite_eq_right hx]

end SmallSubgroups

section AngularVanishing

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
  (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]

/-- Paper: Theorem 12.4.1.1, p. 515. An angular piece of a test vanishes for the types that are
not trivial on a norm-one element under which the test is invariant: if `Ψ (k x) = Ψ x` for all
`x` and `ω(k) ≠ 1`, then `Q(ω, Ψ) = 0`. -/
theorem bruhatCompactAngularProjection_apply_eq_zero_of_ne_one
    (ω : PontryaginDual m.toMonoidHom.ker) (Ψ : BruhatCompactSupport G)
    (k : m.toMonoidHom.ker) (hΨ : ∀ x, Ψ.val (k.val * x) = Ψ.val x) (hk : ω k ≠ 1) (x : G) :
    (bruhatCompactAngularProjection m hm ν ω Ψ).val x = 0 := by
  have hper := bruhatCompactAngularProjection_period m hm ν ω Ψ k.val⁻¹
    (fun y ↦ by simpa using (hΨ (k.val⁻¹ * y)).symm) x
  have hhom := bruhatCompactAngularProjection_homogeneous m hm ν ω Ψ k x
  have h : ((ω k : ℂ) - 1) * (bruhatCompactAngularProjection m hm ν ω Ψ).val x = 0 := by
    rw [sub_mul, one_mul, ← hhom, hper, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (Circle.coe_eq_one.mp (sub_eq_zero.mp h)) hk
  · exact h

end AngularVanishing

section FiniteParameters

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
local notation "m𝔭(" v ")" => (Units.map nnNormHom.toMonoidHom :
  (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
local notation "h𝔭(" v ")" => continuous_finiteLocalModule v
local notation "chart𝔭[" v "," χ "]" =>
  quasiCharacterNormTwist m𝔭(v) h𝔭(v) ((circleToComplex).comp χ)
local notation "eProd" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "eFin" => ContinuousMulEquiv.piUnits
  (M := fun v : S ↦ HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "finAt(" v ")" => fun x ↦
  classOf ((eProd).symm (1, (eFin).symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v x)))

/-- Open subgroups of the norm-one units inside any neighbourhood of `1` in `K_vˣ`. -/
private theorem exists_openSubgroup_norm_eq_one_subset (v : HeightOneSpectrum (𝓞 F))
    (V : Set (v.adicCompletion F)ˣ) (hV : V ∈ 𝓝 1) :
    ∃ U : Subgroup (v.adicCompletion F)ˣ, IsOpen (U : Set (v.adicCompletion F)ˣ) ∧
      (U : Set (v.adicCompletion F)ˣ) ⊆ V ∧ ∀ u ∈ U, ‖(u : v.adicCompletion F)‖ = 1 := by
  obtain ⟨W, hW, hWV⟩ : ∃ W ∈ 𝓝 (1 : v.adicCompletion F), Units.val ⁻¹' W ⊆ V := by
    rw [(Units.isEmbedding_val₀ (G₀ := v.adicCompletion F)).isInducing.nhds_eq_comap,
      Filter.mem_comap] at hV
    simpa using hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  set δ : ℝ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hnorm (u : (v.adicCompletion F)ˣ) (hu : ‖(u : v.adicCompletion F) - 1‖ < δ) :
      ‖(u : v.adicCompletion F)‖ = 1 := by
    have h1 : ‖(u : v.adicCompletion F) - 1‖ < ‖(1 : v.adicCompletion F)‖ := by
      rw [norm_one]
      exact hu.trans_le (min_le_right _ _)
    have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rw [sub_add_cancel, max_eq_right h1.le, norm_one] at h2
    exact h2
  let U : Subgroup (v.adicCompletion F)ˣ :=
    { carrier := {u | ‖(u : v.adicCompletion F) - 1‖ < δ}
      one_mem' := by simpa using hδ0
      mul_mem' := fun {u w} hu hw ↦ by
        show ‖((u * w : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1‖ < δ
        have e : ((u * w : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 =
            (u : v.adicCompletion F) * ((w : v.adicCompletion F) - 1) +
              ((u : v.adicCompletion F) - 1) := by
          rw [Units.val_mul]
          ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hu)
        rw [norm_mul, hnorm u hu, one_mul]
        exact hw
      inv_mem' := fun {u} hu ↦ by
        show ‖((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1‖ < δ
        have e : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1 =
            -((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
              ((u : v.adicCompletion F) - 1) := by
          rw [neg_mul, mul_sub, Units.inv_mul, mul_one]
          ring
        rw [e, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hnorm u hu, inv_one,
          one_mul]
        exact hu }
  refine ⟨U, ?_, fun u hu ↦ hWV (hball ?_), fun u hu ↦ hnorm u hu⟩
  · have : (U : Set (v.adicCompletion F)ˣ) = Units.val ⁻¹' Metric.ball 1 δ := by
      ext u
      simp [U, dist_eq_norm]
    rw [this]
    exact Metric.isOpen_ball.preimage Units.continuous_val
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (show ‖(u : v.adicCompletion F) - 1‖ < δ from hu).trans_le (min_le_left _ _)

/-- A uniformizer: an element `π` of norm below one such that every unit of `K_v` times a power of
`π` has norm one. -/
private theorem exists_uniformizer_norm (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π : (v.adicCompletion F)ˣ, ‖(π : v.adicCompletion F)‖ < 1 ∧
      ∀ x : (v.adicCompletion F)ˣ, ∃ n : ℤ,
        ‖((x * π ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = 1 := by
  obtain ⟨p, hp⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-1 : ℤ))
  have hp0 : p ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hp
    exact WithZero.exp_ne_zero hp.symm
  have hq : (1 : ℝ≥0) < (Ideal.absNorm v.asIdeal : ℝ≥0) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  refine ⟨Units.mk0 p hp0, ?_, fun x ↦ ?_⟩
  · rw [Units.val_mk0, FinitePlace.norm_def, hp]
    exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff hq).mpr (by decide)
  · have hx0 : Valued.v (x : v.adicCompletion F) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
    refine ⟨WithZero.log (Valued.v (x : v.adicCompletion F)), ?_⟩
    have hv : Valued.v (((x * Units.mk0 p hp0 ^ WithZero.log (Valued.v (x : v.adicCompletion F)) :
        (v.adicCompletion F)ˣ)) : v.adicCompletion F) = 1 := by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, Units.val_mk0, hp,
        ← WithZero.exp_zsmul]
      conv_lhs => rw [← WithZero.exp_log hx0]
      rw [← WithZero.exp_add]
      simp
    rw [FinitePlace.norm_def, hv, map_one, NNReal.coe_one]

/-- The characters of `K_vˣ` trivial on a uniformizer and on an open subgroup form a finite set:
they are determined by their values on the compact norm-one units, which factor through a finite
quotient and are roots of unity of bounded order. -/
private theorem finite_characters_trivial_on (v : HeightOneSpectrum (𝓞 F))
    (π : (v.adicCompletion F)ˣ)
    (hπ : ∀ x : (v.adicCompletion F)ˣ, ∃ n : ℤ,
      ‖((x * π ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = 1)
    (U : Subgroup (v.adicCompletion F)ˣ) (hU : IsOpen (U : Set (v.adicCompletion F)ˣ)) :
    {η : PontryaginDual (v.adicCompletion F)ˣ | η π = 1 ∧ ∀ u ∈ U, η u = 1}.Finite := by
  classical
  let : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
  let B : Subgroup (v.adicCompletion F)ˣ :=
    { carrier := {u | ‖(u : v.adicCompletion F)‖ = 1}
      one_mem' := by simp
      mul_mem' := fun {u w} hu hw ↦ by
        show ‖((u * w : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = 1
        rw [Units.val_mul, norm_mul, show ‖(u : v.adicCompletion F)‖ = 1 from hu,
          show ‖(w : v.adicCompletion F)‖ = 1 from hw, one_mul]
      inv_mem' := fun {u} hu ↦ by
        show ‖((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = 1
        rw [Units.val_inv_eq_inv_val, norm_inv, show ‖(u : v.adicCompletion F)‖ = 1 from hu,
          inv_one] }
  have hBc : IsCompact (B : Set (v.adicCompletion F)ˣ) := by
    have : (B : Set (v.adicCompletion F)ˣ) = Units.val ⁻¹' Metric.sphere 0 1 := by
      ext u
      simp [B]
    rw [this]
    refine (Units.isEmbedding_val₀ (G₀ := v.adicCompletion F)).isInducing.isCompact_preimage'
      (isCompact_sphere 0 1) fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    exact ⟨Units.mk0 x hx0, rfl⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let U' := U.subgroupOf B
  have hU' : IsOpen (U' : Set B) := hU.preimage continuous_subtype_val
  let : Finite (B ⧸ U') := Subgroup.quotient_finite_of_isOpen U' hU'
  set N := Nat.card (B ⧸ U') with hN
  let sec : B ⧸ U' → B := fun q ↦ q.out
  let Θ : PontryaginDual (v.adicCompletion F)ˣ → (B ⧸ U' → ℂ) := fun η q ↦ (η (sec q) : ℂ)
  let X := {η : PontryaginDual (v.adicCompletion F)ˣ | η π = 1 ∧ ∀ u ∈ U, η u = 1}
  have hcoset (η) (hη : η ∈ X) (b : B) : η b = η (sec (QuotientGroup.mk b)) := by
    have hm : (sec (QuotientGroup.mk b))⁻¹ * b ∈ U' := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq _
    have := hη.2 _ hm
    simp only [map_mul, map_inv, Subgroup.coe_subtype, inv_mul_eq_one] at this
    exact this.symm
  have hroot (η) (hη : η ∈ X) (q : B ⧸ U') : Θ η q ∈ (Polynomial.nthRoots N (1 : ℂ)).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.card_pos)]
    have hpow : (QuotientGroup.mk (sec q) : B ⧸ U') ^ N = 1 := pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    have := hη.2 _ hpow
    simp only [map_pow, Subgroup.coe_subtype] at this
    show ((η (sec q : (v.adicCompletion F)ˣ) : Circle) : ℂ) ^ N = 1
    rw [← Circle.coe_pow, this, Circle.coe_one]
  have hinj : Set.InjOn Θ X := by
    intro η hη η' hη' hΘ
    ext x
    obtain ⟨n, hn⟩ := hπ x
    let b : B := ⟨x * π ^ n, hn⟩
    have e : (b : (v.adicCompletion F)ˣ) * (π ^ n)⁻¹ = x := by simp [b]
    have hb := congrFun hΘ (QuotientGroup.mk b)
    simp only [Θ, Circle.coe_inj] at hb
    have hx1 : η x = η (sec (QuotientGroup.mk b)) := by
      rw [← e, map_mul, map_inv, map_zpow, hη.1, one_zpow, inv_one, mul_one, hcoset η hη]
    have hx2 : η' x = η' (sec (QuotientGroup.mk b)) := by
      rw [← e, map_mul, map_inv, map_zpow, hη'.1, one_zpow, inv_one, mul_one, hcoset η' hη']
    rw [hx1, hx2, hb]
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.Finite.pi (t := fun _ ↦ ((Polynomial.nthRoots N (1 : ℂ)).toFinset : Set ℂ))
    fun _ ↦ Finset.finite_toSet _).subset ?_
  rintro _ ⟨η, hη, rfl⟩
  exact fun q _ ↦ hroot η hη q

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The finite parts of the characters extending the angular
types of a test (row B5 of #7354). For a neighbourhood `V` of `1` in `Jₛ` there are open
subgroups `U_v` of the norm-one units of `K_v`, `v ∈ S`, whose insertions lie in `V` and in the
norm-one group `J₁`, and finite sets `Φfin v` of unitary characters of `K_vˣ`, such that every
unitary character `χ` of `Jₛ` trivial on the insertions of the `U_v` has, at each `v ∈ S`, finite
part an unramified twist `η₀ |·|^{iτ}` of a member `η₀` of `Φfin v`: the finite-place hypothesis of
`exists_norm_iteratedDeriv_criticalPhase_le_uniform`. With `V` a neighbourhood on which small
subgroups act trivially on the test and its radial factors
(`BruhatCompactSupport.exists_nhds_forall_subgroup_invariant`), the other types have zero angular
pieces (`bruhatCompactAngularProjection_apply_eq_zero_of_ne_one`).
Reconstruction: the paper does not track the dependence of its estimates on the character. This
is the bounded conductor of the angular types of a fixed test. -/
theorem exists_finiteFamily_sLocalFiniteRestriction (V : Set Jₛ) (hV : V ∈ 𝓝 1) :
    ∃ (U : ∀ v : S, Subgroup (v.val.adicCompletion F)ˣ)
      (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)),
      (∀ v, IsOpen (U v : Set (v.val.adicCompletion F)ˣ)) ∧
      (∀ v, ∀ u ∈ U v, finAt(v) u ∈ V ∧ finAt(v) u ∈ J₁) ∧
      ∀ χ : PontryaginDual Jₛ, (∀ v, ∀ u ∈ U v, χ (finAt(v) u) = 1) →
        ∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
          sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I) := by
  classical
  have hlocal (v : S) : ∃ (U : Subgroup (v.val.adicCompletion F)ˣ)
      (Φv : Finset (PontryaginDual (v.val.adicCompletion F)ˣ)),
      IsOpen (U : Set (v.val.adicCompletion F)ˣ) ∧ (∀ u ∈ U, finAt(v) u ∈ V ∧ finAt(v) u ∈ J₁) ∧
      ∀ χ : PontryaginDual Jₛ, (∀ u ∈ U, χ (finAt(v) u) = 1) →
        ∃ η₀ ∈ Φv, ∃ τ : ℝ,
          sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I) := by
    have hins := sLocalFiniteInsertion_properties (S := S) v
    have hV' : (finAt(v)) ⁻¹' V ∈ 𝓝 (1 : (v.val.adicCompletion F)ˣ) := by
      refine hins.2.2.continuousAt.preimage_mem_nhds ?_
      convert hV using 2
      exact hins.1
    obtain ⟨U, hUo, hUV, hU1⟩ := exists_openSubgroup_norm_eq_one_subset v.val _ hV'
    obtain ⟨π, hπ1, hπ⟩ := exists_uniformizer_norm v.val
    have hfin := finite_characters_trivial_on v.val π hπ U hUo
    have hNfin (g : (v.val.adicCompletion F)ˣ) :
        ((sIdeleQuotientNorm F S (finAt(v) g) : ℝ≥0) : ℝ) = ‖(g : v.val.adicCompletion F)‖ := by
      have hm := sLocalFiniteRestriction_norm v g
      change (((1 : PontryaginDual Jₛ) (finAt(v) g) : Circle) : ℂ) *
        (modℂ[mₛ, finAt(v) g]) ^ (1 : ℂ) = _ at hm
      rw [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at hm
      rw [Complex.ofReal_injective hm]
      rfl
    refine ⟨U, hfin.toFinset, hUo, fun u hu ↦ ⟨hUV hu, ?_⟩, fun χ hχ ↦ ?_⟩
    · rw [MonoidHom.mem_ker]
      ext
      rw [Units.val_one, NNReal.coe_one, hNfin, hU1 u hu]
    · have hπ0 : 0 < ‖(π : v.val.adicCompletion F)‖ := norm_pos_iff.mpr π.ne_zero
      have hlog : Real.log ‖(π : v.val.adicCompletion F)‖ ≠ 0 :=
        (Real.log_neg hπ0 hπ1).ne
      set a : Circle := χ (finAt(v) π) with ha
      set τ : ℝ := Complex.arg (a : ℂ) / Real.log ‖(π : v.val.adicCompletion F)‖ with hτ
      have hpos (x : (v.val.adicCompletion F)ˣ) : 0 < ‖(x : v.val.adicCompletion F)‖ :=
        norm_pos_iff.mpr x.ne_zero
      let nc : PontryaginDual (v.val.adicCompletion F)ˣ :=
        { toFun := fun x ↦ Circle.exp (τ * Real.log ‖(x : v.val.adicCompletion F)‖)
          map_one' := by simp
          map_mul' := fun x y ↦ by
            rw [Units.val_mul, norm_mul, Real.log_mul (hpos x).ne' (hpos y).ne', mul_add,
              Circle.exp_add]
          continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul
            ((continuous_norm.comp Units.continuous_val).log fun x ↦ (hpos x).ne')) }
      let fa : (v.val.adicCompletion F)ˣ →ₜ* Jₛ := ⟨⟨⟨finAt(v), hins.1⟩, hins.2.1⟩, hins.2.2⟩
      let η₀ : PontryaginDual (v.val.adicCompletion F)ˣ :=
        (show PontryaginDual (v.val.adicCompletion F)ˣ from χ.comp fa) * nc⁻¹
      have hncπ : nc π = a := by
        change Circle.exp (τ * Real.log ‖(π : v.val.adicCompletion F)‖) = a
        rw [hτ, div_mul_cancel₀ _ hlog, Circle.exp_arg]
      have hη₀ : η₀ ∈ {η : PontryaginDual (v.val.adicCompletion F)ˣ | η π = 1 ∧ ∀ u ∈ U,
          η u = 1} := by
        refine ⟨?_, fun u hu ↦ ?_⟩
        · change χ (fa π) * (nc π)⁻¹ = 1
          rw [hncπ]
          exact mul_inv_cancel a
        · change χ (fa u) * (nc u)⁻¹ = 1
          have hn : nc u = 1 := by
            change Circle.exp (τ * Real.log ‖(u : v.val.adicCompletion F)‖) = 1
            rw [hU1 u hu, Real.log_one, mul_zero, Circle.exp_zero]
          rw [hn, inv_one, mul_one]
          exact hχ u hu
      refine ⟨η₀, hfin.mem_toFinset.mpr hη₀, τ, ?_⟩
      ext1 x
      change (χ (finAt(v) x) : ℂ) * (modℂ[mₛ, finAt(v) x]) ^ (0 : ℂ) =
        ((χ (fa x) * (nc x)⁻¹ : Circle) : ℂ) * (modℂ[m𝔭(v.val), x]) ^ ((τ : ℂ) * I)
      have hm : (modℂ[m𝔭(v.val), x]) = ((‖(x : v.val.adicCompletion F)‖ : ℝ) : ℂ) := rfl
      rw [Complex.cpow_zero, mul_one, hm, Circle.coe_mul, Circle.coe_inv,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos x).ne'),
        ← Complex.ofReal_log (hpos x).le]
      change (χ (fa x) : ℂ) = _
      have hc : ((nc x : Circle) : ℂ) =
          Complex.exp (Real.log ‖(x : v.val.adicCompletion F)‖ * ((τ : ℂ) * I)) := by
        change ((Circle.exp (τ * Real.log ‖(x : v.val.adicCompletion F)‖) : Circle) : ℂ) = _
        rw [Circle.coe_exp]
        push_cast
        ring_nf
      rw [← hc, mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]
  choose U Φv hUo hUV hχ using hlocal
  exact ⟨U, Φv, hUo, hUV, fun χ h v ↦ hχ v χ (h v)⟩

end FiniteParameters

end RiemannMasullo
