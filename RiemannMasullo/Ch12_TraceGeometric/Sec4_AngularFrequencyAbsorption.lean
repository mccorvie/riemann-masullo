module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularCharacterParameters
import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularConvergence
import Mathlib.Algebra.Order.Chebyshev

/-!
# Absorbing the archimedean parameters of the angular types

Row B5, absorption step, of the uniform domination of the projection defects over the angular
types in Theorem 12.4.1.1 (#7354). The bounds B4 of the projection defect of a type `ω` grow like a
power of the archimedean parameter `R_ω` of the character `χ₀` extending `ω`
(`exists_frequencies_archimedeanShape_le_and_eq_zero`). Each frequency `c` in `R_ω` is that of `ω`
along a one-parameter subgroup `a` of the norm-one group `J₁`, so on the angular piece `Q(ω, Ψ)`
the invariant derivative along `a` is multiplication by `-i c`
(`bruhatFirstOrder_angularProjection_eq_smul`). A power `(1 + R_ω)^K` is therefore absorbed by
finitely many invariant derivatives of the pieces, whose sizes are summable over the types
(`bruhatCompactAngularProjection_normal_bruhatDiff`).

`exists_summable_logTest_angularPiece_le`: for compact tests `Ψᵢ` and `K : ℕ` there is a summable
`S` on the types such that for every type `ω` and every `χ₀` extending it and trivial on the
section, with its archimedean parameter `R`, the norm-one log tests `vᵢ` of the pieces
`Q(ω, Ψᵢ)` satisfy `(1 + R)^K ‖vᵢ‖ ≤ S ω` and `(1 + R)^K ‖vᵢ'‖ ≤ S ω` on the whole line.
-/

@[expose] public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

section Eigen

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
  (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]

local notation "P(" ω "," Ψ ")" => bruhatCompactAngularProjection m hm ν ω Ψ

/-- Paper: Definition D.1.6.5, p. 766. Along a one-parameter subgroup `a` of the compact norm-one
group on which the type `ω` has frequency `c`, the invariant derivative of the angular piece
`Q(ω, Ψ)` is `-i c Q(ω, Ψ)`.
Reconstruction: the angular pieces are homogeneous of type `ω`
(`bruhatCompactAngularProjection_homogeneous`). -/
theorem bruhatFirstOrder_angularProjection_eq_smul (ω : PontryaginDual m.toMonoidHom.ker)
    (Ψ : BruhatCompactSupport G) (a : LCATopologicalLie G)
    (ha : ∀ t : ℝ, a (Multiplicative.ofAdd t) ∈ m.toMonoidHom.ker) (c : ℝ)
    (hc : ∀ t : ℝ, (ω ⟨a (Multiplicative.ofAdd t), ha t⟩ : ℂ) = Complex.exp (c * t * I)) :
    bruhatFirstOrder a ⟨(P(ω, Ψ)).val, (P(ω, Ψ)).property.1⟩ =
      (-(c * I)) • (⟨(P(ω, Ψ)).val, (P(ω, Ψ)).property.1⟩ : bruhatSmoothSubmodule (G := G)) := by
  apply Subtype.ext
  funext x
  change bruhatDirectionalDeriv a (P(ω, Ψ)).val x = -(c * I) * (P(ω, Ψ)).val x
  have hf : (fun t : ℝ ↦ (P(ω, Ψ)).val (x * a (Multiplicative.ofAdd t))) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * (-(c * I))) * (P(ω, Ψ)).val x := by
    funext t
    have h := bruhatCompactAngularProjection_homogeneous m hm ν ω Ψ
      (⟨_, ha t⟩ : m.toMonoidHom.ker)⁻¹ x
    rw [InvMemClass.coe_inv, inv_inv, map_inv, Circle.coe_inv, hc, ← Complex.exp_neg] at h
    rw [mul_comm x, h]
    congr 2
    ring
  rw [bruhatDirectionalDeriv, hf]
  have hd := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (-(c * I))).cexp).mul_const
    ((P(ω, Ψ)).val x)
  refine hd.deriv.trans ?_
  simp

/-- Along such a subgroup, `D Xᵃᵏ` multiplies the size of `D Q(ω, Ψ)` by `|c|ᵏ`. -/
private theorem norm_bruhatDiff_mul_pow_angularProjection (ω : PontryaginDual m.toMonoidHom.ker)
    (Ψ : BruhatCompactSupport G) (a : LCATopologicalLie G)
    (ha : ∀ t : ℝ, a (Multiplicative.ofAdd t) ∈ m.toMonoidHom.ker) (c : ℝ)
    (hc : ∀ t : ℝ, (ω ⟨a (Multiplicative.ofAdd t), ha t⟩ : ℂ) = Complex.exp (c * t * I))
    (D : bruhatDiffAlgebra G) (k : ℕ) (x : G) :
    ‖((D * bruhatDiffGenerator a ^ k).val ⟨(P(ω, Ψ)).val, (P(ω, Ψ)).property.1⟩).val x‖ =
      |c| ^ k * ‖(D.val ⟨(P(ω, Ψ)).val, (P(ω, Ψ)).property.1⟩).val x‖ := by
  set f : bruhatSmoothSubmodule (G := G) := ⟨(P(ω, Ψ)).val, (P(ω, Ψ)).property.1⟩ with hf
  have h1 : (bruhatDiffGenerator a).val f = (-(c * I)) • f :=
    bruhatFirstOrder_angularProjection_eq_smul m hm ν ω Ψ a ha c hc
  have hpow (j : ℕ) : (bruhatDiffGenerator a ^ j).val f = (-(c * I)) ^ j • f := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      change (bruhatDiffGenerator a ^ j).val ((bruhatDiffGenerator a).val f) = _
      rw [h1, map_smul, ih, smul_smul, pow_succ, mul_comm]
  change ‖(D.val ((bruhatDiffGenerator a ^ k).val f)).val x‖ = _
  rw [hpow, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow,
    norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

end Eigen

section FrequencyAbsorption

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local instance instFrequencyNormOneLocallyCompact :
    LocallyCompactSpace (continuousSIdeleQuotientNorm F S).toMonoidHom.ker :=
  (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S)).isCompact_ker.isClosed
    |>.locallyCompactSpace

local notation "Jₛ" => SIdeleQuotient F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "classOf" => (QuotientGroup.mk : Iₛ → Jₛ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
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
local notation "Q(" ω "," Φ ")" =>
  bruhatCompactAngularProjection (continuousSIdeleQuotientNorm F S)
    (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) ω Φ

/-- The archimedean insertion is a homomorphism. -/
private theorem archAt_mul' (w : InfinitePlace F) (x y : w.Completionˣ) :
    (archAt(w) (x * y) : Jₛ) = archAt(w) x * archAt(w) y :=
  (sLocalInfiniteInsertion_properties (S := S) w).2.1 x y

/-- The radial subgroup `γ_w` and the angular subgroup `β_w` at an archimedean place `w` (with
`β_w = 1` at a real place), as continuous one-parameter subgroups of `Jₛ` on which a character has
the frequencies `c_w` and `c'_w` of `exists_frequencies_archimedeanShape_le_and_eq_zero`. -/
private theorem exists_archimedean_oneParameter (w : InfinitePlace F) :
    ∃ γ : Fin 2 → ℝ → Jₛ, (∀ e, Continuous (γ e)) ∧ (∀ e s t, γ e (s + t) = γ e s * γ e t) ∧
      ∀ (χ₀ : PontryaginDual Jₛ) (c c' : ℝ),
        (∀ (hw : w.IsReal) (s : ℝ), (χ₀ γℝ(w, hw, s) : ℂ) = Complex.exp (c * s * I)) →
        (∀ (hw : w.IsComplex) (s : ℝ), (χ₀ γℂ(w, hw, s) : ℂ) = Complex.exp (c * s * I)) →
        (∀ (hw : w.IsComplex) (θ : ℝ), (χ₀ βℂ(w, hw, θ) : ℂ) = Complex.exp (c' * θ * I)) →
        (w.IsReal → c' = 0) →
        (∀ s, (χ₀ (γ 0 s) : ℂ) = Complex.exp (c * s * I)) ∧
          ∀ s, (χ₀ (γ 1 s) : ℂ) = Complex.exp (c' * s * I) := by
  classical
  have hins := (sLocalInfiniteInsertion_properties (S := S) w).2.2
  have hexpℝ : Continuous fun s : ℝ ↦ expUnitℝ(s) :=
    Units.isEmbedding_val₀.continuous_iff.mpr Real.continuous_exp
  have hexpℂ (z : ℂ) : Continuous fun s : ℝ ↦ expUnitℂ((s : ℂ) * z) :=
    Units.isEmbedding_val₀.continuous_iff.mpr
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  by_cases hw : w.IsReal
  · let u : ℝ → w.Completionˣ := fun s ↦ Units.map (realModel(hw)).symm.toMonoidHom expUnitℝ(s)
    have huc : Continuous u :=
      ((InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous.units_map
        _).comp hexpℝ
    have hu (s t : ℝ) : u (s + t) = u s * u t := by
      simp only [u]; rw [← map_mul]; congr 1; ext; simp [Real.exp_add]
    refine ⟨![fun s ↦ archAt(w) (u s), fun _ ↦ 1],
      Fin.forall_fin_two.mpr ⟨hins.comp huc, continuous_const⟩,
      Fin.forall_fin_two.mpr ⟨fun s t ↦ ?_, fun _ _ ↦ (mul_one (1 : Jₛ)).symm⟩,
      fun χ₀ c c' h₁ _ _ h₀ ↦ ⟨fun s ↦ h₁ hw s, fun s ↦ ?_⟩⟩
    · simp only [Matrix.cons_val_zero]
      rw [hu]
      exact archAt_mul' w _ _
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, h₀ hw, map_one, Circle.coe_one,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have hcont := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
    let u₁ : ℝ → w.Completionˣ := fun s ↦
      Units.map (complexModel(hwc)).symm.toMonoidHom expUnitℂ((s : ℂ))
    let u₂ : ℝ → w.Completionˣ := fun θ ↦
      Units.map (complexModel(hwc)).symm.toMonoidHom expUnitℂ((θ : ℂ) * I)
    have hexp₁ : Continuous fun s : ℝ ↦ expUnitℂ((s : ℂ)) :=
      Units.isEmbedding_val₀.continuous_iff.mpr
        (Complex.continuous_exp.comp Complex.continuous_ofReal)
    have hc₁ : Continuous u₁ := (hcont.units_map _).comp hexp₁
    have hc₂ : Continuous u₂ := (hcont.units_map _).comp (hexpℂ I)
    have hu₁ (s t : ℝ) : u₁ (s + t) = u₁ s * u₁ t := by
      simp only [u₁]; rw [← map_mul]; congr 1; ext; simp [Complex.exp_add]
    have hu₂ (s t : ℝ) : u₂ (s + t) = u₂ s * u₂ t := by
      simp only [u₂]; rw [← map_mul]; congr 1; ext; simp [add_mul, Complex.exp_add]
    refine ⟨![fun s ↦ archAt(w) (u₁ s), fun θ ↦ archAt(w) (u₂ θ)],
      Fin.forall_fin_two.mpr ⟨hins.comp hc₁, hins.comp hc₂⟩,
      Fin.forall_fin_two.mpr ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩,
      fun χ₀ c c' _ h₂ h₃ _ ↦ ⟨fun s ↦ h₂ hwc s, fun s ↦ h₃ hwc s⟩⟩
    · simp only [Matrix.cons_val_zero]
      rw [hu₁]
      exact archAt_mul' w _ _
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hu₂]
      exact archAt_mul' w _ _

/-- A continuous one-parameter subgroup `γ` of `Jₛ` corrected by the section, `γ(t) τ(|γ(t)|)⁻¹`,
is a one-parameter subgroup of the norm-one group, along which a type has the frequency of any
extension trivial on the section. -/
private theorem exists_oneParameter_normOne (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (γ : ℝ → Jₛ) (hγ : Continuous γ)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) :
    ∃ (a : LCATopologicalLie Jₛ) (ha : ∀ t : ℝ, a (Multiplicative.ofAdd t) ∈ J₁),
      ∀ (χ₀ : PontryaginDual Jₛ) (ω : PontryaginDual J₁), χ₀.comp include₁ = ω →
        (∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) → ∀ c : ℝ,
        (∀ s, (χ₀ (γ s) : ℂ) = Complex.exp (c * s * I)) →
        ∀ t, (ω ⟨a (Multiplicative.ofAdd t), ha t⟩ : ℂ) = Complex.exp (c * t * I) := by
  let f : ℝ → Jₛ := fun t ↦ γ t * (QuotientGroup.mk (τ (mₛ (γ t))) : Jₛ)⁻¹
  have hγ0 : γ 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact mul_eq_left.mp h.symm
  have hf1 : f 0 = 1 := by
    simp only [f, hγ0, map_one, QuotientGroup.mk_one, inv_one, mul_one]
  have hfmul (s t : ℝ) : f (s + t) = f s * f t := by
    simp only [f, hadd, map_mul, QuotientGroup.mk_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have hfc : Continuous f := hγ.mul (QuotientGroup.continuous_mk.comp
    (τ.continuous.comp ((isProperMap_sIdeleQuotientNorm F S).continuous.comp hγ))).inv
  let a : LCATopologicalLie Jₛ :=
    { toFun := fun t ↦ f (Multiplicative.toAdd t),
      map_one' := hf1,
      map_mul' := fun s t ↦ hfmul _ _,
      continuous_toFun := hfc.comp continuous_toAdd }
  refine ⟨a, fun t ↦ mul_inv_section_mem_ker τ hτ (γ t), fun χ₀ ω hχ₀ hsec c hc t ↦ ?_⟩
  rw [← pontryaginDual_apply_eq_of_val_eq τ hχ₀ hsec (γ t) _ rfl, hc]

/-- The radial one-parameter subgroup `t ↦ τ(eᵗ)` of `Jₛ`. -/
private theorem exists_radial_oneParameter (τ : ℝ≥0ˣ →ₜ* Iₛ) :
    ∃ X : LCATopologicalLie Jₛ, ∀ t : ℝ,
      X (Multiplicative.ofAdd t) = QuotientGroup.mk (τ (expLog t)) :=
  ⟨((⟨QuotientGroup.mk' (sProjectedDiagonal F S), QuotientGroup.continuous_mk⟩ :
      Iₛ →ₜ* Jₛ).comp τ).comp (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ),
    fun _ ↦ rfl⟩

/-- `(1 + Σⱼ xⱼ)^{k+1} A ≤ (|J| + 1)^k (A + Σⱼ xⱼ^{k+1} A)` for `xⱼ, A ≥ 0`. -/
private theorem one_add_sum_pow_mul_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j)
    (k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (1 + ∑ j, x j) ^ (k + 1) * A ≤
      ((Fintype.card ι : ℝ) + 1) ^ k * (A + ∑ j, x j ^ (k + 1) * A) := by
  let f : Option ι → ℝ := fun o ↦ o.elim 1 x
  have hf : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ f o := by
    rintro (_ | j) -
    · exact zero_le_one
    · exact hx j
  have h := pow_sum_le_card_mul_sum_pow hf k
  simp only [Fintype.sum_option, Finset.card_univ, Fintype.card_option, Nat.cast_add,
    Nat.cast_one, f, Option.elim, one_pow] at h
  calc (1 + ∑ j, x j) ^ (k + 1) * A
      ≤ ((Fintype.card ι : ℝ) + 1) ^ k * (1 + ∑ j, x j ^ (k + 1)) * A :=
        mul_le_mul_of_nonneg_right h hA
    _ = _ := by rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]

/-- The norm-one log test of an angular piece `Q(ω, Ψ)` is `η(J₁)` times the piece along the
radial line, by homogeneity. -/
private theorem logTest_angularPiece_eq (τ : ℝ≥0ˣ →ₜ* Iₛ) (ω : PontryaginDual J₁)
    (Ψ : BruhatCompactSupport Jₛ) (v : ℝ → ℂ)
    (hv : ∀ x, v x = ∫ h : J₁,
      (Q(ω, Ψ)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) (x : ℝ) :
    v x = (Measure.real η univ : ℂ) * (Q(ω, Ψ)).val (QuotientGroup.mk (τ (expLog x))) := by
  rw [hv x]
  have hint (h : J₁) : (Q(ω, Ψ)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) =
      (Q(ω, Ψ)).val (QuotientGroup.mk (τ (expLog x))) := by
    have hh := bruhatCompactAngularProjection_homogeneous (continuousSIdeleQuotientNorm F S)
      (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
      (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) ω Ψ
      h⁻¹ (QuotientGroup.mk (τ (expLog x)))
    rw [InvMemClass.coe_inv, inv_inv, map_inv, Circle.coe_inv] at hh
    rw [hh, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  refine (integral_congr_ae (.of_forall hint)).trans ?_
  rw [integral_const, Complex.real_smul]

/-- The derivative of the norm-one log test of an angular piece is `η(J₁)` times the invariant
derivative of the piece along the radial subgroup. -/
private theorem deriv_logTest_angularPiece_eq (τ : ℝ≥0ˣ →ₜ* Iₛ) (X : LCATopologicalLie Jₛ)
    (hX : ∀ t : ℝ, X (Multiplicative.ofAdd t) = QuotientGroup.mk (τ (expLog t)))
    (ω : PontryaginDual J₁) (Ψ : BruhatCompactSupport Jₛ) (v : ℝ → ℂ)
    (hv : ∀ x, v x =
      (Measure.real η univ : ℂ) * (Q(ω, Ψ)).val (QuotientGroup.mk (τ (expLog x)))) (x : ℝ) :
    deriv v x = (Measure.real η univ : ℂ) *
      bruhatDirectionalDeriv X (Q(ω, Ψ)).val (QuotientGroup.mk (τ (expLog x))) := by
  let g : ℝ → ℂ := fun y ↦ (Q(ω, Ψ)).val (QuotientGroup.mk (τ (expLog y)))
  have hvf : v = fun y ↦ (Measure.real η univ : ℂ) * g y := funext hv
  rw [hvf, deriv_const_mul_field']
  show (Measure.real η univ : ℂ) * deriv g x = _
  congr 1
  have h := deriv_comp_add_const g x 0
  rw [zero_add] at h
  rw [← h, bruhatDirectionalDeriv]
  congr 1
  funext t
  have hmk : (QuotientGroup.mk (τ (expLog (t + x))) : Jₛ) =
      QuotientGroup.mk (τ (expLog x)) * QuotientGroup.mk (τ (expLog t)) := by
    rw [mul_comm]
    simp only [ofAdd_add, map_mul, QuotientGroup.mk_mul]
  simp only [g]
  rw [hX, hmk]

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519. Absorption of the archimedean parameters by
the angular pieces (row B5 of #7354). Let `Ψᵢ` be finitely many compact tests on `Jₛ` and `K : ℕ`.
There is a summable `S ≥ 0` on the angular types with the following property. For every type `ω`
and every character `χ₀` of `Jₛ` extending `ω` and trivial on the section `τ` there is `R ≥ 0`
bounding all archimedean shape exponents and weights of `χ₀` (the hypotheses of
`exists_norm_iteratedDeriv_criticalPhase_le_uniform`), such that the norm-one log tests `vᵢ` of
the angular pieces `Q(ω, Ψᵢ)` satisfy `(1 + R)^K ‖vᵢ(x)‖ ≤ S ω` and
`(1 + R)^K ‖vᵢ'(x)‖ ≤ S ω` for all `x`.
Reconstruction: the paper does not sum its estimates over the angular types. `R` is the sum of
the frequencies of `ω` along the one-parameter subgroups `γ_w τ(|γ_w|)⁻¹` and `β_w` of the
norm-one group; along each of them the invariant derivative of `Q(ω, Ψᵢ)` is `-i c` times the
piece, and the invariant derivatives of the pieces are summable over the types
(`bruhatCompactAngularProjection_normal_bruhatDiff`). -/
theorem exists_summable_logTest_angularPiece_le (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) {n : ℕ} (Ψ : Fin n → BruhatCompactSupport Jₛ)
    (K : ℕ) :
    ∃ Sb : PontryaginDual J₁ → ℝ, Summable Sb ∧ (∀ ω, 0 ≤ Sb ω) ∧
      ∀ (ω : PontryaginDual J₁) (χ₀ : PontryaginDual Jₛ), χ₀.comp include₁ = ω →
        (∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) →
        ∃ R : ℝ, 0 ≤ R ∧
          (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
            realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ₀) 0), t, a] → ‖t‖ ≤ R) ∧
          (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
            complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ₀) 0), t, r] →
              ‖t‖ + |(r : ℝ)| ≤ R) ∧
          ∀ (i : Fin n) (v : ℝ → ℂ), (∀ x, v x = ∫ h : J₁,
              (Q(ω, Ψ i)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) →
            ∀ x, (1 + R) ^ K * ‖v x‖ ≤ Sb ω ∧ (1 + R) ^ K * ‖deriv v x‖ ≤ Sb ω := by
  classical
  -- The one-parameter subgroups.
  choose γ hγc hγadd hγfreq using exists_archimedean_oneParameter (F := F) (S := S)
  choose a ha hafreq using fun j : InfinitePlace F × Fin 2 ↦
    exists_oneParameter_normOne τ hτ (γ j.1 j.2) (hγc j.1 j.2) (hγadd j.1 j.2)
  obtain ⟨X, hX⟩ := exists_radial_oneParameter τ
  -- The invariant operators and their summable majorants.
  let D : Fin 2 → bruhatDiffAlgebra Jₛ := ![1, bruhatDiffGenerator X]
  let Dop (e : Fin 2) (o : Option (InfinitePlace F × Fin 2)) : bruhatDiffAlgebra Jₛ :=
    o.elim (D e) fun j ↦ D e * bruhatDiffGenerator (a j) ^ (K + 1)
  choose b hbs hb using fun (i : Fin n) (e : Fin 2) (o : Option (InfinitePlace F × Fin 2)) ↦
    bruhatCompactAngularProjection_normal_bruhatDiff (continuousSIdeleQuotientNorm F S)
      (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
      (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) (Dop e o) (Ψ i)
  have hb0 (i : Fin n) (e : Fin 2) (o) (ω : PontryaginDual J₁) : 0 ≤ b i e o ω :=
    (norm_nonneg _).trans ((hb i e o).1 ω 1)
  let card : ℝ := (Fintype.card (InfinitePlace F × Fin 2) : ℝ) + 1
  have hcard : 0 ≤ card ^ K := pow_nonneg (by positivity) K
  obtain ⟨Sb, hSb⟩ : ∃ Sb : PontryaginDual J₁ → ℝ, ∀ ω,
      Sb ω = Measure.real η univ * (card ^ K * ∑ i, ∑ e, ∑ o, b i e o ω) := ⟨_, fun _ ↦ rfl⟩
  have hη0 : 0 ≤ Measure.real η univ := measureReal_nonneg
  refine ⟨Sb, ?_, fun ω ↦ ?_, fun ω χ₀ hχ₀ hsec ↦ ?_⟩
  · rw [show Sb = fun ω ↦ Measure.real η univ * (card ^ K * ∑ i, ∑ e, ∑ o, b i e o ω) from
      funext hSb]
    exact ((summable_sum fun i _ ↦ summable_sum fun e _ ↦
      summable_sum fun o _ ↦ hbs i e o).mul_left _).mul_left _
  · rw [hSb]
    exact mul_nonneg hη0 (mul_nonneg hcard (Finset.sum_nonneg
      fun i _ ↦ Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun o _ ↦ hb0 i e o ω))
  -- The frequencies of `χ₀`.
  obtain ⟨c, c', h₁, h₂, h₃, h₀, hreal, hcplx⟩ :=
    exists_frequencies_archimedeanShape_le_and_eq_zero χ₀
  let lam (j : InfinitePlace F × Fin 2) : ℝ := ![c j.1, c' j.1] j.2
  have hlam (j : InfinitePlace F × Fin 2) (t : ℝ) :
      (ω ⟨a j (Multiplicative.ofAdd t), ha j t⟩ : ℂ) = Complex.exp (lam j * t * I) := by
    obtain ⟨w, e⟩ := j
    have hf := hγfreq w χ₀ (c w) (c' w) (h₁ w) (h₂ w) (h₃ w) (h₀ w)
    refine hafreq (w, e) χ₀ ω hχ₀ hsec (lam (w, e)) ?_ t
    fin_cases e
    · exact hf.1
    · exact hf.2
  set R : ℝ := ∑ w, (|c w| + |c' w|) with hR
  have hRlam : R = ∑ j, |lam j| := by
    rw [hR, Fintype.sum_prod_type]
    simp [lam, Fin.sum_univ_two]
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun w _ ↦ by positivity
  refine ⟨R, hR0, hreal, hcplx, fun i v hv x ↦ ?_⟩
  -- The bound for one invariant operator.
  have hD (e : Fin 2) (y : Jₛ) : (1 + R) ^ (K + 1) *
      ‖((D e).val ⟨(Q(ω, Ψ i)).val, (Q(ω, Ψ i)).property.1⟩).val y‖ ≤
        card ^ K * ∑ o, b i e o ω := by
    have hsome (j : InfinitePlace F × Fin 2) :
        |lam j| ^ (K + 1) * ‖((D e).val ⟨(Q(ω, Ψ i)).val, (Q(ω, Ψ i)).property.1⟩).val y‖ ≤
          b i e (some j) ω := by
      have h := norm_bruhatDiff_mul_pow_angularProjection (continuousSIdeleQuotientNorm F S)
        (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
        (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) ω (Ψ i)
        (a j) (ha j) (lam j) (hlam j) (D e) (K + 1) y
      rw [← h]
      exact (hb i e (some j)).1 ω y
    have h := one_add_sum_pow_mul_le (fun j ↦ |lam j|) (fun j ↦ abs_nonneg _) K
      (norm_nonneg (((D e).val ⟨(Q(ω, Ψ i)).val, (Q(ω, Ψ i)).property.1⟩).val y))
    rw [hRlam]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (add_le_add ((hb i e none).1 ω y) (Finset.sum_le_sum fun j _ ↦ hsome j)).trans_eq ?_
    exact (Fintype.sum_option (fun o ↦ b i e o ω)).symm
  -- The log test is `η(J₁)` times the piece along the radial subgroup.
  let σ : ℝ → Jₛ := fun x ↦ QuotientGroup.mk (τ (expLog x))
  have hvx := logTest_angularPiece_eq τ ω (Ψ i) v hv
  have hdx := deriv_logTest_angularPiece_eq τ X hX ω (Ψ i) v hvx x
  have hD0 (y : Jₛ) : ((D 0).val ⟨(Q(ω, Ψ i)).val, (Q(ω, Ψ i)).property.1⟩).val y =
      (Q(ω, Ψ i)).val y := rfl
  have hD1 (y : Jₛ) : ((D 1).val ⟨(Q(ω, Ψ i)).val, (Q(ω, Ψ i)).property.1⟩).val y =
      bruhatDirectionalDeriv X (Q(ω, Ψ i)).val y := rfl
  have hpow : (1 + R) ^ K ≤ (1 + R) ^ (K + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ K)
  have hle (e : Fin 2) : Measure.real η univ * (card ^ K * ∑ o, b i e o ω) ≤ Sb ω := by
    have h1 : ∑ o, b i e o ω ≤ ∑ i', ∑ e', ∑ o, b i' e' o ω :=
      (Finset.single_le_sum (f := fun e' ↦ ∑ o, b i e' o ω)
        (fun e' _ ↦ Finset.sum_nonneg fun o _ ↦ hb0 i e' o ω) (Finset.mem_univ e)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ e', ∑ o, b i' e' o ω)
        (fun i' _ ↦ Finset.sum_nonneg fun e' _ ↦ Finset.sum_nonneg fun o _ ↦ hb0 i' e' o ω)
        (Finset.mem_univ i))
    rw [hSb]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hcard) hη0
  have hfinal (z : ℂ) (e : Fin 2) (hz : z = (Measure.real η univ : ℂ) *
      ((D e).val ⟨(Q(ω, Ψ i)).val, (Q(ω, Ψ i)).property.1⟩).val (σ x)) :
      (1 + R) ^ K * ‖z‖ ≤ Sb ω := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
      (hD e (σ x))) hη0).trans (hle e)
  exact ⟨hfinal (v x) 0 ((hvx x).trans
      (congrArg (fun w ↦ (Measure.real η univ : ℂ) * w) (hD0 (σ x)).symm)),
    hfinal (deriv v x) 1
      (hdx.trans (congrArg (fun w ↦ (Measure.real η univ : ℂ) * w) (hD1 (σ x)).symm))⟩

end FrequencyAbsorption

end RiemannMasullo
