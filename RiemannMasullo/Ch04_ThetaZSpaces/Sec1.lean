module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3b
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.UniformSpace.CompactConvergence
import RiemannMasullo.ForMathlib.Analysis.Calculus.ContDiff.LineDeriv
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WithSeminorms
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Barrelled
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.Bochner.Regular
import all RiemannMasullo.Ch03_IdelicZeta.Sec3b
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import all RiemannMasullo.Ch02_AdelicTheta.Sec3
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Real

/-!
# Topological spaces of adelic theta functions and idelic Z-functions

Masullo, §4.1, pp. 141–152. The finite set in the S-local declarations indexes the
finite places. All archimedean places are included.
-/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Topology
open scoped NumberField.AdeleRing NNReal

namespace RiemannMasullo

set_option quotPrecheck false

section MeromorphicTarget

variable {X : Type*} [TopologicalSpace X]
variable (chart : X → ℂ → X) (orderBound : X → WithTop ℤ)

local notation "Regular" => {c : X // 0 ≤ orderBound c}

/-- Paper: §4.1.3, p. 148.
A function on the regular locus admits a continuation with bounded poles if it
extends in the complex coordinates with the prescribed lower bounds on order.
Deviation: The coordinates are centered at each point. The continuation is required
to be analytic at every point where the order bound permits no pole. -/
def HasMeromorphicContinuationWithPoleBound (u : C(Regular, ℂ)) : Prop :=
  ∃ Z : X → ℂ, (∀ c : Regular, Z c = u c) ∧ ∀ c : X,
    let germ := fun z ↦ Z (chart c z)
    MeromorphicAt germ 0 ∧ orderBound c ≤ meromorphicOrderAt germ 0 ∧
      (0 ≤ orderBound c → AnalyticAt ℂ germ 0)

/-- Paper: §4.1.3, p. 148.
The continuation condition is preserved by the complex vector space operations.
These closure properties define the submodule of regular restrictions. -/
theorem meromorphicContinuationWithPoleBound_closed :
    let admissible := HasMeromorphicContinuationWithPoleBound chart orderBound
    admissible 0 ∧ (∀ u v, admissible u → admissible v → admissible (u + v)) ∧
      (∀ (a : ℂ) u, admissible u → admissible (a • u)) := by
  refine ⟨⟨0, fun _ ↦ rfl, fun c ↦ ?_⟩, ?_, ?_⟩
  · refine ⟨analyticAt_const.meromorphicAt, ?_, fun _ ↦ analyticAt_const⟩
    exact le_top.trans_eq (meromorphicOrderAt_eq_top_iff.2
      (Filter.Eventually.of_forall fun _ ↦ rfl)).symm
  · rintro u v ⟨Zu, hu, hZu⟩ ⟨Zv, hv, hZv⟩
    refine ⟨Zu + Zv, fun c ↦ by simp [hu, hv], fun c ↦ ?_⟩
    obtain ⟨mu, ou, au⟩ := hZu c
    obtain ⟨mv, ov, av⟩ := hZv c
    refine ⟨mu.add mv, ?_, fun h ↦ (au h).add (av h)⟩
    exact (le_min ou ov).trans (meromorphicOrderAt_add mu mv)
  · rintro a u ⟨Z, hu, hZ⟩
    refine ⟨a • Z, fun c ↦ by simp [hu], fun c ↦ ?_⟩
    obtain ⟨m, o, an⟩ := hZ c
    refine ⟨m.const_smul a, ?_, fun h ↦ (an h).const_smul⟩
    show orderBound c ≤ meromorphicOrderAt (a • fun z ↦ Z (chart c z)) 0
    by_cases ha : a = 0
    · subst ha
      exact le_top.trans_eq (meromorphicOrderAt_eq_top_iff.2
        (Filter.Eventually.of_forall fun _ ↦ zero_smul ℂ _)).symm
    · rwa [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt ha]

/-- Paper: §4.1.3, p. 148.
Meromorphic functions with bounded poles form a complex vector space with the
compact-open topology of their restrictions to the complement of the allowed poles.
Deviation: We represent the functions by their regular values and use the pole order
bounds and compact convergence topology specified in §4.1.3. -/
def meromorphicWithPoleBound : Submodule ℂ C(Regular, ℂ) where
  carrier := {u | HasMeromorphicContinuationWithPoleBound chart orderBound u}
  zero_mem' := (meromorphicContinuationWithPoleBound_closed chart orderBound).1
  add_mem' := fun hu hv ↦ (meromorphicContinuationWithPoleBound_closed chart orderBound).2.1
    _ _ hu hv
  smul_mem' := (meromorphicContinuationWithPoleBound_closed chart orderBound).2.2

/-- Paper: §4.1.3, p. 148.
With the zero divisor, membership in the meromorphic target amounts to holomorphy. -/
theorem mem_meromorphicWithPoleBound_zero_iff
    (u : C({c : X // 0 ≤ (0 : WithTop ℤ)}, ℂ)) :
    u ∈ meromorphicWithPoleBound chart (fun _ ↦ 0) ↔
      ∀ c : X, AnalyticAt ℂ (fun z ↦ u ⟨chart c z, le_rfl⟩) 0 := by
  constructor
  · rintro ⟨Z, hZ, h⟩ c
    have hZ' : Z = fun x ↦ u ⟨x, le_rfl⟩ := funext fun x ↦ hZ ⟨x, le_rfl⟩
    subst hZ'
    exact (h c).2.2 le_rfl
  · intro h
    refine ⟨fun x ↦ u ⟨x, le_rfl⟩, fun _ ↦ rfl, fun c ↦ ?_⟩
    exact ⟨(h c).meromorphicAt, (h c).meromorphicOrderAt_nonneg, fun _ ↦ h c⟩

/-- Paper: Definition 4.1.1.1(1)–(2), p. 143.
All meromorphic functions on the character surface, in centered norm charts.
Representatives give the same function when they agree off a closed discrete set. -/
def meromorphicInCharts : Submodule ℂ (Filter.Germ (Filter.codiscrete X) ℂ) where
  carrier := {u | ∃ f : X → ℂ, (∀ c, MeromorphicAt (fun z ↦ f (chart c z)) 0) ∧
    Filter.Germ.ofFun f = u}
  zero_mem' := ⟨0, fun _ ↦ analyticAt_const.meromorphicAt, rfl⟩
  add_mem' := fun ⟨f, hf, h⟩ ⟨g, hg, k⟩ ↦
    h ▸ k ▸ ⟨f + g, fun c ↦ (hf c).add (hg c), rfl⟩
  smul_mem' := fun a _ ⟨f, hf, h⟩ ↦ h ▸ ⟨a • f, fun c ↦ (hf c).const_smul a, rfl⟩

/-- Paper: Definition 4.1.1.1(1)–(2), p. 143.
A meromorphic class has a representative meromorphic at the origin of every centered chart. -/
theorem mem_meromorphicInCharts_iff (u : Filter.Germ (Filter.codiscrete X) ℂ) :
    u ∈ meromorphicInCharts chart ↔ ∃ f : X → ℂ,
      (∀ c, MeromorphicAt (fun z ↦ f (chart c z)) 0) ∧ Filter.Germ.ofFun f = u := Iff.rfl

/-- Paper: §4.1.3, p. 148. Taking the class of a bounded-pole continuation is linear
when its regular locus has closed discrete complement. -/
theorem meromorphicContinuationClass_isLinear
    (hreg : {c : X | 0 ≤ orderBound c} ∈ Filter.codiscrete X) :
    IsLinearMap ℂ (fun u : ↥(meromorphicWithPoleBound chart orderBound) ↦
      (Filter.Germ.ofFun u.property.choose : Filter.Germ (Filter.codiscrete X) ℂ)) := by
  constructor
  · intro u v
    change Filter.Germ.ofFun (u + v).property.choose =
      Filter.Germ.ofFun (u.property.choose + v.property.choose)
    exact Filter.Germ.coe_eq.mpr (Filter.mem_of_superset hreg fun c hc ↦ by
      change (u + v).property.choose c = u.property.choose c + v.property.choose c
      rw [(u + v).property.choose_spec.1 ⟨c, hc⟩, u.property.choose_spec.1 ⟨c, hc⟩,
        v.property.choose_spec.1 ⟨c, hc⟩]
      rfl)
  · intro a u
    change Filter.Germ.ofFun (a • u).property.choose =
      Filter.Germ.ofFun (a • u.property.choose)
    exact Filter.Germ.coe_eq.mpr (Filter.mem_of_superset hreg fun c hc ↦ by
      change (a • u).property.choose c = a • u.property.choose c
      rw [(a • u).property.choose_spec.1 ⟨c, hc⟩, u.property.choose_spec.1 ⟨c, hc⟩]
      rfl)

/-- Paper: §4.1.3, p. 148.
Send a function with bounded poles to the class of its meromorphic continuation. -/
def meromorphicWithPoleBoundInclusion
    (hreg : {c : X | 0 ≤ orderBound c} ∈ Filter.codiscrete X) :
    ↥(meromorphicWithPoleBound chart orderBound) →ₗ[ℂ] ↥(meromorphicInCharts chart) :=
  (IsLinearMap.mk' _ (meromorphicContinuationClass_isLinear chart orderBound hreg)).codRestrict _
    fun u ↦ ⟨u.property.choose, fun c ↦ (u.property.choose_spec.2 c).1, rfl⟩

/-- Paper: §4.1.3, p. 148.
Every extension agreeing on the regular locus represents the same meromorphic class. -/
theorem meromorphicWithPoleBoundInclusion_eq
    (hreg : {c : X | 0 ≤ orderBound c} ∈ Filter.codiscrete X)
    (u : ↥(meromorphicWithPoleBound chart orderBound)) (f : X → ℂ)
    (hf : ∀ c : Regular, f c = u.val c) :
    (meromorphicWithPoleBoundInclusion chart orderBound hreg u).val = Filter.Germ.ofFun f := by
  change Filter.Germ.ofFun u.property.choose = Filter.Germ.ofFun f
  exact Filter.Germ.coe_eq.mpr (Filter.mem_of_superset hreg fun c hc ↦
    (u.property.choose_spec.1 ⟨c, hc⟩).trans (hf ⟨c, hc⟩).symm)

end MeromorphicTarget

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "ℬ𝔽" => SchwartzBruhat (Multiplicative 𝔸[F])
local notation "ℬₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "X𝔽" => QuasiCharacter C𝔽
local notation "Xₛ" => QuasiCharacter Jₛ
local notation "m𝔽" => ideleClassNorm F
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "normChart𝔽" => quasiCharacterNormTwist (G := C𝔽) m𝔽
  (isProperMap_ideleClassNorm F).continuous
local notation "normChartₛ" => quasiCharacterNormTwist (G := Jₛ) mₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous

/-- Paper: Definition 4.1.1.1(1), p. 143.
The possible global poles are simple and occur at the trivial and norm characters. -/
def globalIdelicOrderBound (c : X𝔽) : WithTop ℤ :=
  open Classical in
  if c = 1 ∨ c = ideleClassNormTwist (1 : PontryaginDual C𝔽) 1 then -1 else 0

/-- Paper: Definition 4.1.1.1(1), p. 143.
The trivial character allows a simple pole and the squared norm character allows none. -/
theorem globalIdelicOrderBound_one_and_normSquared :
    globalIdelicOrderBound (1 : X𝔽) = -1 ∧
      globalIdelicOrderBound (ideleClassNormTwist (1 : PontryaginDual C𝔽) 2) = 0 := by
  refine ⟨ite_eq_left (Or.inl rfl), ite_eq_right ?_⟩
  obtain ⟨g, hg⟩ :=
    (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.1 (Units.mk0 (2 : ℝ≥0) two_ne_zero)
  have hval : ∀ s : ℂ, ideleClassNormTwist (1 : PontryaginDual C𝔽) s g = (2 : ℂ) ^ s := by
    intro s
    change (((1 : PontryaginDual C𝔽) g : Circle) : ℂ) *
      (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ s = _
    rw [hg]
    simp
  rintro (h | h)
  · have := DFunLike.congr_fun h g
    rw [hval] at this
    norm_num at this
  · have := DFunLike.congr_fun h g
    rw [hval, hval] at this
    norm_num at this

local notation "globalMeromorphic" =>
  meromorphicWithPoleBound (X := X𝔽) normChart𝔽 (globalIdelicOrderBound (F := F))

section NormCoordinates

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (m : G →* ℝ≥0ˣ)
local notation "unitaryChar" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)

/-- Subtracting the real abscissa from a quasi-character makes it unitary. -/
private theorem exists_unitary_normTwist [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (c : QuasiCharacter G) :
    ∃ (χ : PontryaginDual G) (s : ℂ), quasiCharacterNormTwist m hm.continuous
      ((unitaryChar).comp χ) s = c := by
  let s := quasiCharacterAbscissa m hm hne c
  let d := quasiCharacterNormTwist m hm.continuous c (-(s : ℂ))
  have hpos (g : G) : 0 < ((m g : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hd (g : G) : ‖d g‖ = 1 := by
    change ‖c g * (((m g : ℝ≥0) : ℝ) : ℂ) ^ (-(s : ℂ))‖ = 1
    rw [norm_mul, norm_quasiCharacter_eq_rpow_abscissa m hm hne,
      Complex.norm_cpow_eq_rpow_re_of_pos (hpos g), Complex.neg_re, Complex.ofReal_re]
    exact (Real.rpow_add (hpos g) s (-s)).symm.trans (by simp)
  let χ : PontryaginDual G :=
    { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (hd g)⟩
      map_one' := Circle.ext (map_one d)
      map_mul' := fun x y ↦ Circle.ext (map_mul d x y)
      continuous_toFun := d.continuous.subtype_mk _ }
  refine ⟨χ, s, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  change c g * _ ^ (-(s : ℂ)) * _ ^ (s : ℂ) = c g
  rw [mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hpos g).ne'),
    neg_add_cancel, Complex.cpow_zero, mul_one]

/-- Changing the center of the norm coordinate translates its complex argument. -/
private theorem normTwist_normTwist (hm : Continuous m) (c : QuasiCharacter G) (s z : ℂ) :
    quasiCharacterNormTwist m hm (quasiCharacterNormTwist m hm c s) z =
      quasiCharacterNormTwist m hm c (z + s) := by
  ext1 g
  let N : ℂ := (((m g : ℝ≥0) : ℝ) : ℂ)
  change c g * N ^ s * N ^ z = c g * N ^ (z + s)
  rw [add_comm, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (m g).ne_zero)), mul_assoc]

/-- Continuity at zero in the centered norm chart gives continuity at its center. -/
private theorem continuousAt_of_normTwist (hm : Continuous m) (hchart : HasNormTwistCharts m)
    {Z : QuasiCharacter G → ℂ} (c : QuasiCharacter G)
    (h : ContinuousAt (fun z ↦ Z (quasiCharacterNormTwist m hm c z)) 0) :
    ContinuousAt Z c := by
  obtain ⟨e, hc, he, hinv⟩ := hchart c
  rw [← he] at h
  refine (h.comp (e.continuousAt hc)).congr ?_
  filter_upwards [e.open_source.mem_nhds hc] with x hx
  change Z (quasiCharacterNormTwist m hm c (e x)) = Z x
  congr 1
  exact (ContinuousMonoidHom.ext fun g ↦ (hinv _ (e.map_source hx) g).symm).trans (e.left_inv hx)

end NormCoordinates

/-- Every idele class quasi-character is a complex norm twist of a unitary character. -/
theorem exists_ideleClassNormTwist (c : X𝔽) :
    ∃ (χ : PontryaginDual C𝔽) (s : ℂ), ideleClassNormTwist χ s = c := by
  let : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let : LocallyCompactSpace C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
  exact exists_unitary_normTwist m𝔽 (isProperMap_ideleClassNorm F) ideleClassNorm_ne_one c

private theorem globalZ_centered (f : ℬ𝔽) (c : X𝔽) :
    let Z := fun z ↦ globalIdelicZFunction f (normChart𝔽 c z)
    MeromorphicAt Z 0 ∧ globalIdelicOrderBound c ≤ meromorphicOrderAt Z 0 ∧
      (0 ≤ globalIdelicOrderBound c → AnalyticAt ℂ Z 0) := by
  obtain ⟨χ, s, rfl⟩ := exists_ideleClassNormTwist c
  let Z := fun z ↦ globalIdelicZFunction f (ideleClassNormTwist χ z)
  have hshift (z : ℂ) : normChart𝔽 (ideleClassNormTwist χ s) z = ideleClassNormTwist χ (z + s) :=
    normTwist_normTwist _ _ _ s z
  simp only [hshift]
  change MeromorphicAt (fun z ↦ Z (z + s)) 0 ∧ _ ∧ _
  have hnf : MeromorphicNFAt (fun z ↦ Z (z + s)) 0 :=
    meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.mpr (by
      simpa only [zero_add] using globalIdelicZFunction_meromorphic f χ (Set.mem_univ s))
  have ho : globalIdelicOrderBound (ideleClassNormTwist χ s) ≤
      meromorphicOrderAt (fun z ↦ Z (z + s)) 0 := by
    rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, zero_add, globalIdelicOrderBound]
    split_ifs with hp
    · exact (globalIdelicZFunction_poles f χ).2 s
    · exact ((globalIdelicZFunction_poles f χ).1 s (not_or.mp hp)).meromorphicOrderAt_nonneg
  exact ⟨hnf.meromorphicAt, ho, fun h ↦ hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp (h.trans ho)⟩

/-- Paper: Definition 4.1.1.1(1), p. 143.
The global Z-function is continuous on the locus with no allowed pole. -/
theorem globalIdelicZFunction_continuous_regular (f : ℬ𝔽) :
    Continuous (fun c : {c : X𝔽 // 0 ≤ globalIdelicOrderBound c} ↦
      globalIdelicZFunction f c.val) := by
  refine continuous_iff_continuousAt.mpr fun c ↦ ?_
  exact (continuousAt_of_normTwist _ _ (ideleClass_hasNormTwistCharts F) c.val
    ((globalZ_centered f c.val).2.2 c.property).continuousAt).comp continuous_subtype_val.continuousAt

local notation "globalZValues" => fun f : ℬ𝔽 ↦
  (⟨fun c ↦ globalIdelicZFunction f c.val, globalIdelicZFunction_continuous_regular f⟩ :
    C({c : X𝔽 // 0 ≤ globalIdelicOrderBound c}, ℂ))

/-- Paper: Definition 4.1.1.1(1), p. 143.
The global Z-function satisfies the prescribed global pole bounds. -/
theorem globalIdelicZFunction_mem (f : ℬ𝔽) :
    globalZValues f ∈ globalMeromorphic := ⟨globalIdelicZFunction f, fun _ ↦ rfl, globalZ_centered f⟩

/-- Paper: Definition 4.1.1.1(1), p. 143.
The regular values of global Z-functions depend complex linearly on the test function. -/
theorem globalIdelicZFunction_isLinear :
    IsLinearMap ℂ (globalZValues : ℬ𝔽 → _) := by
  classical
  let : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let : LocallyCompactSpace C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
  have hpos (g : C𝔽) : 0 < ((ideleClassNorm F g : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  have hne (g : C𝔽) : (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpos g).ne'
  -- Every quasi-character lies on a norm-twist chart of a unitary character.
  have hdecomp (c : X𝔽) : ∃ (χ : PontryaginDual C𝔽) (s : ℂ), ideleClassNormTwist χ s = c := by
    let s := quasiCharacterAbscissa (ideleClassNorm F) (isProperMap_ideleClassNorm F)
      (ideleClassNorm_ne_one (F := F)) c
    let d := c * ideleClassNormTwist (1 : PontryaginDual C𝔽) (-(s : ℂ))
    have hd (g : C𝔽) : ‖d g‖ = 1 := by
      change ‖c g * (1 * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (-(s : ℂ)))‖ = 1
      rw [one_mul, norm_mul, norm_quasiCharacter_eq_rpow_abscissa _
        (isProperMap_ideleClassNorm F) (ideleClassNorm_ne_one (F := F)),
        Complex.norm_cpow_eq_rpow_re_of_pos (hpos g), Complex.neg_re, Complex.ofReal_re]
      change ((ideleClassNorm F g : ℝ≥0) : ℝ) ^ s * ((ideleClassNorm F g : ℝ≥0) : ℝ) ^ (-s) = 1
      rw [← Real.rpow_add (hpos g), add_neg_cancel, Real.rpow_zero]
    let χ : PontryaginDual C𝔽 :=
      { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (hd g)⟩
        map_one' := Circle.ext (map_one d)
        map_mul' := fun g h ↦ Circle.ext (map_mul d g h)
        continuous_toFun := d.continuous.subtype_mk _ }
    refine ⟨χ, s, ?_⟩
    ext1 g
    change (c g * (1 * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (-(s : ℂ)))) *
      (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (s : ℂ) = c g
    rw [one_mul, mul_assoc, ← Complex.cpow_add _ _ (hne g), neg_add_cancel, Complex.cpow_zero,
      mul_one]
  -- The norm-twist chart centred at a point of such a chart is a translate of it.
  have hchart (χ : PontryaginDual C𝔽) (w z : ℂ) :
      normChart𝔽 (ideleClassNormTwist χ w) z = ideleClassNormTwist χ (w + z) := by
    ext1 g
    change ((χ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ w) *
      (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ z =
        (χ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ (w + z)
    rw [Complex.cpow_add _ _ (hne g), mul_assoc]
  have habs (χ : PontryaginDual C𝔽) (s : ℂ) :
      quasiCharacterAbscissa (ideleClassNorm F) (isProperMap_ideleClassNorm F)
        (ideleClassNorm_ne_one (F := F)) (ideleClassNormTwist χ s) = s.re :=
    quasiCharacterAbscissa_ideleClassNormTwist χ s
  have habs₁ : quasiCharacterAbscissa (ideleClassNorm F) (isProperMap_ideleClassNorm F)
      (ideleClassNorm_ne_one (F := F)) (1 : X𝔽) = 0 := by
    have := quasiCharacterAbscissa_of_unitary_twist (ideleClassNorm F)
      (isProperMap_ideleClassNorm F) (ideleClassNorm_ne_one (F := F)) (1 : X𝔽)
      (1 : PontryaginDual C𝔽) 0 (fun g ↦ by simp)
    simpa using this
  -- To the right of one every quasi-character is regular.
  have hregular (χ : PontryaginDual C𝔽) (w : ℂ) (hw : 1 < w.re) :
      0 ≤ globalIdelicOrderBound (ideleClassNormTwist χ w) := by
    have h₁ : ideleClassNormTwist χ w ≠ 1 := fun h ↦ by
      have := habs χ w
      rw [h, habs₁] at this
      linarith
    have h₂ : ideleClassNormTwist χ w ≠ ideleClassNormTwist (1 : PontryaginDual C𝔽) 1 :=
      fun h ↦ by
        have := habs χ w
        rw [h, habs] at this
        simp only [Complex.one_re] at this
        linarith
    simp [globalIdelicOrderBound, h₁, h₂]
  -- Linear relations between zeta integrals to the right of one persist at regular points.
  have key (f₁ f₂ f₃ : ℬ𝔽) (a b : ℂ)
      (hI : ∀ c : X𝔽, c ∈ (relativeRightHalfPlane (G := C𝔽) (ideleClassNorm F)
        (isProperMap_ideleClassNorm F) (ideleClassNorm_ne_one (F := F)) 1 : Set X𝔽) →
        globalIdelicZetaIntegral f₃ c =
          a * globalIdelicZetaIntegral f₁ c + b * globalIdelicZetaIntegral f₂ c)
      (c : X𝔽) (hc : 0 ≤ globalIdelicOrderBound c) :
      globalIdelicZFunction f₃ c =
        a * globalIdelicZFunction f₁ c + b * globalIdelicZFunction f₂ c := by
    obtain ⟨χ, s₀, rfl⟩ := hdecomp c
    obtain ⟨Z₁, hZ₁, h₁⟩ := globalIdelicZFunction_mem f₁
    obtain ⟨Z₂, hZ₂, h₂⟩ := globalIdelicZFunction_mem f₂
    obtain ⟨Z₃, hZ₃, h₃⟩ := globalIdelicZFunction_mem f₃
    have hM (Z : X𝔽 → ℂ)
        (hZ : ∀ c : X𝔽, MeromorphicAt (fun z ↦ Z (normChart𝔽 c z)) 0) (w : ℂ) :
        MeromorphicAt (fun w ↦ Z (ideleClassNormTwist χ w)) w := by
      have h := hZ (ideleClassNormTwist χ w)
      simp only [hchart] at h
      have h' : MeromorphicAt ((fun w ↦ Z (ideleClassNormTwist χ w)) ∘ (· + w)) 0 := by
        simpa only [Function.comp_def, add_comm] using h
      simpa using meromorphicAt_comp_add_const_iff_meromorphicAt.mp h'
    have hA (Z : X𝔽 → ℂ)
        (hZ : AnalyticAt ℂ (fun z ↦ Z (normChart𝔽 (ideleClassNormTwist χ s₀) z)) 0) :
        AnalyticAt ℂ (fun w ↦ Z (ideleClassNormTwist χ w)) s₀ := by
      simp only [hchart] at hZ
      have h := hZ.comp_of_eq
        (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun w : ℂ ↦ w - s₀) s₀)
        (sub_self s₀)
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, add_sub_cancel] using h
    let D : ℂ → ℂ := fun w ↦ Z₃ (ideleClassNormTwist χ w) -
      (a * Z₁ (ideleClassNormTwist χ w) + b * Z₂ (ideleClassNormTwist χ w))
    have hDM : MeromorphicOn D Set.univ := fun w _ ↦
      (hM Z₃ (fun c ↦ (h₃ c).1) w).sub
        ((analyticAt_const.meromorphicAt.mul (hM Z₁ (fun c ↦ (h₁ c).1) w)).add
          (analyticAt_const.meromorphicAt.mul (hM Z₂ (fun c ↦ (h₂ c).1) w)))
    have hDA : AnalyticAt ℂ D s₀ :=
      (hA Z₃ ((h₃ _).2.2 hc)).sub ((analyticAt_const.mul (hA Z₁ ((h₁ _).2.2 hc))).add
        (analyticAt_const.mul (hA Z₂ ((h₂ _).2.2 hc))))
    have hval (Z : X𝔽 → ℂ) (f : ℬ𝔽) (hZ : ∀ c : {c : X𝔽 // 0 ≤ globalIdelicOrderBound c},
        Z c = globalZValues f c) (c : X𝔽) (hc : 0 ≤ globalIdelicOrderBound c) :
        Z c = globalIdelicZFunction f c :=
      hZ ⟨c, hc⟩
    have hEq (w : ℂ) (hw : 1 < w.re) : D w = 0 := by
      have hm : ideleClassNormTwist χ w ∈ (relativeRightHalfPlane (G := C𝔽) (ideleClassNorm F)
          (isProperMap_ideleClassNorm F) (ideleClassNorm_ne_one (F := F)) 1 : Set X𝔽) := by
        change 1 < quasiCharacterAbscissa _ _ _ _
        rwa [habs]
      have hr := hregular χ w hw
      simp only [D, hval Z₁ f₁ hZ₁ _ hr, hval Z₂ f₂ hZ₂ _ hr, hval Z₃ f₃ hZ₃ _ hr,
        globalIdelicZFunction_eq_integral _ hm, hI _ hm, sub_self]
    have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have htop : meromorphicOrderAt D 2 = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr ((hnear.mono hEq).filter_mono nhdsWithin_le_nhds)
    have ho := hDM.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) (Set.mem_univ s₀) htop
    have hloc : D =ᶠ[𝓝[≠] s₀] fun _ ↦ 0 := meromorphicOrderAt_eq_top_iff.mp ho
    have hD₀ : D s₀ = 0 :=
      tendsto_nhds_unique (hDA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hloc.symm)
    rw [← hval Z₁ f₁ hZ₁ _ hc, ← hval Z₂ f₂ hZ₂ _ hc, ← hval Z₃ f₃ hZ₃ _ hc]
    exact sub_eq_zero.mp hD₀
  refine ⟨fun f g ↦ ?_, fun a f ↦ ?_⟩
  · ext c
    change globalIdelicZFunction (f + g) c.val =
      globalIdelicZFunction f c.val + globalIdelicZFunction g c.val
    have h := key f g (f + g) 1 1 (fun c hc ↦
      ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        add_mul (f (Multiplicative.ofAdd x.val)) (g (Multiplicative.ofAdd x.val))
          (c (QuotientGroup.mk x)))).trans
        (integral_add (globalIdelicZetaIntegral_integrable f c hc)
          (globalIdelicZetaIntegral_integrable g c hc))).trans
        (congrArg₂ (· + ·) (one_mul _).symm (one_mul _).symm)) c.val c.property
    exact h.trans (congrArg₂ (· + ·) (one_mul _) (one_mul _))
  · ext c
    change globalIdelicZFunction (a • f) c.val = a * globalIdelicZFunction f c.val
    have h := key f f (a • f) a 0 (fun c hc ↦
      ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        mul_assoc a (f (Multiplicative.ofAdd x.val)) (c (QuotientGroup.mk x)))).trans
        (integral_const_mul a _)).trans
        ((add_zero _).symm.trans (congrArg (_ + ·) (zero_mul _).symm))) c.val c.property
    exact h.trans ((congrArg (_ + ·) (zero_mul _)).trans (add_zero _))

/-- The global fixed-divisor map supplies the regular values and compact-convergence
topology used in Lemma 4.1.3.1 and in §4.2, §5.3 and §§8.5–8.6. -/
def globalIdelicMellin_prev : ℬ𝔽 →ₗ[ℂ] ↥globalMeromorphic :=
  LinearMap.codRestrict globalMeromorphic
    (IsLinearMap.mk' globalZValues globalIdelicZFunction_isLinear) globalIdelicZFunction_mem

/-- Paper: Definition 4.1.1.1(1), p. 143.
The complement of the allowed global poles is codiscrete. -/
theorem globalIdelicOrderBound_regular_codiscrete :
    {c : X𝔽 | 0 ≤ globalIdelicOrderBound c} ∈ Filter.codiscrete X𝔽 := by
  filter_upwards [(Set.finite_singleton (1 : X𝔽)).compl_mem_codiscrete,
    (Set.finite_singleton (ideleClassNormTwist (1 : PontryaginDual C𝔽) 1)).compl_mem_codiscrete]
    with c hc₁ hc₂
  have hn : ¬ (c = 1 ∨ c = ideleClassNormTwist (1 : PontryaginDual C𝔽) 1) :=
    not_or.mpr ⟨hc₁, hc₂⟩
  rw [globalIdelicOrderBound, ite_eq_right hn]

local notation "globalMellinIncl" =>
  meromorphicWithPoleBoundInclusion normChart𝔽 globalIdelicOrderBound (globalIdelicOrderBound_regular_codiscrete (F := F))

/-- Paper: Definition 4.1.1.1(1), p. 143.
The global idelic Mellin transform into all meromorphic functions on the character space. -/
def globalIdelicMellin : ℬ𝔽 →ₗ[ℂ] ↥(meromorphicInCharts normChart𝔽) :=
  (globalMellinIncl).comp (globalIdelicMellin_prev (F := F))

/-- Paper: Definition 4.1.1.1(1), p. 143.
The continued global zeta integral represents the transform. -/
theorem globalIdelicMellin_apply (f : ℬ𝔽) :
    (globalIdelicMellin (F := F) f).val = Filter.Germ.ofFun (globalIdelicZFunction f) :=
  meromorphicWithPoleBoundInclusion_eq _ _ globalIdelicOrderBound_regular_codiscrete _ _ (fun _ ↦ rfl)

/-- Paper: Definition 4.1.1.1(1), p. 143.
The image in all meromorphic functions lies in the space with the prescribed global poles. -/
theorem globalIdelicMellin_range_le :
    (globalIdelicMellin (F := F)).range ≤ (globalMellinIncl).range :=
  LinearMap.range_comp_le_range globalIdelicMellin_prev _

/-- Paper: Definition 4.1.1.1(2), p. 143.
The polar part of the divisor of ρ_S gives the lower order bound for the S-local image. -/
def sLocalIdelicOrderBound (c : Xₛ) : WithTop ℤ :=
  min 0 (meromorphicOrderAt (fun z ↦ sLocalRhoFactor (F := F) (S := S) (normChartₛ c z)) 0)

open Filter Set in
/-- Paper: Definition 4.1.1.1(2), p. 143.
For the rational field with only the real place, the trivial character allows a simple pole
and the norm character allows no pole. -/
theorem sLocalIdelicOrderBound_rat_archimedean :
    sLocalIdelicOrderBound (F := ℚ) (S := ∅) 1 = -1 ∧
      sLocalIdelicOrderBound (F := ℚ) (S := ∅)
        (quasiCharacterNormTwist (G := SIdeleQuotient ℚ ∅) (sIdeleQuotientNorm ℚ ∅)
          (isProperMap_sIdeleQuotientNorm ℚ ∅).continuous 1 1) = 0 := by
  let m := sIdeleQuotientNorm ℚ ∅
  let hm := (isProperMap_sIdeleQuotientNorm ℚ ∅).continuous
  let chart := quasiCharacterNormTwist (G := SIdeleQuotient ℚ ∅) m hm (1 : QuasiCharacter (SIdeleQuotient ℚ ∅))
  let ρ := fun z ↦ sLocalRhoFactor (chart z)
  have hΓ (z : ℂ) : sLocalHeckeL (chart z) = Complex.Gammaℝ z := by
    rw [sLocalHeckeL_archimedean, InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (by simp),
      InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (by simp), pow_one, pow_zero, mul_one]
  have hr : ρ =ᶠ[𝓝[≠] 0] fun z ↦ Complex.Gammaℝ z / Complex.Gammaℝ (1 - z) := by
    filter_upwards [nhdsNE_le_codiscrete (0 : ℂ)
      (sLocalRhoFactor_eq_epsilon_mul (1 : PontryaginDual (SIdeleQuotient ℚ ∅)))] with z hz
    let U := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
    have hdual : dualQuasiCharacter (G := SIdeleQuotient ℚ ∅) m hm (chart z) = chart (1 - z) :=
      (sLocal_dual_chart (1 : PontryaginDual (SIdeleQuotient ℚ ∅)) z).trans
        (congrArg (fun χ ↦ quasiCharacterNormTwist (G := SIdeleQuotient ℚ ∅) m hm
          (U.comp χ) (1 - z)) inv_one)
    change ρ z = sLocalEpsilonFactor (chart z) * (sLocalHeckeL (chart z) /
      sLocalHeckeL (dualQuasiCharacter (G := SIdeleQuotient ℚ ∅) m hm (chart z))) at hz
    rw [hdual, hΓ, hΓ, show sLocalEpsilonFactor (chart z) = 1 from
      sLocalEpsilonFactor_archimedean_trivial z, one_mul] at hz
    exact hz
  have hden : ContinuousAt (fun z : ℂ ↦ Complex.Gammaℝ (1 - z)) 0 := by
    have h : ContinuousAt Complex.Gammaℝ (1 - (0 : ℂ)) := by
      simpa only [sub_zero] using Complex.hasDerivAt_Gammaℝ_one.continuousAt
    exact h.comp (continuous_const.sub continuous_id).continuousAt
  have hlim : Filter.Tendsto (id * ρ) (𝓝[≠] 0) (𝓝 (2 : ℂ)) := by
    have h := Complex.Gammaℝ_residue_zero.div (hden.tendsto.mono_left nhdsWithin_le_nhds)
      (by simp [Complex.Gammaℝ_one])
    apply Filter.Tendsto.congr' _ (by simpa [Complex.Gammaℝ_one] using h)
    exact hr.mono fun z hz ↦ by simp only [Pi.mul_apply, Pi.div_apply, id_eq, hz, mul_div_assoc]
  have hmρ : MeromorphicAt ρ 0 := sLocalRhoFactor_meromorphic
    (1 : PontryaginDual (SIdeleQuotient ℚ ∅)) 0
  have ho := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
    ((MeromorphicAt.id 0).mul hmρ)).mp ⟨2, two_ne_zero, hlim⟩
  rw [meromorphicOrderAt_mul (MeromorphicAt.id _) hmρ, meromorphicOrderAt_id] at ho
  have hp : meromorphicOrderAt ρ 0 = -1 := by
    generalize meromorphicOrderAt ρ 0 = k at *
    induction k using WithTop.recTopCoe with
    | top => simp at ho
    | coe k =>
      have he : (1 : ℤ) + k = 0 := WithTop.coe_injective ho
      exact congrArg (fun a : ℤ ↦ (a : WithTop ℤ)) (show k = -1 by omega)
  constructor
  · change min 0 (meromorphicOrderAt ρ 0) = -1
    rw [hp]
    exact min_eq_right (WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ 0 by decide))
  · change min 0 (meromorphicOrderAt
        (fun z ↦ sLocalRhoFactor (quasiCharacterNormTwist (G := SIdeleQuotient ℚ ∅) m hm (chart 1) z)) 0) = 0
    apply min_eq_left
    have ha := sLocalRhoFactor_iteratedDeriv_analyticOn
      (1 : PontryaginDual (SIdeleQuotient ℚ ∅)) 0 1 (by norm_num)
    rw [iteratedDeriv_zero] at ha
    have h1 : AnalyticAt ℂ ρ (1 + 0) := by rw [add_zero]; exact ha
    have h := h1.comp (show AnalyticAt ℂ (fun z ↦ 1 + z) 0 by fun_prop)
    have shift (z : ℂ) : quasiCharacterNormTwist (G := SIdeleQuotient ℚ ∅) m hm (chart 1) z =
        chart (1 + z) := sLocal_chart_twist (1 : PontryaginDual (SIdeleQuotient ℚ ∅)) 1 z
    simp only [shift]
    exact h.meromorphicOrderAt_nonneg

local notation "sLocalMeromorphic" =>
  meromorphicWithPoleBound (X := Xₛ) normChartₛ (sLocalIdelicOrderBound (F := F) (S := S))

local notation "unitaryₛ(" χ ")" => normChartₛ
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

private theorem exists_sLocalNormTwist (c : Xₛ) :
    ∃ (χ : PontryaginDual Jₛ) (s : ℂ), unitaryₛ(χ) s = c := by
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
  obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
  exact exists_unitary_normTwist (G := Jₛ) mₛ (isProperMap_sIdeleQuotientNorm F S)
    ⟨σ t, (hσ t).trans_ne ht⟩ c

private theorem sLocalOrderBound_chart (χ : PontryaginDual Jₛ) (s : ℂ) :
    sLocalIdelicOrderBound (unitaryₛ(χ) s) =
      min 0 (meromorphicOrderAt (fun z ↦ sLocalRhoFactor (unitaryₛ(χ) z)) s) := by
  let ρ := fun z ↦ sLocalRhoFactor (unitaryₛ(χ) z)
  simp only [sLocalIdelicOrderBound, normTwist_normTwist]
  change min 0 (meromorphicOrderAt (fun z ↦ ρ (z + s)) 0) = min 0 (meromorphicOrderAt ρ s)
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, zero_add]

private theorem sLocalZ_centered (f : ℬₛ) (c : Xₛ) :
    let Z := fun z ↦ sLocalIdelicZFunction f (normChartₛ c z)
    MeromorphicAt Z 0 ∧ sLocalIdelicOrderBound c ≤ meromorphicOrderAt Z 0 ∧
      (0 ≤ sLocalIdelicOrderBound c → AnalyticAt ℂ Z 0) := by
  obtain ⟨χ, s, rfl⟩ := exists_sLocalNormTwist c
  let Z := fun z ↦ sLocalIdelicZFunction f (unitaryₛ(χ) z)
  have hnf : MeromorphicNFAt (fun z ↦ Z (z + s)) 0 :=
    meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.mpr (by
      simpa only [zero_add] using sLocalIdelicZFunction_meromorphic f χ (Set.mem_univ s))
  have ho : sLocalIdelicOrderBound (unitaryₛ(χ) s) ≤ meromorphicOrderAt (fun z ↦ Z (z + s)) 0 := by
    rw [sLocalOrderBound_chart, meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, zero_add]
    exact sLocalIdelicZFunction_poles f χ s
  simp only [normTwist_normTwist]
  exact ⟨hnf.meromorphicAt, ho, fun h ↦ hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp (h.trans ho)⟩

/-- Paper: Definition 4.1.1.1(2), p. 143.
The S-local Z-function is continuous on the locus with no allowed pole. -/
theorem sLocalIdelicZFunction_continuous_regular (f : ℬₛ) :
    Continuous (fun c : {c : Xₛ // 0 ≤ sLocalIdelicOrderBound c} ↦
      sLocalIdelicZFunction f c.val) := by
  refine continuous_iff_continuousAt.mpr fun c ↦ ?_
  exact (continuousAt_of_normTwist _ _ (sIdeleQuotient_hasNormTwistCharts F S) c.val
    ((sLocalZ_centered f c.val).2.2 c.property).continuousAt).comp continuous_subtype_val.continuousAt

local notation "sLocalZValues" => fun f : ℬₛ ↦
  (⟨fun c ↦ sLocalIdelicZFunction f c.val, sLocalIdelicZFunction_continuous_regular f⟩ :
    C({c : Xₛ // 0 ≤ sLocalIdelicOrderBound c}, ℂ))

/-- Paper: Definition 4.1.1.1(2), p. 143.
The S-local Z-function satisfies the prescribed S-local pole bounds. -/
theorem sLocalIdelicZFunction_mem (f : ℬₛ) :
    sLocalZValues f ∈ sLocalMeromorphic := ⟨sLocalIdelicZFunction f, fun _ ↦ rfl, sLocalZ_centered f⟩

/-- Paper: Definition 4.1.1.1(2), p. 143.
The regular values of S-local Z-functions depend complex linearly on the test function. -/
theorem sLocalIdelicZFunction_isLinear :
    IsLinearMap ℂ (sLocalZValues : ℬₛ → _) := by
  classical
  let u : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  have : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  have hpos (g : Jₛ) : 0 < ((mₛ g : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hne (g : Jₛ) : (((mₛ g : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpos g).ne'
  have hm : ∃ x, mₛ x ≠ 1 := by
    obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
    obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
    exact ⟨σ t, (hσ t).trans_ne ht⟩
  -- Every quasi-character lies on a norm-twist chart of a unitary character.
  have hdecomp (c : Xₛ) : ∃ (χ : PontryaginDual Jₛ) (s : ℂ), normChartₛ (u.comp χ) s = c := by
    let s := quasiCharacterAbscissa (G := Jₛ) mₛ (isProperMap_sIdeleQuotientNorm F S) hm c
    let d := normChartₛ c (-(s : ℂ))
    have hd (g : Jₛ) : ‖d g‖ = 1 := by
      change ‖c g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (-(s : ℂ))‖ = 1
      rw [norm_mul, norm_quasiCharacter_eq_rpow_abscissa (G := Jₛ) mₛ
        (isProperMap_sIdeleQuotientNorm F S) hm,
        Complex.norm_cpow_eq_rpow_re_of_pos (hpos g), Complex.neg_re, Complex.ofReal_re]
      change ((mₛ g : ℝ≥0) : ℝ) ^ s * ((mₛ g : ℝ≥0) : ℝ) ^ (-s) = 1
      rw [← Real.rpow_add (hpos g), add_neg_cancel, Real.rpow_zero]
    let χ : PontryaginDual Jₛ :=
      { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (hd g)⟩
        map_one' := Circle.ext (map_one d)
        map_mul' := fun g h ↦ Circle.ext (map_mul d g h)
        continuous_toFun := d.continuous.subtype_mk _ }
    refine ⟨χ, s, ?_⟩
    ext1 g
    change (c g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (-(s : ℂ))) * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (s : ℂ) =
      c g
    rw [mul_assoc, ← Complex.cpow_add _ _ (hne g), neg_add_cancel, Complex.cpow_zero, mul_one]
  -- The norm-twist chart centred at a point of a chart is a translate of it.
  have hchart (c : Xₛ) (w z : ℂ) : normChartₛ (normChartₛ c w) z = normChartₛ c (w + z) := by
    ext1 g
    change (c g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ w) * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ z =
      c g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (w + z)
    rw [Complex.cpow_add _ _ (hne g), mul_assoc]
  -- Linear relations between zeta integrals on the positive half-plane persist at regular points.
  have key (f₁ f₂ f₃ : ℬₛ) (a b : ℂ)
      (hI : ∀ (χ : PontryaginDual Jₛ) (s : ℂ), 0 < s.re →
        sLocalIdelicZetaIntegral f₃ (normChartₛ (u.comp χ) s) =
          a * sLocalIdelicZetaIntegral f₁ (normChartₛ (u.comp χ) s) +
            b * sLocalIdelicZetaIntegral f₂ (normChartₛ (u.comp χ) s))
      (c : Xₛ) (hc : 0 ≤ sLocalIdelicOrderBound c) :
      sLocalIdelicZFunction f₃ c =
        a * sLocalIdelicZFunction f₁ c + b * sLocalIdelicZFunction f₂ c := by
    obtain ⟨χ, s₀, rfl⟩ := hdecomp c
    have hρ : 0 ≤ min 0 (meromorphicOrderAt
        (fun z ↦ sLocalRhoFactor (F := F) (S := S) (normChartₛ (u.comp χ) z)) s₀) := by
      have h := hc
      simp only [sLocalIdelicOrderBound, hchart] at h
      have e : meromorphicOrderAt
          (fun z ↦ sLocalRhoFactor (F := F) (S := S) (normChartₛ (u.comp χ) (s₀ + z))) 0 =
          meromorphicOrderAt
            (fun z ↦ sLocalRhoFactor (F := F) (S := S) (normChartₛ (u.comp χ) z)) s₀ := by
        have := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := (0 : ℂ)) (c := s₀)
          (f := fun z ↦ sLocalRhoFactor (F := F) (S := S) (normChartₛ (u.comp χ) z))
        simpa only [Function.comp_def, add_comm, zero_add, add_zero] using this
      rwa [e] at h
    have hA (f : ℬₛ) :
        AnalyticAt ℂ (fun w ↦ sLocalIdelicZFunction f (normChartₛ (u.comp χ) w)) s₀ :=
      (sLocalIdelicZFunction_meromorphic f χ (Set.mem_univ s₀)
        ).meromorphicOrderAt_nonneg_iff_analyticAt.mp
          (hρ.trans (sLocalIdelicZFunction_poles f χ s₀))
    let D : ℂ → ℂ := fun w ↦ sLocalIdelicZFunction f₃ (normChartₛ (u.comp χ) w) -
      (a * sLocalIdelicZFunction f₁ (normChartₛ (u.comp χ) w) +
        b * sLocalIdelicZFunction f₂ (normChartₛ (u.comp χ) w))
    have hM (f : ℬₛ) (w : ℂ) :
        MeromorphicAt (fun w ↦ sLocalIdelicZFunction f (normChartₛ (u.comp χ) w)) w :=
      (sLocalIdelicZFunction_meromorphic f χ (Set.mem_univ w)).meromorphicAt
    have hDM : MeromorphicOn D Set.univ := fun w _ ↦
      (hM f₃ w).sub ((analyticAt_const.meromorphicAt.mul (hM f₁ w)).add
        (analyticAt_const.meromorphicAt.mul (hM f₂ w)))
    have hDA : AnalyticAt ℂ D s₀ :=
      (hA f₃).sub ((analyticAt_const.mul (hA f₁)).add (analyticAt_const.mul (hA f₂)))
    have hEq (w : ℂ) (hw : 0 < w.re) : D w = 0 := by
      have hp : normChartₛ (u.comp χ) w ∈ {c : Xₛ | ∃ (χ : PontryaginDual Jₛ) (s : ℂ),
          s ∈ Complex.re ⁻¹' Set.Ioi (0 : ℝ) ∧ c = normChartₛ (u.comp χ) s} :=
        ⟨χ, w, hw, rfl⟩
      simp only [D, sLocalIdelicZFunction_eq_integral _ hp, hI χ w hw, sub_self]
    have hnear : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have htop : meromorphicOrderAt D 1 = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr ((hnear.mono hEq).filter_mono nhdsWithin_le_nhds)
    have ho := hDM.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ s₀) htop
    have hloc : D =ᶠ[𝓝[≠] s₀] fun _ ↦ 0 := meromorphicOrderAt_eq_top_iff.mp ho
    have hD₀ : D s₀ = 0 :=
      tendsto_nhds_unique (hDA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hloc.symm)
    exact sub_eq_zero.mp hD₀
  refine ⟨fun f g ↦ ?_, fun a f ↦ ?_⟩
  · ext c
    change sLocalIdelicZFunction (f + g) c.val =
      sLocalIdelicZFunction f c.val + sLocalIdelicZFunction g c.val
    have h := key f g (f + g) 1 1 (fun χ s hs ↦
      ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        add_mul (f (Multiplicative.ofAdd x.val)) (g (Multiplicative.ofAdd x.val))
          (normChartₛ (u.comp χ) s (QuotientGroup.mk x)))).trans
        (integral_add (sLocalIdelicZetaIntegral_integrable f _ ⟨χ, s, hs, rfl⟩)
          (sLocalIdelicZetaIntegral_integrable g _ ⟨χ, s, hs, rfl⟩))).trans
        (congrArg₂ (· + ·) (one_mul _).symm (one_mul _).symm)) c.val c.property
    exact h.trans (congrArg₂ (· + ·) (one_mul _) (one_mul _))
  · ext c
    change sLocalIdelicZFunction (a • f) c.val = a * sLocalIdelicZFunction f c.val
    have h := key f f (a • f) a 0 (fun χ s _ ↦
      ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        mul_assoc a (f (Multiplicative.ofAdd x.val))
          (normChartₛ (u.comp χ) s (QuotientGroup.mk x)))).trans
        (integral_const_mul a _)).trans
        ((add_zero _).symm.trans (congrArg (_ + ·) (zero_mul _).symm))) c.val c.property
    exact h.trans ((congrArg (_ + ·) (zero_mul _)).trans (add_zero _))

/-- The S-local fixed-divisor map supplies the regular values and compact-convergence
topology used in Lemma 4.1.3.1 and in §§4.2–4.4, §§8.2–8.3 and §9.1. -/
def sLocalIdelicMellin_prev : ℬₛ →ₗ[ℂ] ↥sLocalMeromorphic :=
  LinearMap.codRestrict sLocalMeromorphic
    (IsLinearMap.mk' sLocalZValues sLocalIdelicZFunction_isLinear) sLocalIdelicZFunction_mem

section

variable {X : Type*} [TopologicalSpace X]

/-- A chart centered at zero transports punctured neighborhoods. -/
private theorem map_punctured_nhds_of_chart (e : OpenPartialHomeomorph X ℂ)
    {c : X} (hc : c ∈ e.source) (he : e c = 0) :
    Filter.map e (𝓝[≠] c) = 𝓝[≠] (0 : ℂ) := by
  have himage : e.IsImage ({c}ᶜ : Set X) ({0}ᶜ : Set ℂ) := by
    intro x hx
    change (e x ≠ 0) ↔ x ≠ c
    rw [← he]
    exact not_congr ⟨e.injOn hx hc, congrArg e⟩
  rw [himage.map_nhdsWithin_eq hc, he]

end

/-- Paper: Definition 4.1.1.1(2), p. 143.
The complement of the allowed S-local poles is codiscrete. -/
theorem sLocalIdelicOrderBound_regular_codiscrete :
    {c : Xₛ | 0 ≤ sLocalIdelicOrderBound c} ∈ Filter.codiscrete Xₛ := by
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro c
  obtain ⟨e, hc, he, hinv⟩ := sIdeleQuotient_hasNormTwistCharts F S c
  have hρ : MeromorphicAt (fun z ↦ sLocalRhoFactor (normChartₛ c z)) 0 := by
    obtain ⟨χ, s, rfl⟩ := exists_sLocalNormTwist c
    simp only [normTwist_normTwist]
    exact (show MeromorphicAt (fun z ↦ sLocalRhoFactor (unitaryₛ(χ) z)) (0 + s) by
      rw [zero_add]
      exact sLocalRhoFactor_meromorphic χ s).comp_analyticAt
        (g := fun z : ℂ ↦ z + s) (by fun_prop)
  have hnear : ∀ᶠ x in 𝓝[≠] c, AnalyticAt ℂ (fun z ↦ sLocalRhoFactor (normChartₛ c z)) (e x) := by
    rw [← Filter.eventually_map, map_punctured_nhds_of_chart e hc he]
    exact hρ.eventually_analyticAt
  filter_upwards [hnear, nhdsWithin_le_nhds (e.open_source.mem_nhds hc)] with x hx hxsrc
  have hpoint : normChartₛ c (e x) = x :=
    (ContinuousMonoidHom.ext fun g ↦ (hinv _ (e.map_source hxsrc) g).symm).trans (e.left_inv hxsrc)
  change 0 ≤ min 0 (meromorphicOrderAt (fun z ↦ sLocalRhoFactor (normChartₛ x z)) 0)
  apply le_min le_rfl
  rw [← hpoint]
  simp only [normTwist_normTwist]
  let ρ (z : ℂ) := sLocalRhoFactor (normChartₛ c z)
  change 0 ≤ meromorphicOrderAt (fun z ↦ ρ (z + e x)) 0
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, zero_add]
  exact hx.meromorphicOrderAt_nonneg

local notation "sLocalMellinIncl" =>
  meromorphicWithPoleBoundInclusion normChartₛ sLocalIdelicOrderBound (sLocalIdelicOrderBound_regular_codiscrete (F := F) (S := S))

/-- Paper: Definition 4.1.1.1(2), p. 143.
The S-local idelic Mellin transform into all meromorphic functions on the character space. -/
def sLocalIdelicMellin : ℬₛ →ₗ[ℂ] ↥(meromorphicInCharts normChartₛ) :=
  (sLocalMellinIncl).comp (sLocalIdelicMellin_prev (F := F) (S := S))

/-- Paper: Definition 4.1.1.1(2), p. 143.
The continued S-local zeta integral represents the transform. -/
theorem sLocalIdelicMellin_apply (f : ℬₛ) :
    (sLocalIdelicMellin (F := F) (S := S) f).val = Filter.Germ.ofFun (sLocalIdelicZFunction f) :=
  meromorphicWithPoleBoundInclusion_eq _ _ sLocalIdelicOrderBound_regular_codiscrete _ _ (fun _ ↦ rfl)

/-- Paper: Definition 4.1.1.1(2), p. 143.
The image in all meromorphic functions lies in the space with the prescribed S-local poles. -/
theorem sLocalIdelicMellin_range_le :
    (sLocalIdelicMellin (F := F) (S := S)).range ≤ (sLocalMellinIncl).range :=
  LinearMap.range_comp_le_range sLocalIdelicMellin_prev _

variable (F) in
/-- Paper: Definition 4.1.1.1(3), p. 143.
The global theta operator is the complex-linear map of §2.2.3. -/
def adelicThetaLinearMap : ℬ𝔽 →ₗ[ℂ] C(C𝔽, ℂ) :=
  IsLinearMap.mk' (adelicTheta (F := F)) (adelicTheta_isLinear (F := F))

/-- Paper: Definition 4.1.1.1(3), p. 143.
Evaluating the linear theta map returns the adelic theta function. -/
theorem adelicThetaLinearMap_apply (f : ℬ𝔽) :
    adelicThetaLinearMap F f = adelicTheta f := rfl

local notation "theta𝔽" => adelicThetaLinearMap F
local notation "thetaₛ" => sLocalAdelicTheta F S

variable (F) in
/-- Paper: Definition 4.1.1.1(3), p. 143.
The space of global adelic theta functions is the quotient by the global theta kernel,
with the quotient topology. -/
abbrev GlobalAdelicThetaSpace := ℬ𝔽 ⧸ LinearMap.ker theta𝔽

/-- Paper: Definition 4.1.1.1(3), p. 143.
Two test functions give the same global quotient class exactly when their theta functions agree. -/
theorem globalAdelicThetaSpace_mk_eq_iff (f g : ℬ𝔽) :
    (Submodule.Quotient.mk f : GlobalAdelicThetaSpace F) = Submodule.Quotient.mk g ↔
      adelicTheta f = adelicTheta g := by
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
  rfl

variable (F S) in
/-- Paper: Definition 4.1.1.1(3), p. 143.
The space of S-local adelic theta functions is the quotient by the S-local theta kernel,
with the quotient topology.
Deviation: We take the kernel on S-ideles. The descended theta map has the same
kernel because the map from S-ideles to S-idele classes is surjective.

Kept as an `abbrev` for now (#5398): as a `def` with its own instances it breaks proofs and
statements that use it, see the issue. Do not copy this pattern: a new type synonym with
structure is a `def` with its own instances (`AGENTS.md`). -/
abbrev SLocalAdelicThetaSpace := ℬₛ ⧸ LinearMap.ker thetaₛ

/-- Paper: Definition 4.1.1.1(3), p. 143.
Two test functions give the same S-local quotient class exactly when their class theta
functions agree. -/
theorem sLocalAdelicThetaSpace_mk_eq_iff (f g : ℬₛ) :
    (Submodule.Quotient.mk f : SLocalAdelicThetaSpace F S) = Submodule.Quotient.mk g ↔
      sLocalAdelicThetaOnClasses F S f = sLocalAdelicThetaOnClasses F S g := by
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h
    refine ContinuousMap.ext fun x ↦ QuotientGroup.induction_on x fun g' ↦ ?_
    exact (sLocalAdelicThetaOnClasses_mk F S f g').trans
      ((DFunLike.congr_fun h g').trans (sLocalAdelicThetaOnClasses_mk F S g g').symm)
  · intro h
    refine ContinuousMap.ext fun x ↦ ?_
    exact (sLocalAdelicThetaOnClasses_mk F S f x).symm.trans
      ((DFunLike.congr_fun h _).trans (sLocalAdelicThetaOnClasses_mk F S g x))

/-- Two normalized meromorphic functions agreeing on a right half-plane agree everywhere. -/
theorem eq_of_agree_rightHalf {U V : ℂ → ℂ} (hU : MeromorphicNFOn U Set.univ)
    (hV : MeromorphicNFOn V Set.univ) (a : ℝ) (h : ∀ z : ℂ, a < z.re → U z = V z) : U = V := by
  let b : ℂ := (a + 1 : ℝ)
  have hb : ∀ᶠ z : ℂ in 𝓝 b, a < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [b])
  have ho : meromorphicOrderAt (U - V) b = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((hb.filter_mono nhdsWithin_le_nhds).mono
      fun z hz ↦ sub_eq_zero.mpr (h z hz))
  funext z
  have hz := (hU.meromorphicOn.sub hV.meromorphicOn).meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ b) (Set.mem_univ z) ho
  exact (((hU (Set.mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hV (Set.mem_univ z))).mp (Filter.eventuallyEq_iff_sub.mpr
      (meromorphicOrderAt_eq_top_iff.mp hz))).eq_of_nhds

local notation "globalRightHalf" => relativeRightHalfPlane m𝔽 (isProperMap_ideleClassNorm F)
  (ideleClassNorm_ne_one (F := F)) 1

/-- The unitary norm chart lies in the global convergence region when its exponent has real part greater than one. -/
theorem globalTwist_mem_rightHalf (χ : PontryaginDual C𝔽) {s : ℂ} (hs : 1 < s.re) :
    ideleClassNormTwist χ s ∈ globalRightHalf := by
  change 1 < quasiCharacterAbscissa _ _ _ _
  rwa [quasiCharacterAbscissa_ideleClassNormTwist]

/-- A Schwartz-Bruhat function whose adelic theta series vanishes has zero global Z-function at
every quasi-character of the idele class group. -/
theorem globalZ_eq_zero_of_theta_eq_zero (f : ℬ𝔽) (hf : adelicTheta f = 0) (c : X𝔽) :
    globalIdelicZFunction f c = 0 := by
  obtain ⟨χ, s, rfl⟩ := exists_ideleClassNormTwist c
  refine congrFun (eq_of_agree_rightHalf (globalIdelicZFunction_meromorphic f χ)
    (V := 0) (fun _ _ ↦ analyticAt_const.meromorphicNFAt) 1 fun z hz ↦ ?_) s
  have hr := globalTwist_mem_rightHalf χ hz
  rw [globalIdelicZFunction_eq_integral f hr, ← globalThetaMellinIntegral_eq_idelic f hr]
  simp [globalThetaMellinIntegral, hf]

/-- The global fixed-divisor map kills the theta kernel, as used for its quotient
lift and for the continuity of regular evaluations in §4.2. -/
theorem globalIdelicMellin_vanishes_on_theta_kernel_prev :
    LinearMap.ker theta𝔽 ≤ LinearMap.ker (globalIdelicMellin_prev (F := F)) := by
  intro f hf
  change adelicTheta f = 0 at hf
  apply Subtype.ext
  apply ContinuousMap.ext
  intro c
  exact globalZ_eq_zero_of_theta_eq_zero f hf c.val

/-- Paper: Definition 4.1.1.1(3), p. 143.
The global zeta continuation vanishes for every test function with zero theta function. -/
theorem globalIdelicMellin_vanishes_on_theta_kernel :
    LinearMap.ker theta𝔽 ≤ LinearMap.ker (globalIdelicMellin (F := F)) :=
  (globalIdelicMellin_vanishes_on_theta_kernel_prev (F := F)).trans (LinearMap.ker_le_ker_comp _ _)

/-- The S-local fixed-divisor map kills the theta kernel, as used for its quotient
lift and for the continuity of regular evaluations in §4.2. -/
theorem sLocalIdelicMellin_vanishes_on_theta_kernel_prev :
    LinearMap.ker thetaₛ ≤ LinearMap.ker (sLocalIdelicMellin_prev (F := F) (S := S)) := by
  intro f hf
  have hθ (g : Jₛ) : sLocalAdelicThetaOnClasses F S f g = 0 := by
    induction g using QuotientGroup.induction_on with | H x => ?_
    exact (sLocalAdelicThetaOnClasses_mk F S f x).trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x)
  have hZ := sLocalIdelicZetaIntegral_exists_continuation f
  have hz : sLocalIdelicZFunction f = 0 :=
    hZ.unique hZ.exists.choose_spec ⟨fun _ _ _ ↦ analyticAt_const.meromorphicNFAt, fun c hc ↦ by
      rw [← sLocalThetaMellinIntegral_eq_zeta f hc]
      simp [sLocalThetaMellinIntegral, hθ]⟩
  refine LinearMap.mem_ker.mpr (Subtype.ext (ContinuousMap.ext fun c ↦ ?_))
  exact congrFun hz c.val

/-- Paper: Definition 4.1.1.1(3), p. 143.
The S-local zeta continuation vanishes for every test function with zero S-local theta function. -/
theorem sLocalIdelicMellin_vanishes_on_theta_kernel :
    LinearMap.ker thetaₛ ≤ LinearMap.ker (sLocalIdelicMellin (F := F) (S := S)) :=
  (sLocalIdelicMellin_vanishes_on_theta_kernel_prev (F := F) (S := S)).trans (LinearMap.ker_le_ker_comp _ _)

/-- The global quotient transform with the fixed-divisor target provides
regular evaluations for §4.2, §5.3 and §8.6. -/
def globalThetaMellin_prev : GlobalAdelicThetaSpace F →ₗ[ℂ] ↥globalMeromorphic :=
  (LinearMap.ker theta𝔽).liftQ (globalIdelicMellin_prev (F := F))
    (globalIdelicMellin_vanishes_on_theta_kernel_prev (F := F))

/-- Paper: Definition 4.1.1.1(3), p. 143.
The global theta quotient maps into all meromorphic functions on the character space. -/
def globalThetaMellin : GlobalAdelicThetaSpace F →ₗ[ℂ] ↥(meromorphicInCharts normChart𝔽) :=
  (globalMellinIncl).comp (globalThetaMellin_prev (F := F))

/-- Paper: Definition 4.1.1.1(3), p. 143.
The global quotient transform recovers the test-function transform on each representative. -/
theorem globalThetaMellin_mk (f : ℬ𝔽) :
    globalThetaMellin (F := F) (Submodule.Quotient.mk f) =
      globalIdelicMellin (F := F) f := rfl

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
variable (m : G →* ℝ≥0ˣ) (hm : Continuous m)

open Filter in
/-- Equal continuation classes have equal limits at every regular chart center. -/
private theorem meromorphicWithPoleBoundInclusion_injective_of_normTwist
    (hchart : HasNormTwistCharts m) (orderBound : QuasiCharacter G → WithTop ℤ)
    (hreg : {c | 0 ≤ orderBound c} ∈ codiscrete (QuasiCharacter G)) :
    Injective (meromorphicWithPoleBoundInclusion (quasiCharacterNormTwist m hm) orderBound hreg) := by
  intro u v huv
  have heq : u.property.choose =ᶠ[codiscrete (QuasiCharacter G)] v.property.choose :=
    Filter.Germ.coe_eq.mp (congrArg Subtype.val huv)
  apply Subtype.ext
  apply ContinuousMap.ext
  intro c
  obtain ⟨e, hc, he, _⟩ := hchart c.val
  have : NeBot (𝓝[≠] c.val) := by
    apply (map_neBot_iff e).mp
    rw [map_punctured_nhds_of_chart e hc he]
    infer_instance
  have hU := continuousAt_of_normTwist m hm hchart c.val
    ((u.property.choose_spec.2 c.val).2.2 c.property).continuousAt
  have hV := continuousAt_of_normTwist m hm hchart c.val
    ((v.property.choose_spec.2 c.val).2.2 c.property).continuousAt
  rw [← u.property.choose_spec.1 c, ← v.property.choose_spec.1 c]
  exact tendsto_nhds_unique (hU.tendsto.mono_left nhdsWithin_le_nhds)
    ((hV.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (heq.filter_mono (nhdsNE_le_codiscrete c.val)).symm)

end

/-- Paper: §4.1.3, p. 148.
The regular values of a global function with bounded poles are determined by its meromorphic class. -/
theorem globalMeromorphicInclusion_injective : Injective (globalMellinIncl) :=
  meromorphicWithPoleBoundInclusion_injective_of_normTwist _ _ (ideleClass_hasNormTwistCharts F)
    _ _

/-- The S-local quotient transform with the fixed-divisor target provides
regular evaluations for §§4.2–4.4. -/
def sLocalThetaMellin_prev : SLocalAdelicThetaSpace F S →ₗ[ℂ] ↥sLocalMeromorphic :=
  (LinearMap.ker thetaₛ).liftQ (sLocalIdelicMellin_prev (F := F) (S := S))
    (sLocalIdelicMellin_vanishes_on_theta_kernel_prev (F := F) (S := S))

/-- Paper: Definition 4.1.1.1(3), p. 143.
The S-local theta quotient maps into all meromorphic functions on the character space. -/
def sLocalThetaMellin : SLocalAdelicThetaSpace F S →ₗ[ℂ] ↥(meromorphicInCharts normChartₛ) :=
  (sLocalMellinIncl).comp (sLocalThetaMellin_prev (F := F) (S := S))

/-- Paper: Definition 4.1.1.1(3), p. 143.
The S-local quotient transform recovers the test-function transform on each representative. -/
theorem sLocalThetaMellin_mk (f : ℬₛ) :
    sLocalThetaMellin (F := F) (S := S) (Submodule.Quotient.mk f) =
      sLocalIdelicMellin (F := F) (S := S) f := rfl

/-- Paper: §4.1.3, p. 148.
The regular values of a S-local function with bounded poles are determined by its meromorphic class. -/
theorem sLocalMeromorphicInclusion_injective : Injective (sLocalMellinIncl) :=
  meromorphicWithPoleBoundInclusion_injective_of_normTwist _ _
    (sIdeleQuotient_hasNormTwistCharts F S) _ _

variable (F) in
/-- Paper: Definition 4.1.1.1(4), p. 144.
The global idelic Z-space is the linear range of the Mellin transform of global theta functions. -/
def GlobalIdelicZSpace := ↥(globalThetaMellin (F := F)).range

/-- Paper: Definition 4.1.1.1(4), p. 144.
Addition and negation on the global Z-space are inherited from the linear range. -/
instance : AddCommGroup (GlobalIdelicZSpace F) :=
  inferInstanceAs (AddCommGroup ↥(globalThetaMellin (F := F)).range)

/-- Paper: Definition 4.1.1.1(4), p. 144.
The global Z-space inherits complex scalar multiplication from the linear range. -/
instance : Module ℂ (GlobalIdelicZSpace F) :=
  inferInstanceAs (Module ℂ ↥(globalThetaMellin (F := F)).range)

/-- Paper: Definition 4.1.1.1(4), p. 144.
The global Z-space carries the topology transported from the theta quotient by the transform. -/
instance : TopologicalSpace (GlobalIdelicZSpace F) :=
  TopologicalSpace.coinduced (globalThetaMellin (F := F)).rangeRestrict inferInstance

/-- Paper: Definition 4.1.1.1(4), p. 144.
The Mellin transform as a linear map from the global theta space onto the global Z-space.
The named range carries the quotient topology from the theta space. -/
def globalThetaToZ : GlobalAdelicThetaSpace F →ₗ[ℂ] GlobalIdelicZSpace F :=
  (globalThetaMellin (F := F)).rangeRestrict

/-- Paper: Definition 4.1.1.1(4), p. 144.
The map from the global theta space onto its Z-space is a quotient map. -/
theorem globalThetaToZ_isQuotientMap : IsQuotientMap (globalThetaToZ (F := F)) :=
  { eq_coinduced := rfl, surjective := LinearMap.surjective_rangeRestrict _ }

/-- Paper: Definition 4.1.1.1(4), p. 144.
The global Z-space has the quotient topology from the Schwartz–Bruhat test functions. -/
theorem globalIdelicZSpace_isQuotientMap :
    IsQuotientMap ((globalThetaToZ (F := F)) ∘ (LinearMap.ker theta𝔽).mkQ) :=
  globalThetaToZ_isQuotientMap.comp (LinearMap.ker theta𝔽).isQuotientMap_mkQ

variable (F S) in
/-- Paper: Definition 4.1.1.1(4), p. 144.
The S-local idelic Z-space is the linear range of the Mellin transform of S-local theta functions. -/
def SLocalIdelicZSpace := ↥(sLocalThetaMellin (F := F) (S := S)).range

/-- Paper: Definition 4.1.1.1(4), p. 144.
Addition and negation on the S-local Z-space are inherited from the linear range. -/
instance : AddCommGroup (SLocalIdelicZSpace F S) :=
  inferInstanceAs (AddCommGroup ↥(sLocalThetaMellin (F := F) (S := S)).range)

/-- Paper: Definition 4.1.1.1(4), p. 144.
The S-local Z-space inherits complex scalar multiplication from the linear range. -/
instance : Module ℂ (SLocalIdelicZSpace F S) :=
  inferInstanceAs (Module ℂ ↥(sLocalThetaMellin (F := F) (S := S)).range)

/-- Paper: Definition 4.1.1.1(4), p. 144.
The S-local Z-space carries the topology transported from the theta quotient by the transform. -/
instance : TopologicalSpace (SLocalIdelicZSpace F S) :=
  TopologicalSpace.coinduced (sLocalThetaMellin (F := F) (S := S)).rangeRestrict inferInstance

/-- Paper: Definition 4.1.1.1(4), p. 144.
The Mellin transform as a linear map from the S-local theta space onto the S-local Z-space.
As for `globalThetaToZ`, statements about the topology of the Z-space must go through this map. -/
def sLocalThetaToZ : SLocalAdelicThetaSpace F S →ₗ[ℂ] SLocalIdelicZSpace F S :=
  (sLocalThetaMellin (F := F) (S := S)).rangeRestrict

/-- Paper: Definition 4.1.1.1(4), p. 144.
The map from the S-local theta space onto its Z-space is a quotient map. -/
theorem sLocalThetaToZ_isQuotientMap :
    IsQuotientMap (sLocalThetaToZ (F := F) (S := S)) :=
  { eq_coinduced := rfl, surjective := LinearMap.surjective_rangeRestrict _ }

/-- Paper: Definition 4.1.1.1(4), p. 144.
The S-local Z-space has the quotient topology from the Schwartz–Bruhat test functions. -/
theorem sLocalIdelicZSpace_isQuotientMap :
    IsQuotientMap ((sLocalThetaToZ (F := F) (S := S)) ∘ (LinearMap.ker thetaₛ).mkQ) :=
  sLocalThetaToZ_isQuotientMap.comp (LinearMap.ker thetaₛ).isQuotientMap_mkQ

/-- Paper: Remark 4.1.1.2, p. 144.
The global theta quotient is locally convex. -/
theorem globalAdelicThetaSpace_polynormable : PolynormableSpace ℂ (GlobalAdelicThetaSpace F) :=
  let : PolynormableSpace ℂ ℬ𝔽 := (withGeneratingSeminorms_spec _ _).toPolynormableSpace
  polynormableSpace_quotient _

/-- Paper: Remark 4.1.1.2, p. 144.
The S-local theta quotient is locally convex. -/
theorem sLocalAdelicThetaSpace_polynormable : PolynormableSpace ℂ (SLocalAdelicThetaSpace F S) :=
  let : PolynormableSpace ℂ ℬₛ := (withGeneratingSeminorms_spec _ _).toPolynormableSpace
  polynormableSpace_quotient _

/-- Paper: Remark 4.1.1.2, p. 144.
The global theta quotient is Hausdorff exactly when its theta kernel is closed. -/
theorem globalAdelicThetaSpace_t2_iff_isClosed :
    T2Space (GlobalAdelicThetaSpace F) ↔ IsClosed (LinearMap.ker theta𝔽 : Set ℬ𝔽) := by
  constructor
  · intro h
    exact (QuotientAddGroup.t1Space_iff (N := (LinearMap.ker theta𝔽).toAddSubgroup)).mp
      (inferInstanceAs (T1Space (GlobalAdelicThetaSpace F)))
  · intro h
    infer_instance

/-- Paper: Remark 4.1.1.2, p. 144.
The S-local theta quotient is Hausdorff exactly when its theta kernel is closed. -/
theorem sLocalAdelicThetaSpace_t2_iff_isClosed :
    T2Space (SLocalAdelicThetaSpace F S) ↔ IsClosed (LinearMap.ker thetaₛ : Set ℬₛ) := by
  constructor
  · intro h
    exact (QuotientAddGroup.t1Space_iff (N := (LinearMap.ker thetaₛ).toAddSubgroup)).mp
      (inferInstanceAs (T1Space (SLocalAdelicThetaSpace F S)))
  · intro h
    infer_instance

section FourierUniqueness

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Testing a weighted continuous function against all characters recovers the function. -/
theorem eq_zero_of_weighted_integrals (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (θ : C(G, ℂ)) (w : QuasiCharacter G) (hi : Integrable (fun x ↦ θ x * w x) μ)
    (hz : ∀ χ : PontryaginDual G, ∫ x, θ x * w x * (χ x : ℂ) ∂μ = 0) : θ = 0 := by
  let ev (x : G) : PontryaginDual G →* Circle :=
    { toFun := fun χ ↦ χ x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hsep : Injective ev := fun _ _ h ↦
    pontryaginDual_pairing_separates.1 (funext (DFunLike.congr_fun h))
  have hae := ae_eq_zero_of_integral_mul_circle_eq_zero ev (fun χ ↦ χ.continuous) hsep hi hz
  have heq := Measure.eq_of_ae_eq hae (θ.continuous.mul w.continuous) continuous_const
  exact ContinuousMap.ext fun g ↦ (mul_eq_zero.mp (congrFun heq g)).resolve_right
    ((Group.isUnit g).map w).ne_zero

end FourierUniqueness

/-- The global idelic order bound is nonnegative on the half-plane of absolute convergence. -/
theorem globalOrderBound_rightHalf (χ : PontryaginDual C𝔽) {s : ℂ} (hs : 1 < s.re) :
    0 ≤ globalIdelicOrderBound (ideleClassNormTwist χ s) := by
  have h0 : ideleClassNormTwist (1 : PontryaginDual C𝔽) 0 = 1 := by
    ext1 g
    change 1 * _ ^ (0 : ℂ) = (1 : ℂ)
    simp
  rw [globalIdelicOrderBound, ite_eq_right]
  rintro (h | h)
  · rw [← h0] at h
    have he := congrArg (quasiCharacterAbscissa m𝔽 (isProperMap_ideleClassNorm F)
      ideleClassNorm_ne_one) h
    rw [quasiCharacterAbscissa_ideleClassNormTwist, quasiCharacterAbscissa_ideleClassNormTwist,
      Complex.zero_re] at he
    linarith
  · have he := congrArg (quasiCharacterAbscissa m𝔽 (isProperMap_ideleClassNorm F)
      ideleClassNorm_ne_one) h
    rw [quasiCharacterAbscissa_ideleClassNormTwist, quasiCharacterAbscissa_ideleClassNormTwist,
      Complex.one_re] at he
    exact hs.ne' he

/-- The fixed-divisor quotient transform is injective. Composing it with the
inclusion of the fixed-divisor space gives injectivity in all meromorphic functions. -/
theorem globalThetaMellin_injective_prev : Injective (globalThetaMellin_prev (F := F)) := by
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let : LocallyCompactSpace C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
  let μ := ideleClassTamagawaMeasure F
  have : μ.IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  have : μ.Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun q ↦ ?_)
  refine Submodule.Quotient.induction_on _ q fun f hf ↦ (Submodule.Quotient.mk_eq_zero _).mpr ?_
  apply LinearMap.mem_ker.mpr
  let w := ideleClassNormTwist (1 : PontryaginDual C𝔽) 2
  have hs : 1 < (2 : ℂ).re := by norm_num
  refine eq_zero_of_weighted_integrals μ (adelicTheta f) w
    (globalThetaMellinIntegral_integrable f w (globalTwist_mem_rightHalf _ hs)) fun χ ↦ ?_
  let c := ideleClassNormTwist χ 2
  have heval : globalIdelicZFunction f c = 0 :=
    congrArg (fun Z : ↥globalMeromorphic ↦ Z.val ⟨c, globalOrderBound_rightHalf χ hs⟩) hf
  have hr := globalTwist_mem_rightHalf χ hs
  rw [globalIdelicZFunction_eq_integral f hr, ← globalThetaMellinIntegral_eq_idelic f hr] at heval
  refine (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans heval
  change adelicTheta f g * (1 * _ ^ (2 : ℂ)) * (χ g : ℂ) =
    adelicTheta f g * ((χ g : ℂ) * _ ^ (2 : ℂ))
  rw [one_mul, mul_right_comm, mul_assoc]

/-- Paper: Theorem 4.1.1.3, p. 144.
The Mellin transform is injective on the global theta quotient. -/
theorem globalThetaMellin_injective : Injective (globalThetaMellin (F := F)) :=
  (globalMeromorphicInclusion_injective (F := F)).comp globalThetaMellin_injective_prev

/-- Positive real part gives a regular S-local order bound on the unitary chart. -/
theorem sLocalOrderBound_positive (χ : PontryaginDual Jₛ) {s : ℂ} (hs : 0 < s.re) :
    0 ≤ sLocalIdelicOrderBound (unitaryₛ(χ) s) := by
  rw [sLocalOrderBound_chart, le_min_iff]
  have h := sLocalRhoFactor_iteratedDeriv_analyticOn χ 0 s hs
  rw [iteratedDeriv_zero] at h
  exact ⟨le_rfl, h.meromorphicOrderAt_nonneg⟩

/-- The fixed-divisor quotient transform is injective. Composing it with the
inclusion of the fixed-divisor space gives injectivity in all meromorphic functions. -/
theorem sLocalThetaMellin_injective_prev : Injective (sLocalThetaMellin_prev (F := F) (S := S)) := by
  let : MeasurableSpace Jₛ := borel _
  let : BorelSpace Jₛ := ⟨rfl⟩
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let μ := sLocalQuotientTamagawaMeasure F S
  have : μ.IsHaarMeasure := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  have : μ.Regular := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).2.1
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun q ↦ ?_)
  refine Submodule.Quotient.induction_on _ q fun f hf ↦ (Submodule.Quotient.mk_eq_zero _).mpr ?_
  let w := unitaryₛ((1 : PontryaginDual Jₛ)) 1
  have hθ : sLocalAdelicThetaOnClasses F S f = 0 := by
    refine eq_zero_of_weighted_integrals μ _ w
      (sLocalThetaMellinIntegral_integrable f w ⟨1, 1, by norm_num, rfl⟩) fun χ ↦ ?_
    let c := unitaryₛ(χ) 1
    have heval : sLocalIdelicZFunction f c = 0 :=
      congrArg (fun Z : ↥sLocalMeromorphic ↦ Z.val ⟨c, sLocalOrderBound_positive χ (by norm_num)⟩) hf
    have hr : ∃ (ψ : PontryaginDual Jₛ) (z : ℂ), 0 < z.re ∧ c = unitaryₛ(ψ) z :=
      ⟨χ, 1, by norm_num, rfl⟩
    rw [sLocalIdelicZFunction_eq_integral f hr, ← sLocalThetaMellinIntegral_eq_zeta f hr] at heval
    refine (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans heval
    change sLocalAdelicThetaOnClasses F S f g * (1 * _ ^ (1 : ℂ)) * (χ g : ℂ) =
      sLocalAdelicThetaOnClasses F S f g * ((χ g : ℂ) * _ ^ (1 : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  exact LinearMap.mem_ker.mpr (ContinuousMap.ext fun g ↦
    (sLocalAdelicThetaOnClasses_mk F S f g).symm.trans (DFunLike.congr_fun hθ _))

/-- Paper: Theorem 4.1.1.3, p. 144.
The Mellin transform is injective on the S-local theta quotient. -/
theorem sLocalThetaMellin_injective : Injective (sLocalThetaMellin (F := F) (S := S)) :=
  (sLocalMeromorphicInclusion_injective (F := F) (S := S)).comp sLocalThetaMellin_injective_prev

open scoped ENNReal in
/-- Point evaluation is continuous in the Schwartz–Bruhat topology since its
norm is bounded on each stage by the zeroth Schwartz seminorm. -/
private theorem schwartzBruhat_eval_continuous {G : Type*} [CommGroup G] [TopologicalSpace G]
    (x : G) : Continuous (fun f : SchwartzBruhat G ↦ f x) := by
  classical
  let L : SchwartzBruhat G →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule G).subtype
  let p := (normSeminorm ℂ ℂ).comp L
  have hstage (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient) :
      Continuous (p ∘ schwartzBruhatStageInclusion a e) := by
    let _ := e.finiteGroup
    let q : Seminorm ℂ (SchwartzBruhatStage e) := elementarySchwartzSeminorm (0, 0, 0, 0)
    have hq : Continuous q := elementarySchwartz_withSeminorms.continuous_seminorm (0, 0, 0, 0)
    change Continuous (p.comp (schwartzBruhatStageInclusion a e))
    refine Seminorm.continuous_of_le hq ?_
    intro f
    change ‖schwartzBruhatStageRealization a e f x‖ ≤ q f
    rw [schwartzBruhatStageRealization_apply]
    split_ifs with hx
    · let y := Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨x, hx⟩))
      change (‖f y‖₊ : ℝ≥0∞).toReal ≤ (elementarySchwartzBound f.val (0, 0, 0, 0)).toReal
      refine ENNReal.toReal_mono (f.property.2 (0, 0, 0, 0)).ne ?_
      rw [elementarySchwartzBound_zero]
      exact le_iSup (fun z ↦ (‖f z‖₊ : ℝ≥0∞)) y
    · simpa only [norm_zero] using apply_nonneg q f
  exact (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp L fun _ ↦
    (withGeneratingSeminorms_spec _ Subtype.val).continuous_seminorm ⟨p, hstage⟩

/-- At a fixed idele class, global theta is continuous in the test function. It is the
pointwise limit of the finite partial sums of point evaluations, and the global
Schwartz–Bruhat space is barrelled, so the Banach–Steinhaus theorem applies. -/
theorem adelicTheta_eval_continuous (c : C𝔽) :
    Continuous (fun f : ℬ𝔽 ↦ adelicTheta f c) := by
  induction c using QuotientGroup.induction_on with | H g => ?_
  let : BarrelledSpace ℂ ℬ𝔽 := (adeleSchwartz_montel (F := F)).2.1
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Fˣ := Units.val_injective.countable
  let pt (ξ : Fˣ) : Multiplicative 𝔸[F] :=
    Multiplicative.ofAdd (algebraMap F 𝔸[F] (ξ : F) * g.val)
  let ev (ξ : Fˣ) : ℬ𝔽 →L[ℂ] ℂ :=
    ⟨(LinearMap.proj (pt ξ)).comp (schwartzBruhatSubmodule _).subtype,
      schwartzBruhat_eval_continuous (pt ξ)⟩
  let L (s : Finset Fˣ) : ℬ𝔽 →L[ℂ] ℂ := ∑ ξ ∈ s, ev ξ
  have hL (s : Finset Fˣ) (f : ℬ𝔽) : L s f = ∑ ξ ∈ s, f (pt ξ) := by
    simp only [L, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    rfl
  have hsum (f : ℬ𝔽) : HasSum (fun ξ ↦ f (pt ξ)) (adelicTheta f (QuotientGroup.mk g)) := by
    rw [adelicTheta_mk]
    refine Summable.hasSum ?_
    have hs := ((adelicAverage_summableUniformlyOn f {(g, 0)} isCompact_singleton).summable
      rfl).of_norm
    simpa only [add_zero, mul_comm g.val] using hs
  have hT : Filter.Tendsto (fun s f ↦ L s f) Filter.atTop
      (𝓝 fun f ↦ adelicTheta f (QuotientGroup.mk g)) :=
    tendsto_pi_nhds.mpr fun f ↦ by
      simp only [hL]
      exact hsum f
  exact (continuousLinearMapOfTendsto L hT).continuous

/-- Paper: Theorem 4.1.1.3(1), p. 144.
The global theta kernel is a closed subspace of the global Schwartz–Bruhat space. -/
theorem adelicTheta_ker_isClosed : IsClosed (LinearMap.ker theta𝔽 : Set ℬ𝔽) := by
  have hker : (⋂ c : C𝔽, (fun f : ℬ𝔽 ↦ adelicTheta f c) ⁻¹' {0}) =
      (LinearMap.ker theta𝔽 : Set ℬ𝔽) := by
    refine Set.ext fun f ↦ Set.mem_iInter.trans
      ((forall_congr' fun c ↦ Set.mem_singleton_iff).trans ?_)
    rw [SetLike.mem_coe, LinearMap.mem_ker, adelicThetaLinearMap_apply]
    exact ⟨fun h ↦ ContinuousMap.ext h, fun h c ↦ congrArg (fun φ : C(C𝔽, ℂ) ↦ φ c) h⟩
  exact (congrArg (IsClosed (X := ℬ𝔽)) hker).mp
    (isClosed_iInter fun c ↦ isClosed_singleton.preimage (adelicTheta_eval_continuous c))

/-- On a barrelled Schwartz–Bruhat space, a functional that is the sum of the values of
the test function at countably many points is continuous, by the Banach–Steinhaus theorem
applied to the finite partial sums of point evaluations. -/
private theorem schwartzBruhat_continuous_of_hasSum {G ι : Type*} [CommGroup G]
    [TopologicalSpace G] [Countable ι] [BarrelledSpace ℂ (SchwartzBruhat G)]
    (pt : ι → G) (φ : SchwartzBruhat G → ℂ)
    (h : ∀ f : SchwartzBruhat G, HasSum (fun i ↦ f (pt i)) (φ f)) :
    Continuous φ := by
  let ev (i : ι) : SchwartzBruhat G →L[ℂ] ℂ :=
    ⟨(LinearMap.proj (pt i)).comp (schwartzBruhatSubmodule _).subtype,
      schwartzBruhat_eval_continuous (pt i)⟩
  let L (s : Finset ι) : SchwartzBruhat G →L[ℂ] ℂ := ∑ i ∈ s, ev i
  have hL (s : Finset ι) (f : SchwartzBruhat G) : L s f = ∑ i ∈ s, f (pt i) := by
    simp only [L, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    rfl
  have hT : Filter.Tendsto (fun s f ↦ L s f) Filter.atTop (𝓝 φ) :=
    tendsto_pi_nhds.mpr fun f ↦ by
      simp only [hL]
      exact h f
  exact (continuousLinearMapOfTendsto L hT).continuous

/-- Paper: Theorem 4.1.1.3(1), p. 144.
The S-local theta kernel is a closed subspace of the S-local Schwartz–Bruhat space. -/
theorem sLocalAdelicTheta_ker_isClosed : IsClosed (LinearMap.ker thetaₛ : Set ℬₛ) := by
  let : BarrelledSpace ℂ ℬₛ := (sAdeleSchwartz_montel (F := F) S).1
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ :=
    Units.val_injective.countable
  have hcont (g : (SAdeleRing F S)ˣ) : Continuous (fun f : ℬₛ ↦ thetaₛ f g) :=
    schwartzBruhat_continuous_of_hasSum _ _ fun f ↦
      (sLocalAdelicTheta_hasSumUniformlyOn F S f {g} isCompact_singleton).hasSum rfl
  have hker : (⋂ g : (SAdeleRing F S)ˣ, (fun f : ℬₛ ↦ thetaₛ f g) ⁻¹' {0}) =
      (LinearMap.ker thetaₛ : Set ℬₛ) := by
    refine Set.ext fun f ↦ Set.mem_iInter.trans
      ((forall_congr' fun g ↦ Set.mem_singleton_iff).trans
        (Iff.trans ?_ (SetLike.mem_coe.trans LinearMap.mem_ker).symm))
    exact ⟨fun h ↦ ContinuousMap.ext h,
      fun h g ↦ congrArg (fun φ : C((SAdeleRing F S)ˣ, ℂ) ↦ φ g) h⟩
  exact (congrArg (IsClosed (X := ℬₛ)) hker).mp
    (isClosed_iInter fun g ↦ isClosed_singleton.preimage (hcont g))

/-- On a barrelled space, the integral over a compact space against a finite measure of
a family of continuous linear functionals is continuous if each test vector gives a
continuous function of the parameter. The pointwise supremum of the absolute values of
the functionals is then a continuous seminorm, and the integral is bounded by the
total mass times this seminorm. -/
private theorem continuous_integral_of_continuous_eval {E H : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
    [BarrelledSpace ℂ E] [TopologicalSpace H] [CompactSpace H] {m : MeasurableSpace H}
    (μ : Measure H) [IsFiniteMeasure μ]
    (Φ : E → H → ℂ) (hlin : ∀ h, IsLinearMap ℂ fun f ↦ Φ f h)
    (hE : ∀ h, Continuous fun f ↦ Φ f h) (hH : ∀ f, Continuous (Φ f))
    (hint : ∀ f, Integrable (Φ f) μ) : Continuous fun f ↦ ∫ h, Φ f h ∂μ := by
  let p (h : H) : Seminorm ℂ E := (normSeminorm ℂ ℂ).comp (IsLinearMap.mk' _ (hlin h))
  have hp (h : H) : Continuous (p h) := continuous_norm.comp (hE h)
  have hpt (f : E) : BddAbove (Set.range fun h ↦ p h f) :=
    (isCompact_range (hH f).norm).bddAbove
  have hbdd : BddAbove (Set.range p) := Seminorm.bddAbove_range_iff.mpr hpt
  have hsup : Continuous (⨆ h, p h : Seminorm ℂ E) :=
    (congrArg Continuous (Seminorm.coe_iSup_eq hbdd)).mpr (Seminorm.continuous_iSup p hp hbdd)
  let I : E →ₗ[ℂ] ℂ := IsLinearMap.mk' (fun f ↦ ∫ h, Φ f h ∂μ)
    ⟨fun f f' ↦ (integral_congr_ae (.of_forall fun h ↦ (hlin h).map_add f f')).trans
        (integral_add (hint f) (hint f')),
      fun c f ↦ (integral_congr_ae (.of_forall fun h ↦ (hlin h).map_smul c f)).trans
        (integral_smul c _)⟩
  have hq : Continuous ((μ Set.univ).toNNReal • ⨆ h, p h : Seminorm ℂ E) :=
    hsup.const_smul _
  refine (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp I fun _ ↦
    Seminorm.continuous_of_le hq fun f ↦ ?_
  have hle (h : H) : ‖Φ f h‖ ≤ (⨆ h, p h) f := by
    rw [Seminorm.coe_iSup_eq hbdd, iSup_apply]
    exact le_ciSup (hpt f) h
  exact (norm_integral_le_of_norm_le_const (.of_forall hle)).trans_eq
    (mul_comm _ ((μ Set.univ).toNNReal : ℝ))

local notation "homogeneousTheta𝔽" =>
  fun ω : PontryaginDual (MonoidHom.ker m𝔽) ↦
    IsLinearMap.mk' (homogeneousAdelicTheta (F := F) ω)
      (homogeneousAdelicTheta_isLinear (F := F) ω)

/-- Paper: Theorem 4.1.1.3(2), p. 144.
The kernel of global homogeneous theta at each norm-one character is closed. -/
theorem homogeneousAdelicTheta_ker_isClosed (ω : PontryaginDual (MonoidHom.ker m𝔽)) :
    IsClosed (LinearMap.ker (homogeneousTheta𝔽 ω) : Set ℬ𝔽) := by
  let : BarrelledSpace ℂ ℬ𝔽 := (adeleSchwartz_montel (F := F)).2.1
  let : MeasurableSpace C𝔽 := borel _
  let : CompactSpace (MonoidHom.ker m𝔽) := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hθ := adelicTheta_isLinear (F := F)
  have hlin (c : C𝔽) : IsLinearMap ℂ fun f : ℬ𝔽 ↦ adelicTheta f c :=
    ⟨fun f f' ↦ congrArg (fun φ : C(C𝔽, ℂ) ↦ φ c) (hθ.map_add f f'),
      fun a f ↦ congrArg (fun φ : C(C𝔽, ℂ) ↦ φ c) (hθ.map_smul a f)⟩
  have hcont (g : C𝔽) : Continuous (fun f : ℬ𝔽 ↦ homogeneousAdelicTheta ω f g) :=
    continuous_integral_of_continuous_eval (normOneIdeleClassTamagawaMeasure F)
      (fun f h ↦ adelicTheta f (h.val * g) * (ω h : ℂ))
      (fun h ↦ ⟨fun f f' ↦ (congrArg (· * (ω h : ℂ)) ((hlin _).map_add f f')).trans
          (add_mul _ _ _),
        fun a f ↦ (congrArg (· * (ω h : ℂ)) ((hlin _).map_smul a f)).trans
          (smul_mul_assoc _ _ _)⟩)
      (fun h ↦ (adelicTheta_eval_continuous (h.val * g)).mul continuous_const)
      (fun f ↦ ((adelicTheta f).continuous.comp
        (continuous_subtype_val.mul continuous_const)).mul
          (continuous_subtype_val.comp ω.continuous))
      (fun f ↦ homogeneousAdelicTheta_integrable ω f g)
  have hker : (⋂ g : C𝔽, (fun f : ℬ𝔽 ↦ homogeneousAdelicTheta ω f g) ⁻¹' {0}) =
      (LinearMap.ker (homogeneousTheta𝔽 ω) : Set ℬ𝔽) := by
    refine Set.ext fun f ↦ Set.mem_iInter.trans
      ((forall_congr' fun g ↦ Set.mem_singleton_iff).trans
        (Iff.trans ?_ (SetLike.mem_coe.trans LinearMap.mem_ker).symm))
    exact ⟨fun h ↦ ContinuousMap.ext h, fun h g ↦ congrArg (fun φ : C(C𝔽, ℂ) ↦ φ g) h⟩
  exact (congrArg (IsClosed (X := ℬ𝔽)) hker).mp
    (isClosed_iInter fun g ↦ isClosed_singleton.preimage (hcont g))

/-- Paper: Theorem 4.1.1.3(3), p. 144.
The norm-one S-idele quotient carries the Borel measurable structure used in §3.3. -/
local instance : MeasurableSpace (MonoidHom.ker mₛ) := borel _

local notation "homogeneousThetaₛ" =>
  sLocalHomogeneousAdelicTheta F S

/-- Paper: Theorem 4.1.1.3(3), p. 144.
The kernel of S-local homogeneous theta at each norm-one character is closed. -/
theorem sLocalHomogeneousAdelicTheta_ker_isClosed (ω : PontryaginDual (MonoidHom.ker mₛ)) :
    IsClosed (LinearMap.ker (homogeneousThetaₛ ω) : Set ℬₛ) := by
  let : BarrelledSpace ℂ ℬₛ := (sAdeleSchwartz_montel (F := F) S).1
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ :=
    Units.val_injective.countable
  have : CompactSpace (MonoidHom.ker mₛ) := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  have hθ (c : Jₛ) : IsLinearMap ℂ (fun f : ℬₛ ↦ sLocalAdelicThetaOnClasses F S f c) ∧
      Continuous (fun f : ℬₛ ↦ sLocalAdelicThetaOnClasses F S f c) := by
    induction c using QuotientGroup.induction_on with | H x => ?_
    simp only [sLocalAdelicThetaOnClasses_mk]
    exact ⟨⟨fun f f' ↦ congrArg (fun φ : C((SAdeleRing F S)ˣ, ℂ) ↦ φ x) (map_add thetaₛ f f'),
        fun a f ↦ congrArg (fun φ : C((SAdeleRing F S)ˣ, ℂ) ↦ φ x) (map_smul thetaₛ a f)⟩,
      schwartzBruhat_continuous_of_hasSum _ _ fun f ↦
        (sLocalAdelicTheta_hasSumUniformlyOn F S f {x} isCompact_singleton).hasSum rfl⟩
  have hcont (g : Jₛ) : Continuous (fun f : ℬₛ ↦ homogeneousThetaₛ ω f g) :=
    continuous_integral_of_continuous_eval (sLocalNormOneQuotientMeasure F S)
      (fun f h ↦ sLocalAdelicThetaOnClasses F S f (g * h.val) * (ω h : ℂ))
      (fun h ↦ ⟨fun f f' ↦ (congrArg (· * (ω h : ℂ)) ((hθ _).1.map_add f f')).trans
          (add_mul _ _ _),
        fun a f ↦ (congrArg (· * (ω h : ℂ)) ((hθ _).1.map_smul a f)).trans
          (smul_mul_assoc _ _ _)⟩)
      (fun h ↦ (hθ _).2.mul continuous_const)
      (fun f ↦ ((sLocalAdelicThetaOnClasses F S f).continuous.comp
        (continuous_const.mul continuous_subtype_val)).mul
          (continuous_subtype_val.comp ω.continuous))
      (fun f ↦ sLocalHomogeneousAdelicTheta_integrable F S ω f g)
  have hker : (⋂ g : Jₛ, (fun f : ℬₛ ↦ homogeneousThetaₛ ω f g) ⁻¹' {0}) =
      (LinearMap.ker (homogeneousThetaₛ ω) : Set ℬₛ) := by
    refine Set.ext fun f ↦ Set.mem_iInter.trans
      ((forall_congr' fun g ↦ Set.mem_singleton_iff).trans
        (Iff.trans ?_ (SetLike.mem_coe.trans LinearMap.mem_ker).symm))
    exact ⟨fun h ↦ ContinuousMap.ext h, fun h g ↦ congrArg (fun φ : C(Jₛ, ℂ) ↦ φ g) h⟩
  exact (congrArg (IsClosed (X := ℬₛ)) hker).mp
    (isClosed_iInter fun g ↦ isClosed_singleton.preimage (hcont g))

/-- Paper: Lemma 4.1.2.1(1), p. 145.
The kernels of the global zeta and global theta transforms agree. -/
theorem globalIdelicMellin_ker_eq :
    LinearMap.ker (globalIdelicMellin (F := F)) = LinearMap.ker theta𝔽 := by
  refine le_antisymm (fun f hf ↦ ?_) (globalIdelicMellin_vanishes_on_theta_kernel (F := F))
  have hinj : Injective (globalThetaMellin (F := F)) := globalThetaMellin_injective
  have h1 : globalThetaMellin (F := F) (Submodule.Quotient.mk f) = 0 :=
    (globalThetaMellin_mk f).trans (LinearMap.mem_ker.mp hf)
  have h2 : (Submodule.Quotient.mk f : GlobalAdelicThetaSpace F) = 0 :=
    hinj (h1.trans (map_zero (globalThetaMellin (F := F))).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp h2

section

open Filter

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
variable (m : G →* ℝ≥0ˣ) (η : PontryaginDual m.ker)

local notation "component" => {c : QuasiCharacter G | ∀ g : m.ker, c g.val = (η g : ℂ)}

/-- The subtype inclusion sends the codiscrete filter on a set to the codiscrete
filter within that set. This identifies the two descriptions of component restrictions. -/
theorem map_subtypeVal_codiscrete {X : Type*} [TopologicalSpace X] (s : Set X) :
    Filter.map (Subtype.val : s → X) (codiscrete s) = codiscreteWithin s := by
  ext U
  rw [Filter.mem_map, mem_codiscrete_subtype_iff_mem_codiscreteWithin,
    Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact ⟨fun h ↦ mem_of_superset h Set.inter_subset_left,
    fun h ↦ inter_mem h (self_mem_codiscreteWithin s)⟩

/-- Paper: Lemma 4.1.2.1(2), p. 145. The component restriction in (4.1.2.2) and (4.1.2.4)
takes the meromorphic class modulo codiscrete agreement on the norm-one component η. -/
def meromorphicComponentGerm (u : Germ (codiscrete (QuasiCharacter G)) ℂ) :
    Germ (codiscrete component) ℂ :=
  u.compTendsto Subtype.val (show Filter.map _ _ ≤ _ by
    rw [map_subtypeVal_codiscrete]
    exact codiscreteWithin_mono (Set.subset_univ _))

/-- Paper: Lemma 4.1.2.1(2), p. 145. The same representative gives the restricted class
when taken modulo codiscrete agreement within the component. -/
theorem meromorphicComponentGerm_ofFun (f : QuasiCharacter G → ℂ) :
    meromorphicComponentGerm m η (Germ.ofFun f) = Germ.ofFun (fun c : component ↦ f c.val) := rfl

private theorem meromorphicComponentGerm_zero_iff_regular_values
    (charts : HasNormTwistCharts m) (Z : QuasiCharacter G → ℂ) (b : QuasiCharacter G → WithTop ℤ)
    (regular : {c | 0 ≤ b c} ∈ Filter.codiscrete (QuasiCharacter G))
    (hc : ∀ c, 0 ≤ b c → ContinuousAt Z c) :
    meromorphicComponentGerm m η (Filter.Germ.ofFun Z) = 0 ↔
      ∀ c : {c // 0 ≤ b c}, c.val ∈ component → Z c.val = 0 := by
  change Germ.ofFun (fun c : component ↦ Z c.val) = (Germ.ofFun (fun _ ↦ (0 : ℂ)) : Germ (codiscrete component) ℂ) ↔ _
  rw [Germ.coe_eq]
  change {c | Z c = 0} ∈ Filter.map (Subtype.val : component → _) (codiscrete component) ↔ _
  rw [map_subtypeVal_codiscrete]
  constructor
  · intro hz c hη
    obtain ⟨e, he, _, ht⟩ := charts c.val
    have htend : Filter.Tendsto e.symm (𝓝[≠] (e c.val)) (𝓝 c.val) :=
      (e.tendsto_symm he).mono_left nhdsWithin_le_nhds
    have hwithin : Filter.Tendsto e.symm (𝓝[≠] (e c.val)) (𝓝[component \ {c.val}] c.val) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨htend, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source he)),
        self_mem_nhdsWithin] with z htarget hz'
      refine ⟨fun g ↦ ?_, fun heq ↦ hz' ?_⟩
      · simpa only [show m g.val = 1 from g.property, Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
          mul_one, hη g] using ht z htarget g.val
      · exact (e.right_inv htarget).symm.trans (congrArg e heq)
    have hzero : (fun z : ℂ ↦ Z (e.symm z)) =ᶠ[𝓝[≠] (e c.val)] (fun _ ↦ 0) :=
      (hwithin.mono_right (nhdsWithin_le_codiscreteWithin hη)).eventually hz
    exact tendsto_nhds_unique ((hc c.val c.property).tendsto.comp htend)
      (tendsto_const_nhds.congr' hzero.symm)
  · intro h
    have hr : {c | 0 ≤ b c} ∈ Filter.codiscreteWithin component :=
      Filter.codiscreteWithin_mono (Set.subset_univ _) regular
    filter_upwards [hr, Filter.self_mem_codiscreteWithin component] with c hc hη
    exact h ⟨c, hc⟩ hη

end

section HomogeneousUniqueness

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (m : G →* ℝ≥0ˣ) (hm : Continuous m)

local notation "unitaryChart(" χ ")" => quasiCharacterNormTwist m hm
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

/-- Norm twists of a unitary character agree on the norm-one subgroup. -/
theorem normOneRestriction_unitaryChart (χ : PontryaginDual G) (s : ℂ) (u : m.ker) :
    normOneRestriction m (unitaryChart(χ) s) u = (χ u.val : ℂ) := by
  change (χ u.val : ℂ) * (((m u.val : ℝ≥0) : ℝ) : ℂ) ^ s = _
  rw [u.prop]
  simp

include hm in
/-- A character on the norm-one group and one on the section determine a unitary character. -/
private theorem exists_character_on_split (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)
    (ω : PontryaginDual m.ker) (η : PontryaginDual ℝ≥0ˣ) :
    ∃ χ : PontryaginDual G, (∀ u : m.ker, χ u.val = ω u) ∧ ∀ t, χ (σ t) = η t := by
  have hrker (g : G) : g / σ (m g) ∈ m.ker := by simp [MonoidHom.mem_ker, hσ (m g)]
  let r : G →ₜ* m.ker :=
    { toFun := fun g ↦ ⟨g / σ (m g), hrker g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h ↦ Subtype.ext (by simp [mul_div_mul_comm])
      continuous_toFun := (continuous_id.div' (σ.continuous.comp hm)).subtype_mk hrker }
  refine ⟨(ω.comp r) * (η.comp ⟨m, hm⟩), fun u ↦ ?_, fun t ↦ ?_⟩
  · have hu : r u.val = u := Subtype.ext (by change _ / σ (m u.val) = _; rw [u.prop, map_one, div_one])
    change ω (r u.val) * η (m u.val) = _
    rw [hu, u.prop, map_one, mul_one]
  · have ht : r (σ t) = 1 := Subtype.ext (by change σ t / σ (m (σ t)) = 1; rw [hσ, div_self'])
    change ω (r (σ t)) * η (m (σ t)) = _
    rw [ht, hσ, map_one, one_mul]

/-- Fourier uniqueness on the norm section detects a homogeneous function on the entire group. -/
private theorem homogeneous_eq_zero_of_radial_integrals (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)
    (ω : PontryaginDual m.ker) (θ : C(G, ℂ))
    (hθ : ∀ (u : m.ker) g, θ (u.val⁻¹ * g) = (ω u : ℂ) * θ g)
    (hI : ∀ χ : PontryaginDual G, (∀ u : m.ker, χ u.val = ω u) →
      let v := fun t ↦ θ (σ t) * unitaryChart(χ) 2 (σ t)
      Integrable v positiveRealHaar ∧ ∫ t, v t ∂positiveRealHaar = 0) : θ = 0 := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have : LocallyCompactSpace ℝ≥0ˣ := e.symm.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology ℝ≥0ˣ := e.symm.isEmbedding.secondCountableTopology
  let w := quasiCharacterNormTwist (MonoidHom.id ℝ≥0ˣ) continuous_id 1 2
  let φ := θ.comp σ.toContinuousMap
  have hFourier (η : PontryaginDual ℝ≥0ˣ) :
      let v := fun t ↦ φ t * w t * (η t : ℂ)
      Integrable v positiveRealHaar ∧ ∫ t, v t ∂positiveRealHaar = 0 := by
    obtain ⟨χ, hu, ht⟩ := exists_character_on_split m hm σ hσ ω η
    have he : (fun t ↦ θ (σ t) * unitaryChart(χ) 2 (σ t)) = fun t ↦ φ t * w t * (η t : ℂ) := by
      funext t
      change θ (σ t) * ((χ (σ t) : ℂ) * (((m (σ t) : ℝ≥0) : ℝ) : ℂ) ^ (2 : ℂ)) =
        θ (σ t) * (1 * ((t.val : ℝ) : ℂ) ^ (2 : ℂ)) * (η t : ℂ)
      rw [hσ, ht, one_mul, mul_right_comm, mul_assoc]
    exact he ▸ hI χ hu
  have hφ : φ = 0 := eq_zero_of_weighted_integrals positiveRealHaar φ w
    (by simpa using (hFourier 1).1) fun η ↦ (hFourier η).2
  ext g
  let u : m.ker := ⟨σ (m g) / g, MonoidHom.mem_ker.mpr (by rw [map_div, hσ, div_self'])⟩
  have hu : u.val⁻¹ * σ (m g) = g := by change (_ / _)⁻¹ * _ = _; rw [inv_div, div_mul_cancel]
  have h := hθ u (σ (m g))
  rw [hu, show θ (σ (m g)) = 0 from DFunLike.congr_fun hφ (m g), mul_zero] at h
  exact h

end HomogeneousUniqueness

/-- A vanishing homogeneous theta function has zero integral on the norm section. -/
private theorem integral_zero_theta {G : Type*} [TopologicalSpace G] (σ : ℝ≥0ˣ → G)
    (c : G → ℂ) {θ : C(G, ℂ)} (hθ : θ = 0) :
    (∫ t, θ (σ t) * c (σ t) ∂positiveRealHaar) = 0 := by
  rw [hθ]
  simp only [ContinuousMap.zero_apply, zero_mul, integral_zero]

/-- The regular-value criterion for the global homogeneous theta kernel
is used for point evaluations in §§4.2, 4.5, 5.3 and 8.2–8.5. -/
theorem mem_homogeneousAdelicTheta_ker_iff_prev (ω : PontryaginDual (MonoidHom.ker m𝔽)) (f : ℬ𝔽) :
    f ∈ LinearMap.ker (homogeneousTheta𝔽 ω) ↔
      ∀ c : {c : X𝔽 // 0 ≤ globalIdelicOrderBound c},
        (∀ h : MonoidHom.ker m𝔽, normOneRestriction m𝔽 c.val h = (ω h : ℂ)) →
        (globalIdelicMellin_prev (F := F) f).val c = 0 := by
  change homogeneousAdelicTheta ω f = 0 ↔ ∀ c : {c : X𝔽 // 0 ≤ globalIdelicOrderBound c},
    (∀ u : MonoidHom.ker m𝔽, normOneRestriction m𝔽 c.val u = (ω u : ℂ)) →
      globalIdelicZFunction f c.val = 0
  let τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F :=
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleNorm F) := canonicalIdeleNormSection_rightInverse F
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let σ := q.comp τ
  have hσ : RightInverse σ m𝔽 := hτ
  have hres (χ : PontryaginDual C𝔽) (s : ℂ) (u : MonoidHom.ker m𝔽) :
      normOneRestriction m𝔽 (ideleClassNormTwist χ s) u = (χ u.val : ℂ) :=
    normOneRestriction_unitaryChart m𝔽 (isProperMap_ideleClassNorm F).continuous χ s u
  constructor
  · intro hθ c hc
    refine (exists_ideleClassNormTwist (F := F) c.val).elim fun χ hχ' ↦ hχ'.elim fun s hs ↦ ?_
    have hu (u : MonoidHom.ker m𝔽) : χ u.val = ω u :=
      Circle.ext ((hres χ s u).symm.trans (by rw [hs]; exact hc u))
    have he := (homogeneousThetaMellinIntegral_meromorphicContinuation τ ω f hτ χ hu 0).mp
      ⟨fun _ _ ↦ analyticAt_const.meromorphicNFAt, fun z _ ↦
        (integral_zero_theta σ (ideleClassNormTwist χ z) hθ).symm⟩
    change globalIdelicZFunction f c.val = 0
    exact hs ▸ (congrFun he s).symm
  · intro hv
    refine homogeneous_eq_zero_of_radial_integrals m𝔽 (isProperMap_ideleClassNorm F).continuous σ hσ
      ω (homogeneousAdelicTheta ω f) (homogeneousAdelicTheta_homogeneous ω f) fun χ hu ↦ ?_
    let c := ideleClassNormTwist χ 2
    have hs : 1 < (2 : ℂ).re := by norm_num
    have hc := globalTwist_mem_rightHalf χ hs
    have hω (u : MonoidHom.ker m𝔽) : normOneRestriction m𝔽 c u = (ω u : ℂ) :=
      (hres χ 2 u).trans (congrArg Subtype.val (hu u))
    refine ⟨homogeneousThetaMellinIntegral_integrable τ ω f hτ c ⟨hc, hω⟩, ?_⟩
    change homogeneousThetaMellinIntegral τ ω f c = 0
    exact ((globalThetaMellinIntegral_eq_homogeneous τ ω f hτ) ⟨hc, hω⟩).symm.trans
      ((globalThetaMellinIntegral_eq_idelic f hc).trans ((globalIdelicZFunction_eq_integral f hc).symm.trans
        (hv ⟨c, globalOrderBound_rightHalf χ hs⟩ hω)))

/-- Paper: Lemma 4.1.2.1(2), p. 145.
The global homogeneous theta kernel consists of tests whose meromorphic
Mellin transform vanishes on the component indexed by ω. -/
theorem mem_homogeneousAdelicTheta_ker_iff (ω : PontryaginDual (MonoidHom.ker m𝔽)) (f : ℬ𝔽) :
    f ∈ LinearMap.ker (homogeneousTheta𝔽 ω) ↔
      meromorphicComponentGerm m𝔽 ω (globalIdelicMellin f).val = 0 := by
  rw [mem_homogeneousAdelicTheta_ker_iff_prev, globalIdelicMellin_apply]
  exact (meromorphicComponentGerm_zero_iff_regular_values m𝔽 ω (ideleClass_hasNormTwistCharts F)
    _ _ globalIdelicOrderBound_regular_codiscrete fun c hc ↦
      continuousAt_of_normTwist _ (isProperMap_ideleClassNorm F).continuous (ideleClass_hasNormTwistCharts F) c
        ((globalZ_centered f c).2.2 hc).continuousAt).symm

/-- Paper: Lemma 4.1.2.2(1), p. 146.
The kernels of the S-local zeta and S-local theta transforms agree. -/
theorem sLocalIdelicMellin_ker_eq :
    LinearMap.ker (sLocalIdelicMellin (F := F) (S := S)) = LinearMap.ker thetaₛ := by
  refine le_antisymm (fun f hf ↦ ?_)
    (sLocalIdelicMellin_vanishes_on_theta_kernel (F := F) (S := S))
  have hinj : Injective (sLocalThetaMellin (F := F) (S := S)) := sLocalThetaMellin_injective
  have h1 : sLocalThetaMellin (F := F) (S := S) (Submodule.Quotient.mk f) = 0 :=
    (sLocalThetaMellin_mk f).trans (LinearMap.mem_ker.mp hf)
  have h2 : (Submodule.Quotient.mk f : SLocalAdelicThetaSpace F S) = 0 :=
    hinj (h1.trans (map_zero (sLocalThetaMellin (F := F) (S := S))).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp h2

/-- The regular-value criterion for the S-local homogeneous theta kernel
is used for point evaluations in §§4.2–4.5, 8.2–8.3 and 9.1. -/
theorem mem_sLocalHomogeneousAdelicTheta_ker_iff_prev (ω : PontryaginDual (MonoidHom.ker mₛ)) (f : ℬₛ) :
    f ∈ LinearMap.ker (homogeneousThetaₛ ω) ↔
      ∀ c : {c : Xₛ // 0 ≤ sLocalIdelicOrderBound c},
        (∀ h : MonoidHom.ker mₛ, normOneRestriction mₛ c.val h = (ω h : ℂ)) →
        (sLocalIdelicMellin_prev (F := F) (S := S) f).val c = 0 := by
  change homogeneousThetaₛ ω f = 0 ↔ ∀ c : {c : Xₛ // 0 ≤ sLocalIdelicOrderBound c},
    (∀ u : MonoidHom.ker mₛ, normOneRestriction mₛ c.val u = (ω u : ℂ)) →
      sLocalIdelicZFunction f c.val = 0
  let p := Units.map (adeleProjection F S).toMonoidHom
  have hp : Continuous p := (continuous_fst.prodMk (continuous_pi fun v : S ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let τ : ℝ≥0ˣ →ₜ* (SAdeleRing F S)ˣ := ⟨p.comp (canonicalIdeleNormSection F),
    hp.comp (canonicalIdeleNormSection_continuous F)⟩
  have hτ : RightInverse τ (sIdeleNorm F S) := thetaSection_rightInverse F S
  let q : (SAdeleRing F S)ˣ →ₜ* Jₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let σ := q.comp τ
  have hσ : RightInverse σ mₛ := hτ
  let res (χ : PontryaginDual Jₛ) := χ.comp
    (⟨Subgroup.subtype (MonoidHom.ker mₛ), continuous_subtype_val⟩ : (MonoidHom.ker mₛ) →ₜ* Jₛ)
  have hres (χ : PontryaginDual Jₛ) (s : ℂ) (u : MonoidHom.ker mₛ) :
      normOneRestriction mₛ (unitaryₛ(χ) s) u = (χ u.val : ℂ) :=
    normOneRestriction_unitaryChart mₛ (isProperMap_sIdeleQuotientNorm F S).continuous χ s u
  have hint (χ : PontryaginDual Jₛ) (z : ℂ) (hz : 0 < z.re) :
      sLocalRadialMellinIntegral τ f χ z = sLocalIdelicZFunction f (unitaryₛ(χ) z) := by
    have hr : ∃ (ψ : PontryaginDual Jₛ) (s : ℂ), 0 < s.re ∧ unitaryₛ(χ) z = unitaryₛ(ψ) s :=
      ⟨χ, z, hz, rfl⟩
    exact (sLocalRadialMellinIntegral_eq_theta τ hτ f χ z hz).trans
      ((sLocalThetaMellinIntegral_eq_zeta f hr).trans (sLocalIdelicZFunction_eq_integral f hr).symm)
  constructor
  · intro hθ c hc
    refine (exists_sLocalNormTwist (F := F) (S := S) c.val).elim fun χ hχ' ↦ hχ'.elim fun s hs ↦ ?_
    have hχ : res χ = ω := ContinuousMonoidHom.ext fun u ↦ Circle.ext
      ((hres χ s u).symm.trans (by rw [hs]; exact hc u))
    change sLocalIdelicZFunction f c.val = 0
    rw [← hs]
    have hzero : homogeneousThetaₛ (res χ) f = 0 :=
      (congrArg (fun ψ ↦ homogeneousThetaₛ ψ f) hχ).trans hθ
    have hv (z : ℂ) (hz : 0 < z.re) : sLocalIdelicZFunction f (unitaryₛ(χ) z) = 0 := by
      exact (hint χ z hz).symm.trans
        (integral_zero_theta σ (unitaryₛ(χ) z) (θ := homogeneousThetaₛ (res χ) f) hzero)
    exact congrFun (eq_of_agree_rightHalf (sLocalIdelicZFunction_meromorphic f χ)
      (V := 0) (fun _ _ ↦ analyticAt_const.meromorphicNFAt) 0 hv) s
  · intro hv
    refine homogeneous_eq_zero_of_radial_integrals mₛ (isProperMap_sIdeleQuotientNorm F S).continuous σ hσ
      ω (homogeneousThetaₛ ω f) (sLocalHomogeneousAdelicTheta_homogeneous F S ω f) fun χ hu ↦ ?_
    have he : res χ = ω := ContinuousMonoidHom.ext hu
    let c := unitaryₛ(χ) 2
    have hs : 0 < (2 : ℂ).re := by norm_num
    have hω (u : MonoidHom.ker mₛ) : normOneRestriction mₛ c u = (ω u : ℂ) :=
      (hres χ 2 u).trans (congrArg Subtype.val (hu u))
    have hi := sLocalRadialMellinIntegral_integrable τ hτ f χ 2 hs
    change Integrable (fun t ↦ homogeneousThetaₛ (res χ) f (σ t) * c (σ t)) positiveRealHaar at hi
    have hz := (hint χ 2 hs).trans (hv ⟨c, sLocalOrderBound_positive χ hs⟩ hω)
    change (∫ t, homogeneousThetaₛ (res χ) f (σ t) * c (σ t) ∂positiveRealHaar) = 0 at hz
    let P (ψ : PontryaginDual (MonoidHom.ker mₛ)) :=
      let v := fun t ↦ homogeneousThetaₛ ψ f (σ t) * c (σ t)
      Integrable v positiveRealHaar ∧ ∫ t, v t ∂positiveRealHaar = 0
    exact (congrArg P he).mp (show P (res χ) from ⟨hi, hz⟩)

/-- Paper: Lemma 4.1.2.2(2), p. 146.
The S-local homogeneous theta kernel consists of tests whose meromorphic
Mellin transform vanishes on the component indexed by ω. -/
theorem mem_sLocalHomogeneousAdelicTheta_ker_iff (ω : PontryaginDual (MonoidHom.ker mₛ)) (f : ℬₛ) :
    f ∈ LinearMap.ker (homogeneousThetaₛ ω) ↔
      meromorphicComponentGerm mₛ ω (sLocalIdelicMellin f).val = 0 := by
  rw [mem_sLocalHomogeneousAdelicTheta_ker_iff_prev, sLocalIdelicMellin_apply]
  exact (meromorphicComponentGerm_zero_iff_regular_values mₛ ω (sIdeleQuotient_hasNormTwistCharts F S)
    _ _ sLocalIdelicOrderBound_regular_codiscrete fun c hc ↦
      continuousAt_of_normTwist _ (isProperMap_sIdeleQuotientNorm F S).continuous (sIdeleQuotient_hasNormTwistCharts F S) c
        ((sLocalZ_centered f c).2.2 hc).continuousAt).symm

private theorem globalUnitaryChart_injective (χ : PontryaginDual C𝔽) :
    Injective (ideleClassNormTwist χ) := by
  intro s t h
  let w := quasiCharacterNormTwist (MonoidHom.id ℝ≥0ˣ) continuous_id 1 s
  have hw (u : ℝ≥0ˣ) : w u = ((u.val : ℝ) : ℂ) ^ s := one_mul _
  apply (existsUnique_complexPower w).unique hw
  intro u
  let g : C𝔽 := QuotientGroup.mk (canonicalIdeleNormSection F u)
  have hg : m𝔽 g = u := canonicalIdeleNormSection_rightInverse F u
  have he := DFunLike.congr_fun h g
  change (χ g : ℂ) * (((m𝔽 g : ℝ≥0) : ℝ) : ℂ) ^ s =
    (χ g : ℂ) * (((m𝔽 g : ℝ≥0) : ℝ) : ℂ) ^ t at he
  rw [hg] at he
  exact (hw u).trans (mul_left_cancel₀ (Circle.coe_ne_zero _) he)

private theorem globalOrderBound_regular {c : X𝔽} (h : 0 ≤ globalIdelicOrderBound c) :
    c ≠ 1 ∧ c ≠ ideleClassNormTwist (1 : PontryaginDual C𝔽) 1 := by
  apply not_or.mp
  intro hc
  rw [globalIdelicOrderBound, ite_eq_left hc] at h
  exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp h)

private theorem globalZ_rightHalf_evalCLM (χ : PontryaginDual C𝔽) {z : ℂ}
    (hz : 1 < z.re) : ∃ L : ℬ𝔽 →L[ℂ] ℂ,
      ∀ f, L f = globalIdelicZFunction f (ideleClassNormTwist χ z) := by
  let d := ideleClassNormTwist χ z
  let x : {d : X𝔽 // 0 ≤ globalIdelicOrderBound d} := ⟨d, globalOrderBound_rightHalf χ hz⟩
  let L : ℬ𝔽 →ₗ[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp
    (IsLinearMap.mk' _ (globalIdelicZFunction_isLinear (F := F)))
  have hr := globalTwist_mem_rightHalf χ hz
  refine ⟨⟨L, ?_⟩, fun _ ↦ rfl⟩
  change Continuous (fun f : ℬ𝔽 ↦ globalIdelicZFunction f d)
  have he : (fun f : ℬ𝔽 ↦ globalIdelicZFunction f d) = fun f ↦ globalIdelicZetaIntegral f d :=
    funext fun f ↦ globalIdelicZFunction_eq_integral f hr
  exact (congrArg Continuous he).mpr (continuous_globalIdelicZetaIntegral d hr)

private theorem globalZ_chart_evalCLM (χ : PontryaginDual C𝔽) (s : ℂ)
    (hs : 0 ≤ globalIdelicOrderBound (ideleClassNormTwist χ s)) :
    ∃ L : ℬ𝔽 →L[ℂ] ℂ, ∀ f, L f = globalIdelicZFunction f (ideleClassNormTwist χ s) := by
  classical
  let : BarrelledSpace ℂ ℬ𝔽 := (adeleSchwartz_montel (F := F)).2.1
  let bad := ideleClassNormTwist χ ⁻¹' ({1, ideleClassNormTwist (1 : PontryaginDual C𝔽) 1} : Set X𝔽)
  have hb : bad.Finite := ((Set.finite_singleton _).insert _).preimage (globalUnitaryChart_injective χ).injOn
  have hreg {z : ℂ} (h : 0 ≤ globalIdelicOrderBound (ideleClassNormTwist χ z)) : z ∈ badᶜ :=
    not_or.mpr (globalOrderBound_regular h)
  have hcon := hb.countable.isConnected_compl_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  have hpos : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact exists_continuousLinearMap_of_analytic_continuation
    (fun f : ℬ𝔽 ↦ fun z ↦ globalIdelicZFunction f (ideleClassNormTwist χ z))
    hb.isClosed.isOpen_compl hcon.isPreconnected (fun f z hz ↦ (globalIdelicZFunction_poles f χ).1 z
      (not_or.mp hz)) (b := 2) (hreg (globalOrderBound_rightHalf χ (by norm_num)))
    (hpos.mono fun _ ↦ globalZ_rightHalf_evalCLM χ)
    (hreg hs)

/-- Paper: Lemma 4.1.3.1(1), p. 149.
The global idelic Mellin transform is continuous for compact convergence away from
the trivial and norm characters. -/
theorem globalIdelicMellin_continuous :
    Continuous (globalIdelicMellin_prev (F := F)) := by
  let : BarrelledSpace ℂ ℬ𝔽 := (adeleSchwartz_montel (F := F)).2.1
  let P (d : X𝔽) := 0 ≤ globalIdelicOrderBound d →
    ∃ L : ℬ𝔽 →L[ℂ] ℂ, ∀ f, L f = globalIdelicZFunction f d
  have hP (d : X𝔽) : P d := (exists_ideleClassNormTwist d).elim fun χ hχ ↦ hχ.elim fun s hs ↦
    (congrArg P hs).mp (globalZ_chart_evalCLM χ s)
  exact (continuous_of_continuous_eval_barrelled (globalZValues : ℬ𝔽 → _)
    (fun c ↦ hP c.val c.property)).subtype_mk globalIdelicZFunction_mem

section Translate

private theorem integral_translate_character {G : Type*} [Group G] {mG : MeasurableSpace G}
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (u : G → ℂ) (c : G →* ℂ) (g : G) :
    (∫ x, u (g⁻¹ * x) * c x ∂μ) = c g * ∫ x, u x * c x ∂μ := by
  rw [← integral_mul_left_eq_self (μ := μ) (fun x ↦ u (g⁻¹ * x) * c x) g, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by simp only [inv_mul_cancel_left, map_mul, mul_left_comm])

private theorem normTwist_eval_analytic {G : Type*} [CommGroup G] [TopologicalSpace G]
    (m : G →* ℝ≥0ˣ) (hm : Continuous m) (c : QuasiCharacter G) (g : G) (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ quasiCharacterNormTwist m hm c z g) s := by
  let N : ℂ := (((m g : ℝ≥0) : ℝ) : ℂ)
  have hn : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (m g).ne_zero)
  change AnalyticAt ℂ (fun z ↦ c g * N ^ z) s
  exact analyticAt_const.mul ((differentiable_id.const_cpow (Or.inl hn)).analyticAt s)

end Translate

/-- Paper: Lemma 4.1.3.1(1), p. 149.
Global Mellin evaluation at a regular character intertwines inverse left translation
with multiplication by that character on the class of the translating idele.
These evaluations determine the meromorphic identity on every component. -/
theorem globalIdelicMellin_prev_unitTranslate (g : IdeleGroup (𝓞 F) F) (f : ℬ𝔽)
    (c : {c : X𝔽 // 0 ≤ globalIdelicOrderBound c}) :
    (globalIdelicMellin_prev (F := F) (schwartzBruhatUnitTranslate g f)).val c =
      c.val (QuotientGroup.mk g) * (globalIdelicMellin_prev (F := F) f).val c := by
  change globalIdelicZFunction (schwartzBruhatUnitTranslate g f) c.val =
    c.val (QuotientGroup.mk g) * globalIdelicZFunction f c.val
  obtain ⟨χ, s, hs⟩ := exists_ideleClassNormTwist c.val
  rw [← hs]
  let q := (QuotientGroup.mk g : C𝔽)
  let L := fun z ↦ ideleClassNormTwist χ z q
  let Z := fun z ↦ globalIdelicZFunction f (ideleClassNormTwist χ z)
  have hL (z : ℂ) : AnalyticAt ℂ L z := normTwist_eval_analytic m𝔽 (isProperMap_ideleClassNorm F).continuous _ q z
  have hn (z : ℂ) : L z ≠ 0 := ((Group.isUnit q).map (ideleClassNormTwist χ z)).ne_zero
  refine congrFun (eq_of_agree_rightHalf (globalIdelicZFunction_meromorphic _ χ)
    (V := L * Z) (fun z hz ↦ (meromorphicNFAt_mul_iff_right (hL z) (hn z)).mpr
      (globalIdelicZFunction_meromorphic f χ hz)) 1 fun z hz ↦ ?_) s
  have hr := globalTwist_mem_rightHalf χ hz
  simp only [L, Z, Pi.mul_apply, globalIdelicZFunction_eq_integral _ hr]
  let : MeasurableSpace (IdeleGroup (𝓞 F) F) := borel _
  let : BorelSpace (IdeleGroup (𝓞 F) F) := ⟨rfl⟩
  have : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1
  exact integral_translate_character (multiplicativeTamagawaMeasure F)
    (fun x ↦ f (Multiplicative.ofAdd x.val))
    ((ideleClassNormTwist χ z).toMonoidHom.comp (QuotientGroup.mk' _)) g

/-- Paper: Lemma 4.1.3.1(1), p. 149.
Translation multiplies the global meromorphic class by evaluation at the translating idele. -/
theorem globalIdelicMellin_unitTranslate (g : IdeleGroup (𝓞 F) F) (f : ℬ𝔽) :
    (globalIdelicMellin (schwartzBruhatUnitTranslate g f)).val =
      Filter.Germ.ofFun (fun c : X𝔽 ↦ c (QuotientGroup.mk g)) *
        (globalIdelicMellin f).val := by
  rw [globalIdelicMellin_apply, globalIdelicMellin_apply, ← Filter.Germ.coe_mul]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.mem_of_superset (globalIdelicOrderBound_regular_codiscrete (F := F))
    (fun c hc ↦ globalIdelicMellin_prev_unitTranslate g f ⟨c, hc⟩)

private theorem sLocalZ_rightHalf_evalCLM (χ : PontryaginDual Jₛ) {z : ℂ}
    (hz : 0 < z.re) : ∃ L : ℬₛ →L[ℂ] ℂ,
      ∀ f, L f = sLocalIdelicZFunction f (unitaryₛ(χ) z) := by
  let d := unitaryₛ(χ) z
  have hd : ∃ (ψ : PontryaginDual Jₛ) (t : ℂ), 0 < t.re ∧ d = unitaryₛ(ψ) t := ⟨χ, z, hz, rfl⟩
  have h := sLocalIdelicZetaIntegral_tempered d hd
  exact ⟨h.choose, fun f ↦ (h.choose_spec f).trans (sLocalIdelicZFunction_eq_integral f hd).symm⟩

private theorem sLocalZ_chart_evalCLM (χ : PontryaginDual Jₛ) (s : ℂ)
    (hs : 0 ≤ sLocalIdelicOrderBound (unitaryₛ(χ) s)) :
    ∃ L : ℬₛ →L[ℂ] ℂ, ∀ f, L f = sLocalIdelicZFunction f (unitaryₛ(χ) s) := by
  classical
  let : BarrelledSpace ℂ ℬₛ := (sAdeleSchwartz_montel (F := F) S).1
  let ρ := fun z ↦ sLocalRhoFactor (unitaryₛ(χ) z)
  let U := {z : ℂ | 0 ≤ meromorphicOrderAt ρ z}
  have hr : Meromorphic ρ := sLocalRhoFactor_meromorphic χ
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
    rw [← nhdsNE_sup_pure z, Filter.mem_sup]
    exact ⟨(hr z).eventually_analyticAt.mono fun _ ha ↦ ha.meromorphicOrderAt_nonneg, hz⟩
  have ha : {z | AnalyticAt ℂ ρ z} ⊆ U := fun ⦃_⦄ hz ↦ hz.meromorphicOrderAt_nonneg
  have hb : Uᶜ.Countable := hr.countable_compl_analyticAt.mono (Set.compl_subset_compl.mpr ha)
  have hcon : IsPreconnected U := by
    simpa only [compl_compl] using (hb.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hreg {z : ℂ} (h : 0 ≤ sLocalIdelicOrderBound (unitaryₛ(χ) z)) : z ∈ U := by
    rw [sLocalOrderBound_chart, le_min_iff] at h
    exact h.2
  have hpos : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact exists_continuousLinearMap_of_analytic_continuation
    (fun f : ℬₛ ↦ fun z ↦ sLocalIdelicZFunction f (unitaryₛ(χ) z))
    hU hcon (fun f z hz ↦ (sLocalIdelicZFunction_meromorphic f χ (Set.mem_univ z))
      |>.meromorphicOrderAt_nonneg_iff_analyticAt.mp
        ((le_min le_rfl hz).trans (sLocalIdelicZFunction_poles f χ z)))
    (b := 1) (hreg (sLocalOrderBound_positive χ (by norm_num)))
    (hpos.mono fun _ ↦ sLocalZ_rightHalf_evalCLM χ) (hreg hs)

/-- Chapter 4 files Sec2b, Sec3a and Sec4 and Chapter 8 files Sec2 and Sec3 use continuity
with the polar part of ρ_S as the order bound, identified in the edition with div(L_S). -/
theorem sLocalIdelicMellin_continuous_prev :
    Continuous (sLocalIdelicMellin_prev (F := F) (S := S)) := by
  let : BarrelledSpace ℂ ℬₛ := (sAdeleSchwartz_montel (F := F) S).1
  let P (d : Xₛ) := 0 ≤ sLocalIdelicOrderBound d →
    ∃ L : ℬₛ →L[ℂ] ℂ, ∀ f, L f = sLocalIdelicZFunction f d
  have hP (d : Xₛ) : P d := (exists_sLocalNormTwist d).elim fun χ hχ ↦ hχ.elim fun s hs ↦
    (congrArg P hs).mp (sLocalZ_chart_evalCLM χ s)
  exact (continuous_of_continuous_eval_barrelled (sLocalZValues : ℬₛ → _)
    (fun c ↦ hP c.val c.property)).subtype_mk sLocalIdelicZFunction_mem

/-- Paper: §4.1.3, p. 148.
The coefficient of D_S at a character is the signed meromorphic order of L_S there. -/
def sLocalHeckeLOrder (c : Xₛ) : WithTop ℤ :=
  meromorphicOrderAt (fun z ↦ sLocalHeckeL (normChartₛ c z)) 0

private theorem sLocalHeckeL_chart_ne_zero (χ : PontryaginDual Jₛ) (s : ℂ) (hs : 0 < s.re) :
    sLocalHeckeL (unitaryₛ(χ) s) ≠ 0 := by
  classical
  obtain ⟨η, hη, hr, -⟩ := sLocal_character_extension χ
  rw [sLocalHeckeL_eq_partialEulerProduct χ η hη hr]
  refine mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos η hs)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_)
  unfold finiteHeckeEulerFactor
  split_ifs
  · refine inv_ne_zero (sub_ne_zero.mpr fun he ↦ ?_)
    have hn := congrArg norm he
    have hq : 1 < (v.val.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
    rw [norm_one, norm_mul, norm_ideleClassNormTwist_zero_localValue, one_mul,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),
      Complex.neg_re] at hn
    exact (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)).ne hn.symm
  · exact one_ne_zero

private theorem sLocalHeckeL_inv_chart_order_zero (χ : PontryaginDual Jₛ) (s : ℂ) (hs : 0 < s.re) :
    meromorphicOrderAt (fun z ↦ (sLocalHeckeL (unitaryₛ(χ) z))⁻¹) s = 0 := by
  have hA := (sLocalHeckeL_inv_differentiable χ).analyticAt s
  exact hA.meromorphicOrderAt_eq.trans (by
    rw [hA.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sLocalHeckeL_chart_ne_zero χ s hs))]
    rfl)

private theorem sLocalHeckeL_chart_order_nonpos (χ : PontryaginDual Jₛ) (s : ℂ) :
    meromorphicOrderAt (fun z ↦ sLocalHeckeL (unitaryₛ(χ) z)) s ≤ 0 := by
  let L (z : ℂ) := sLocalHeckeL (unitaryₛ(χ) z)
  have hA : Differentiable ℂ L⁻¹ := sLocalHeckeL_inv_differentiable χ
  have hM : MeromorphicOn L⁻¹ Set.univ := fun z _ ↦ (hA.analyticAt z).meromorphicAt
  have h₁ : meromorphicOrderAt L⁻¹ 1 = 0 :=
    sLocalHeckeL_inv_chart_order_zero χ 1 (by simp)
  have ht := hM.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) (Set.mem_univ s) (h₁.trans_ne (by simp))
  have hn := (hA.analyticAt s).meromorphicOrderAt_nonneg
  have he : meromorphicOrderAt L s = - meromorphicOrderAt L⁻¹ s := by
    rw [← meromorphicOrderAt_inv, inv_inv]
  change meromorphicOrderAt L s ≤ 0
  rw [he]
  cases ho : meromorphicOrderAt L⁻¹ s with
  | top => exact (ht ho).elim
  | coe n =>
    rw [ho] at hn
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg]
    exact WithTop.coe_le_coe.mpr (neg_nonpos.mpr (WithTop.coe_le_coe.mp hn))

/-- Paper: §4.1.3, p. 148.
The polar part of the divisor of ρ_S equals the full divisor of L_S. -/
theorem sLocalIdelicOrderBound_eq_heckeLOrder (c : Xₛ) :
    sLocalIdelicOrderBound c = sLocalHeckeLOrder c := by
  obtain ⟨χ, s, rfl⟩ := exists_sLocalNormTwist c
  let L (z : ℂ) := sLocalHeckeL (unitaryₛ(χ) z)
  let D (z : ℂ) := (sLocalHeckeL (unitaryₛ(χ⁻¹) (1 - z)))⁻¹
  let ε (z : ℂ) := sLocalEpsilonFactor (unitaryₛ(χ) z)
  have hD : AnalyticAt ℂ D s :=
    ((sLocalHeckeL_inv_differentiable χ⁻¹).analyticAt (1 - s)).comp
      (analyticAt_const.sub analyticAt_id)
  have hε : AnalyticAt ℂ ε s := (sLocalEpsilonFactor_entire χ) s (Set.mem_univ s)
  have hratio :
      Filter.EventuallyEq (𝓝[≠] s) (fun z ↦ sLocalRhoFactor (unitaryₛ(χ) z)) (ε * (L * D)) := by
    filter_upwards [nhdsNE_le_codiscrete s (sLocalRhoFactor_eq_epsilon_mul χ)] with z hz
    simpa only [Pi.mul_apply, ε, L, D, div_eq_mul_inv, sLocal_dual_chart] using hz
  rw [sLocalOrderBound_chart]
  have hL : sLocalHeckeLOrder (unitaryₛ(χ) s) = meromorphicOrderAt L s := by
    simp only [sLocalHeckeLOrder, normTwist_normTwist]
    change meromorphicOrderAt (fun z ↦ L (z + s)) 0 = _
    rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, zero_add]
  rw [hL, meromorphicOrderAt_congr hratio,
    meromorphicOrderAt_mul_of_ne_zero hε (sLocalEpsilonFactor_ne_zero _)]
  by_cases hs : 0 < s.re
  · have hInv : AnalyticAt ℂ L⁻¹ s := (sLocalHeckeL_inv_differentiable χ).analyticAt s
    have ho : meromorphicOrderAt L s = 0 := by
      have h := sLocalHeckeL_inv_chart_order_zero χ s hs
      change meromorphicOrderAt L⁻¹ s = 0 at h
      rw [← inv_inv L, meromorphicOrderAt_inv, h, neg_zero]
    have hm : MeromorphicAt L s := by simpa only [inv_inv] using hInv.meromorphicAt.inv
    rw [meromorphicOrderAt_mul hm hD.meromorphicAt, ho, zero_add]
    exact min_eq_left hD.meromorphicOrderAt_nonneg
  · have hpos : 0 < (1 - s).re := by simpa using (show s.re < 1 by linarith)
    have hd : D s ≠ 0 := inv_ne_zero (sLocalHeckeL_chart_ne_zero χ⁻¹ (1 - s) hpos)
    rw [mul_comm L D, meromorphicOrderAt_mul_of_ne_zero hD hd]
    exact min_eq_right (sLocalHeckeL_chart_order_nonpos χ s)

/-- Paper: Lemma 4.1.3.1(2), p. 149.
The S-local transform with lower order bound D_S = div(L_S). -/
def sLocalIdelicMellinWithHeckeDivisor :
    ℬₛ →ₗ[ℂ] ↥(meromorphicWithPoleBound normChartₛ sLocalHeckeLOrder) :=
  (funext (sLocalIdelicOrderBound_eq_heckeLOrder (F := F) (S := S))) ▸
    sLocalIdelicMellin_prev (F := F) (S := S)

/-- Paper: Lemma 4.1.3.1(2), p. 149.
The transform bounded by D_S gives the continued integral at each regular character. -/
theorem sLocalIdelicMellinWithHeckeDivisor_apply (f : ℬₛ)
    (c : {c : Xₛ // 0 ≤ sLocalHeckeLOrder c}) :
    (sLocalIdelicMellinWithHeckeDivisor f).val c = sLocalIdelicZFunction f c.val := by
  suffices ∀ (b : Xₛ → WithTop ℤ) (h : sLocalIdelicOrderBound = b)
      (d : {d : Xₛ // 0 ≤ b d}),
      ((h ▸ sLocalIdelicMellin_prev (F := F) (S := S) :
        ℬₛ →ₗ[ℂ] ↥(meromorphicWithPoleBound normChartₛ b)) f).val d =
          sLocalIdelicZFunction f d.val from this _ _ c
  rintro b rfl d
  rfl

/-- Paper: Lemma 4.1.3.1(2), p. 149.
The S-local Mellin transform is continuous for compact convergence off the poles of L_S. -/
theorem sLocalIdelicMellin_continuous :
    Continuous (sLocalIdelicMellinWithHeckeDivisor (F := F) (S := S)) := by
  suffices ∀ (b : Xₛ → WithTop ℤ) (h : sLocalIdelicOrderBound = b),
      Continuous (h ▸ sLocalIdelicMellin_prev (F := F) (S := S) :
        ℬₛ →ₗ[ℂ] ↥(meromorphicWithPoleBound normChartₛ b)) from this _ _
  rintro b rfl
  exact sLocalIdelicMellin_continuous_prev

/-- Paper: Lemma 4.1.3.1(2), p. 149.
S-local Mellin evaluation at a regular character intertwines inverse left translation
with multiplication by that character on the class of the translating S-idele.
These evaluations determine the meromorphic identity on every component. -/
theorem sLocalIdelicMellin_prev_unitTranslate (g : (SAdeleRing F S)ˣ) (f : ℬₛ)
    (c : {c : Xₛ // 0 ≤ sLocalIdelicOrderBound c}) :
    (sLocalIdelicMellin_prev (F := F) (S := S) (schwartzBruhatUnitTranslate g f)).val c =
      c.val (QuotientGroup.mk g) * (sLocalIdelicMellin_prev (F := F) (S := S) f).val c := by
  change sLocalIdelicZFunction (schwartzBruhatUnitTranslate g f) c.val =
    c.val (QuotientGroup.mk g) * sLocalIdelicZFunction f c.val
  obtain ⟨χ, s, hs⟩ := exists_sLocalNormTwist c.val
  rw [← hs]
  let q := (QuotientGroup.mk g : Jₛ)
  let L := fun z ↦ unitaryₛ(χ) z q
  let Z := fun z ↦ sLocalIdelicZFunction f (unitaryₛ(χ) z)
  have hL (z : ℂ) : AnalyticAt ℂ L z := normTwist_eval_analytic mₛ (isProperMap_sIdeleQuotientNorm F S).continuous _ q z
  have hn (z : ℂ) : L z ≠ 0 := ((Group.isUnit q).map (unitaryₛ(χ) z)).ne_zero
  refine congrFun (eq_of_agree_rightHalf (sLocalIdelicZFunction_meromorphic _ χ)
    (V := L * Z) (fun z hz ↦ (meromorphicNFAt_mul_iff_right (hL z) (hn z)).mpr
      (sLocalIdelicZFunction_meromorphic f χ hz)) 0 fun z hz ↦ ?_) s
  have hr : ∃ (ψ : PontryaginDual Jₛ) (t : ℂ), 0 < t.re ∧ unitaryₛ(χ) z = unitaryₛ(ψ) t :=
    ⟨χ, z, hz, rfl⟩
  simp only [L, Z, Pi.mul_apply, sLocalIdelicZFunction_eq_integral _ hr]
  have := sIdeleGroup_borelSpace (F := F) (S := S)
  have := sMultiplicativeTamagawaMeasure_isHaarMeasure (F := F) (S := S)
  exact integral_translate_character (sMultiplicativeTamagawaMeasure F S)
    (fun x ↦ f (Multiplicative.ofAdd x.val))
    ((unitaryₛ(χ) z).toMonoidHom.comp (QuotientGroup.mk' _)) g

/-- Paper: Lemma 4.1.3.1(2), p. 149.
Translation multiplies the S-local meromorphic class by evaluation at the translating idele. -/
theorem sLocalIdelicMellin_unitTranslate (g : (SAdeleRing F S)ˣ) (f : ℬₛ) :
    (sLocalIdelicMellin (schwartzBruhatUnitTranslate g f)).val =
      Filter.Germ.ofFun (fun c : Xₛ ↦ c (QuotientGroup.mk g)) *
        (sLocalIdelicMellin f).val := by
  rw [sLocalIdelicMellin_apply, sLocalIdelicMellin_apply, ← Filter.Germ.coe_mul]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.mem_of_superset (sLocalIdelicOrderBound_regular_codiscrete (F := F) (S := S))
    (fun c hc ↦ sLocalIdelicMellin_prev_unitTranslate g f ⟨c, hc⟩)

section WeightedTheta

local instance instGlobalClassT2Sec1 : T2Space C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1

local instance instGlobalClassLocallyCompactSec1 : LocallyCompactSpace C𝔽 :=
  (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1

open Bornology Filter Set
open scoped ContDiff ENNReal

section

variable {A G : Type*} [CommGroup A] [TopologicalSpace A]
variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

local notation "GoodCompact" => {k : Subgroup G // IsCompact (k : Set G) ∧
  IsCompactlyGeneratedGroup (lcaAnnihilator k)}

private theorem decayStage_eval_continuous (m : G →ₜ* ℝ≥0ˣ) (I : Set ℝ) (a : I)
    (k : GoodCompact) (x : G ⧸ k.val) :
    Continuous (fun f : ModulatedExponentialDecayStage m I k ↦ f.val x) := by
  let n := quotientModulation m k.val k.property.1
  let L : ModulatedExponentialDecayStage m I k →ₗ[ℂ] SchwartzBruhat (G ⧸ k.val) :=
    modulatedExponentialDecayTwist n I a
  have hL : Continuous (L : ModulatedExponentialDecayStage m I k → SchwartzBruhat (G ⧸ k.val)) :=
    (PolynormableSpace.withSeminorms ℂ (SchwartzBruhat (G ⧸ k.val))).continuous_of_continuous_comp
      L fun p ↦ (ModulatedExponentialDecayStage.withSeminorms m I k).continuous_seminorm (a, p)
  let w : ℂ := (((n x).val : ℝ) ^ (a : ℝ) : ℝ)
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)) _).ne'
  refine ((continuous_schwartzBruhat_eval x).comp hL).const_mul w⁻¹ |>.congr fun f ↦ ?_
  change w⁻¹ * (w * f.val x) = f.val x
  rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- Continuous point evaluations on a Schwartz–Bruhat stage give a continuous map
into the countable inductive limit of Fréchet decay stages. -/
private theorem continuous_decay_of_continuous_eval
    (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hms : Surjective m)
    (I : Set ℝ) (hint : Set.OrdConnected I) (hne : I.Nonempty)
    (L : SchwartzBruhat A →ₗ[ℂ] ModulatedExponentialDecay m I)
    (heval : ∀ g : G, Continuous (fun f ↦ (L f).val g)) :
    Continuous L := by
  obtain ⟨k, hk, -, -, hcover, -⟩ := modulatedExponentialDecay_stageLimit m I hm hms hint hne
  let a : I := ⟨hne.choose, hne.choose_spec⟩
  let E := modulatedExponentialDecaySubmodule m I
  let i (n : ℕ) : ModulatedExponentialDecayStage m I (k n) →L[ℂ] E :=
    ⟨modulatedExponentialDecayStageInclusion m I (k n),
      (continuous_pi fun g : G ↦
        decayStage_eval_continuous m I a (k n) (g : G ⧸ (k n).val)).subtype_mk _⟩
  have hi (n : ℕ) : Injective (i n) :=
    (modulatedExponentialDecayStageInclusion_range m I (k n)).1
  have hmono (n : ℕ) : range (i n) ⊆ range (i (n+1)) := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨j, hj⟩ := modulatedExponentialDecayStage_transition m I hm hms hint hne
      (k n) (k (n+1)) (hk (Nat.le_succ n))
    exact ⟨j f, Subtype.ext (funext (hj.2 f))⟩
  have htarget : WithSeminorms (E := ModulatedExponentialDecay m I)
      (Subtype.val : {p : Seminorm ℂ E // ∀ k' : GoodCompact,
        Continuous (p ∘ modulatedExponentialDecayStageInclusion m I k')} → _) :=
    withGeneratingSeminorms_spec _ _
  apply htarget.continuous_of_continuous_comp L
  intro p
  refine (schwartzBruhat_stageWithSeminorms A).continuous_seminorm ⟨p.val.comp L, ?_⟩
  intro b e
  let T : SchwartzBruhatStage e →L[ℂ] E :=
    ⟨L.comp (schwartzBruhatStageInclusion b e), (continuous_pi fun g ↦ (heval g).comp (continuous_schwartzBruhatStageInclusion b e)).subtype_mk _⟩
  obtain ⟨n, U, hU⟩ := frechet_factorization
    (fun n ↦ modulatedExponentialDecayStage_frechet m hm hms I hint hne (k n)) i hi hmono hcover
    elementarySchwartz_isFrechet T
  exact ((p.property (k n)).comp U.continuous).congr
    (fun f ↦ congrArg p.val (DFunLike.congr_fun hU f))

end

section

variable {X : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]

private theorem openSubgroup_extend_real (J : Subgroup X) (hJ : IsOpen (J : Set X))
    (g : J →ₜ* Multiplicative ℝ) : ∃ f : X →ₜ* Multiplicative ℝ, ∀ x : J, f x.val = g x := by
  let i : Additive J →+ Additive X := MonoidHom.toAdditive J.subtype
  let l : Additive J →+ ℝ := MonoidHom.toAdditive g.toMonoidHom
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom i Subtype.val_injective l
  let f : X →* Multiplicative ℝ := AddMonoidHom.toMultiplicative v
  have he (x : J) : f x.val = g x := DFunLike.congr_fun hv (Additive.ofMul x)
  refine ⟨⟨f, continuous_of_continuousAt_one f ?_⟩, he⟩
  have hc : ContinuousAt (f ∘ Subtype.val : J → Multiplicative ℝ) 1 :=
    by rw [show (f ∘ Subtype.val : J → _) = g from funext he]; exact g.continuous.continuousAt
  exact hJ.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hc

variable [T2Space X] [LocallyCompactSpace X]

private theorem quotient_t2_of_compact (K : Subgroup X) (hk : IsCompact (K : Set X)) : T2Space (X ⧸ K) :=
  IsTopologicalGroup.t2Space_iff_one_closed.mpr <| by
    rw [← (QuotientGroup.isQuotientMap_mk K).isCoinducing.isClosed_preimage]
    convert hk.isClosed using 1
    simpa only [QuotientGroup.mk_one] using QuotientGroup.preimage_mk_one K

/-- Duality identifies a direction on the quotient with a real homomorphism on the open
annihilator, which extends to the whole dual group. -/
private theorem oneParameterMap_quotient_surjective (K : Subgroup X) (hk : IsCompact (K : Set X)) :
    ∀ a : LCATopologicalLie (X ⧸ K), ∃ b : LCATopologicalLie X,
      (⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩ : X →ₜ* X ⧸ K).comp b = a := by
  have : T2Space (X ⧸ K) := quotient_t2_of_compact K hk
  let q : X →ₜ* X ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  obtain ⟨Z, hZ⟩ := lcaQuotientDual_equiv_annihilator K hk.isClosed
  obtain ⟨ea, hea⟩ := lcaTopologicalLie_dual_prev (G := X)
  obtain ⟨eb, heb⟩ := lcaTopologicalLie_dual_prev (G := X ⧸ K)
  let e := exists_realPontryaginDualEquiv.choose
  intro a
  let g := (e.symm : PontryaginDual (Multiplicative ℝ) →ₜ* Multiplicative ℝ).comp
    ((eb a).comp (Z.symm : lcaAnnihilator K →ₜ* _))
  obtain ⟨f, hf⟩ := openSubgroup_extend_real (lcaAnnihilator K) (isOpen_lcaAnnihilator K hk) g
  let u := (e : Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ)).comp f
  let b := ea.symm u
  have hb : PontryaginDual.map b = u := (hea _).symm.trans (ea.apply_symm_apply u)
  refine ⟨b, ?_⟩
  change q.comp b = a
  apply eb.injective
  rw [heb]
  apply ContinuousMonoidHom.ext
  intro χ
  apply PontryaginDual.ext
  intro t
  have he : PontryaginDual.map q χ = (Z χ).val :=
    PontryaginDual.ext fun x ↦ (hZ χ x).symm
  change χ (q (b t)) = eb a χ t
  calc χ (q (b t)) = PontryaginDual.map b (PontryaginDual.map q χ) t := rfl
    _ = e (f (Z χ).val) t := by rw [hb, he]; rfl
    _ = eb a χ t := by
      rw [hf]
      change e (e.symm (eb a (Z.symm (Z χ)))) t = _
      rw [e.apply_symm_apply, Z.symm_apply_apply]

end

section

variable {G H : Type*} [CommGroup G] [CommGroup H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

private def topSubgroupEquiv (H : Type*) [CommGroup H] [TopologicalSpace H] : (⊤ : Subgroup H) ≃ₜ* H :=
  { Subgroup.topEquiv with
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }

private def quotientCongr (K : Subgroup H) (N : Subgroup G) (e : H ≃ₜ* G) (he : K.map e.toMulEquiv = N) :
    H ⧸ K ≃ₜ* G ⧸ N :=
  let φ := QuotientGroup.congr K N e.toMulEquiv he
  { φ with
    continuous_toFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp e.continuous)
    continuous_invFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp e.symm.continuous) }

variable [T2Space H] [LocallyCompactSpace H]

private def topWithKernel (hc : IsCompactlyGeneratedGroup H) (K : Subgroup H) (hg : IsBruhatGoodSubgroup K) :
    BruhatStructuralPair H := ⟨(⊤, OrderDual.toDual K), isOpen_univ,
    isCompactlyGeneratedGroup_of_continuousMulEquiv (topSubgroupEquiv H).symm hc, hg, le_top⟩

private def topQuotEquiv (hc : IsCompactlyGeneratedGroup H) (K : Subgroup H) (hg : IsBruhatGoodSubgroup K) :
    (topWithKernel hc K hg).quotient ≃ₜ* H ⧸ K :=
  quotientCongr _ K (topSubgroupEquiv H) (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩)

private theorem stageRealization_of_mem (a : BruhatStructuralPair H) (e : ElementaryLCAPresentation a.quotient)
    (f : SchwartzBruhatStage e) (x : H) (hx : x ∈ a.val.1) :
    schwartzBruhatStageRealization a e f x = f (e.equiv (QuotientGroup.mk (⟨x, hx⟩ : a.val.1))).toAdd :=
  (schwartzBruhatStageRealization_apply a e f x).trans (dite_eq_left hx)

end

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem compact_killed_by_real (K : Subgroup G) (hK : IsCompact (K : Set G))
    (l : G →ₜ* Multiplicative ℝ) : K ≤ l.toMonoidHom.ker := by
  have hc : Continuous (fun g : G ↦ (l g).toAdd) := continuous_toAdd.comp l.continuous
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hK.image hc).isBounded
  intro x hx
  by_contra h
  have hp : 0 < |(l x).toAdd| := abs_pos.mpr (show (l x).toAdd ≠ 0 from h)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |(l x).toAdd|)
  have hh := hC _ (mem_image_of_mem _ (K.pow_mem hx k))
  change ‖(l (x ^ k)).toAdd‖ ≤ C at hh
  rw [map_pow, toAdd_pow, nsmul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hh
  exact ((div_lt_iff₀ hp).mp hk).not_ge hh

private theorem realHom_factors (l : G →ₜ* Multiplicative ℝ) (r : LCATopologicalLie G)
    (hr : RightInverse r l) (hk : IsCompact (l.toMonoidHom.ker : Set G))
    (u : G →ₜ* Multiplicative ℝ) : ∃ c : ℝ, ∀ x, (u x).toAdd = c * (l x).toAdd := by
  refine ⟨(u (r (Multiplicative.ofAdd 1))).toAdd, fun x ↦ ?_⟩
  have hx : x / r (l x) ∈ l.toMonoidHom.ker := by simp [MonoidHom.mem_ker, hr (l x)]
  have he : u (x / r (l x)) = 1 := compact_killed_by_real _ hk u hx
  rw [map_div, div_eq_one] at he
  exact (congrArg Multiplicative.toAdd he).trans ((lcaTopologicalLie_real (u.comp r) (l x).toAdd).trans (mul_comm ..))

end

private def logNormHom {X : Type*} [CommGroup X] [TopologicalSpace X]
    (n : X →* ℝ≥0ˣ) (hn : Continuous n) : X →ₜ* Multiplicative ℝ :=
  (positiveRealLogEquiv : ℝ≥0ˣ →ₜ* Multiplicative ℝ).comp ⟨n, hn⟩

private theorem logNorm_compact_kernel {X : Type*} [CommGroup X] [TopologicalSpace X]
    (n : X →* ℝ≥0ˣ) (hn : Continuous n) (hk : IsCompact (n.ker : Set X)) :
    IsCompact ((logNormHom n hn).toMonoidHom.ker : Set X) := by
  have he : (logNormHom n hn).toMonoidHom.ker = n.ker := by
    ext x
    change positiveRealLogEquiv (n x) = 1 ↔ n x = 1
    exact ⟨fun h ↦ positiveRealLogEquiv.injective (h.trans positiveRealLogEquiv.map_one.symm),
      fun h ↦ (congrArg positiveRealLogEquiv h).trans positiveRealLogEquiv.map_one⟩
  exact he ▸ hk

open Topology in
open scoped ContDiff in
/-- On an elementary quotient, descend just those family members which are constant on the
fibres. Differentiating the invariance identity keeps every derivative in this subfamily.
The same derivative index works across all discrete fibres of the elementary cover. -/
private theorem theta_elementary_family {X I : Type*} [CommGroup X] [TopologicalSpace X]
    {m n r : ℕ} {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (p : X →ₜ* Multiplicative (ElementaryLieGroup m n r B)) (hp : IsQuotientMap p)
    (Φ : I → X → ℂ) (hc : ∀ i, Continuous (Φ i))
    (hdir : ∀ v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      ∃ u : Multiplicative ℝ →ₜ* X,
        (∀ t : ℝ, p (u (Multiplicative.ofAdd t)) = Multiplicative.ofAdd (elementaryCover (t • v) 0 0)) ∧
        ∀ i, ∃ j, ∀ g, HasDerivAt (fun t : ℝ ↦ Φ i (u (Multiplicative.ofAdd t) * g)) (Φ j g) 0)
    (hb : ∀ (i : I) (α : Fin m → ℕ) (δ : Fin r → ℕ), ∃ C : ℝ, ∀ g : X,
      ‖((∏ k, (((p g).toAdd.1 k : ℝ) : ℂ) ^ α k) * (∏ k, (((p g).toAdd.2.2.1 k : ℤ) : ℂ) ^ δ k)) * Φ i g‖ ≤ C)
    (i₀ : I) (hi₀ : ∀ x y, p x = p y → Φ i₀ x = Φ i₀ y) :
    ∃ s : elementarySchwartzSubmodule m n r B, ∀ g : X, s.val (p g).toAdd = Φ i₀ g := by
  classical
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := {i : I // ∀ x y, p x = p y → Φ i x = Φ i y}
  let s (i : J) (z : ElementaryLieGroup m n r B) := Φ i.val (hp.surjective (Multiplicative.ofAdd z)).choose
  have hs (i : J) (g : X) : s i (p g).toAdd = Φ i.val g := i.property _ _ (hp.surjective (p g)).choose_spec
  have hcs (i : J) : Continuous (s i) := by
    change Continuous (fun z : Multiplicative (ElementaryLieGroup m n r B) ↦ s i z.toAdd)
    apply hp.continuous_iff.mpr
    rw [show (fun z : Multiplicative (ElementaryLieGroup m n r B) ↦ s i z.toAdd) ∘ p = Φ i.val from funext (hs i)]
    exact hc i.val
  let φ (i : J) (b : (Fin r → ℤ) × B) (x : E) := s i (elementaryCover x b.1 b.2)
  have hφ (i : J) (b : (Fin r → ℤ) × B) : Continuous (φ i b) := by
    apply (hcs i).comp
    exact continuous_fst.prodMk ((continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)).prodMk continuous_const)
  have hd (v : E) (i : J) : ∃ j : J, ∀ b x,
      HasDerivAt (fun t : ℝ ↦ φ i b (x + t • v)) (φ j b x) 0 := by
    obtain ⟨u, hu, h⟩ := hdir v
    obtain ⟨j, hj⟩ := h i.val
    have hInv : ∀ x y, p x = p y → Φ j x = Φ j y := by
      intro x y he
      have hxy : (fun t : ℝ ↦ Φ i.val (u (Multiplicative.ofAdd t) * x)) = fun t : ℝ ↦ Φ i.val (u (Multiplicative.ofAdd t) * y) :=
        funext fun t ↦ i.property _ _ (by rw [map_mul, map_mul, he])
      exact (hxy ▸ hj x).unique (hj y)
    let d : J := ⟨j, hInv⟩
    refine ⟨d, fun b x ↦ ?_⟩
    obtain ⟨z, hz⟩ := hp.surjective (Multiplicative.ofAdd (elementaryCover x b.1 b.2))
    have heq (t : ℝ) : p (u (Multiplicative.ofAdd t) * z) = Multiplicative.ofAdd (elementaryCover (x + t • v) b.1 b.2) := by
      rw [map_mul, hu, hz]
      change elementaryCover (t • v) 0 0 + elementaryCover x b.1 b.2 = _
      have hcov := map_add (elementaryCoverZeroHom (r := r) (F := B)) (t • v) x
      rw [add_comm x]
      exact Prod.ext rfl (Prod.ext (congrArg (fun w : ElementaryLieGroup m n r B ↦ w.2.1) hcov).symm (zero_add _))
    have hfun (t : ℝ) : φ i b (x + t • v) = Φ i.val (u (Multiplicative.ofAdd t) * z) :=
      (congrArg (fun w : Multiplicative (ElementaryLieGroup m n r B) ↦ s i w.toAdd) (heq t).symm).trans (hs i _)
    have hval : φ d b x = Φ j z :=
      (congrArg (fun w : Multiplicative (ElementaryLieGroup m n r B) ↦ s d w.toAdd) hz.symm).trans (hs d _)
    simpa only [hfun, hval] using hj z
  choose D hD using hd
  obtain ⟨hsm, hder⟩ := contDiff_family_of_hasDerivAt_lines φ D hφ (fun i b x v ↦ hD v i b x)
  let i' : J := ⟨i₀, hi₀⟩
  refine ⟨⟨s i', fun a b ↦ hsm i' (a, b), fun idx ↦ ?_⟩, hs i'⟩
  let directions : List E := (List.ofFn (fun k : Fin m ↦ List.replicate (idx.2.1 k) (EuclideanSpace.single k 1, 0))).flatten ++
    (List.ofFn (fun k : Fin n ↦ List.replicate (idx.2.2.1 k) (0, EuclideanSpace.single k 1))).flatten
  obtain ⟨j, hj⟩ := hder directions.length directions.get i'
  obtain ⟨C, hC⟩ := hb j.val idx.1 idx.2.2.2
  refine lt_of_le_of_lt (iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
  obtain ⟨g, hg⟩ := hp.surjective (Multiplicative.ofAdd (elementaryCover x a b))
  have he : elementaryPartial (s i') idx.2.1 idx.2.2.1 x a b = s j (elementaryCover x a b) := hj (a, b) x
  have hv := hC g
  rw [← hs j g, hg] at hv
  rw [he]
  exact (show (‖_‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖_‖ from (ENNReal.ofReal_eq_coe_nnreal _).symm).trans_le (ENNReal.ofReal_le_ofReal hv)

/-- Each real or integer coordinate on the quotient is a real homomorphism. When they factor
through one logarithmic coordinate, its moment bounds control every coordinate monomial. -/
private theorem theta_coordinate_weights {X I : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    {m n r : ℕ} {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (p : X →ₜ* Multiplicative (ElementaryLieGroup m n r B))
    (l : X →ₜ* Multiplicative ℝ)
    (hfac : ∀ u : X →ₜ* Multiplicative ℝ, ∃ c : ℝ, ∀ x, (u x).toAdd = c * (l x).toAdd)
    (Φ : I → X → ℂ) (hb : ∀ i (k : ℕ), ∃ C : ℝ, ∀ x, |(l x).toAdd| ^ k * ‖Φ i x‖ ≤ C)
    (i : I) (α : Fin m → ℕ) (δ : Fin r → ℕ) : ∃ C : ℝ, ∀ g : X,
      ‖((∏ k, (((p g).toAdd.1 k : ℝ) : ℂ) ^ α k) * (∏ k, (((p g).toAdd.2.2.1 k : ℤ) : ℂ) ^ δ k)) * Φ i g‖ ≤ C := by
  classical
  have hc := continuous_toAdd.comp p.continuous
  let u (k : Fin m) : X →ₜ* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((p x).toAdd.1 k)
      continuous_toFun := (PiLp.continuous_apply 2 _ k).comp hc.fst
      map_one' := by rw [map_one]; rfl
      map_mul' x y := by rw [map_mul]; rfl }
  let v (k : Fin r) : X →ₜ* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (((p x).toAdd.2.2.1 k : ℤ) : ℝ)
      continuous_toFun := (continuous_of_discreteTopology (f := ((↑) : ℤ → ℝ))).comp ((continuous_apply k).comp hc.snd.snd.fst)
      map_one' := by rw [map_one]; exact (Int.cast_zero : ((0 : ℤ) : ℝ) = 0)
      map_mul' x y := by rw [map_mul]; exact (Int.cast_add ((p x).toAdd.2.2.1 k) ((p y).toAdd.2.2.1 k) (R := ℝ)) }
  choose c hcr using fun k ↦ hfac (u k)
  choose d hcd using fun k ↦ hfac (v k)
  let A := (∏ k, (c k : ℂ) ^ α k) * (∏ k, (d k : ℂ) ^ δ k)
  obtain ⟨C, hC⟩ := hb i ((∑ k, α k) + (∑ k, δ k))
  refine ⟨‖A‖*C, fun g ↦ ?_⟩
  have h₁ (k) : (((p g).toAdd.1 k : ℝ) : ℂ) = (c k : ℂ) * ((l g).toAdd : ℂ) := by exact_mod_cast hcr k g
  have h₂ (k) : (((p g).toAdd.2.2.1 k : ℤ) : ℂ) = (d k : ℂ) * ((l g).toAdd : ℂ) := by
    have he := congrArg Complex.ofReal (hcd k g)
    change (((((p g).toAdd.2.2.1 k : ℤ) : ℝ)) : ℂ) = ↑(d k * (l g).toAdd) at he
    exact_mod_cast he
  have he : ((∏ k, (((p g).toAdd.1 k : ℝ) : ℂ) ^ α k) * (∏ k, (((p g).toAdd.2.2.1 k : ℤ) : ℂ) ^ δ k)) =
      A * ((l g).toAdd : ℂ) ^ ((∑ k, α k) + (∑ k, δ k)) := by
    simp only [h₁, h₂, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, A]
    ring
  rw [he, mul_assoc, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact hC g

private theorem theta_continuous_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const

private def theta_cover_line {m n r : ℕ} {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Multiplicative ℝ →ₜ* Multiplicative (ElementaryLieGroup m n r B) :=
  let E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let c := elementaryCoverZeroHom (m := m) (n := n) (r := r) (F := B)
  ⟨(c.comp (LinearMap.toSpanSingleton ℝ E v).toAddMonoidHom).toMultiplicative,
   show Continuous (fun t : ℝ ↦ c (t • v)) from elementaryCoverZeroHom_continuous_isOpenMap.1.comp
     (theta_continuous_line v)⟩

open Topology in
/-- Realize a kernel-invariant function on a single elementary stage of a group split over
the positive reals. Compactness of the norm kernel controls the polynomial weights, and
one - parameter subgroups lift through the compact structural kernel. -/
private theorem theta_on_split_group {X I : Type*} [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] (n : X →* ℝ≥0ˣ) (hn : Continuous n)
    (τ : ℝ≥0ˣ →ₜ* X) (hτ : RightInverse τ n) (hp : IsProperMap n)
    (K : Subgroup X) (hK : IsCompact (K : Set X)) (hgood : IsBruhatGoodSubgroup K)
    (Φ : I → X → ℂ) (hΦ : ∀ i, Continuous (Φ i))
    (hbound : ∀ i (k : ℕ), ∃ C : ℝ, ∀ g, |(logNormHom n hn g).toAdd| ^ k * ‖Φ i g‖ ≤ C)
    (hder : ∀ u : LCATopologicalLie X, ∀ i, ∃ j, ∀ g,
      HasDerivAt (fun t : ℝ ↦ Φ i (u (Multiplicative.ofAdd t) * g)) (Φ j g) 0)
    (i₀ : I) (hinv : ∀ k : K, ∀ g, Φ i₀ (k.val * g) = Φ i₀ g) :
    Φ i₀ ∈ schwartzBruhatSubmodule X := by
  classical
  have hk : IsCompact (n.ker : Set X) := hp.isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ)))
  have hgen := compactlyGenerated_of_surjective_modulation (⟨n, hn⟩ : X →ₜ* ℝ≥0ˣ)
    ⟨hp, by obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ); exact ⟨τ t, (hτ t).trans_ne ht⟩⟩
    hτ.surjective
  let a := topWithKernel (H := X) hgen K hgood
  let e := Classical.choice a.elementary
  let A := topQuotEquiv (H := X) hgen K hgood
  let Z := ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor
  let E := EuclideanSpace ℝ (Fin e.realDim) × EuclideanSpace ℝ (Fin e.torusDim)
  let q : X →ₜ* X ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  let B : X ⧸ K ≃ₜ* Multiplicative Z := A.symm.trans e.equiv
  let p := (B : X ⧸ K →ₜ* Multiplicative Z).comp q
  have hp : IsQuotientMap p := B.toHomeomorph.isQuotientMap.comp (QuotientGroup.isQuotientMap_mk K)
  have hdir (v : E) : ∃ u : Multiplicative ℝ →ₜ* X,
      (∀ t : ℝ, p (u (Multiplicative.ofAdd t)) = Multiplicative.ofAdd (elementaryCover (t • v) 0 0)) ∧
      ∀ i, ∃ j, ∀ g, HasDerivAt (fun t : ℝ ↦ Φ i (u (Multiplicative.ofAdd t) * g)) (Φ j g) 0 := by
    let L : Multiplicative ℝ →ₜ* Multiplicative Z := theta_cover_line v
    let d := (B.symm : Multiplicative Z →ₜ* X ⧸ K).comp L
    obtain ⟨u, hu⟩ := oneParameterMap_quotient_surjective (X := X) K hK d
    refine ⟨u, fun t ↦ ?_, fun i ↦ ?_⟩
    · have hq : q (u (Multiplicative.ofAdd t)) = B.symm (L t) :=
        DFunLike.congr_fun hu (Multiplicative.ofAdd t)
      change B (q _) = _
      rw [hq, B.apply_symm_apply]
      rfl
    · exact hder u i
  let r := τ.comp (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  have hr : RightInverse r (logNormHom n hn) := fun t ↦ (congrArg positiveRealLogEquiv (hτ (positiveRealLogEquiv.symm t))).trans (positiveRealLogEquiv.apply_symm_apply t)
  have hfac := realHom_factors (G := X) (logNormHom n hn) r hr (logNorm_compact_kernel (X := X) n hn hk)
  have hb := theta_coordinate_weights p (logNormHom n hn) hfac Φ hbound
  have hInv (x y : X) (he : p x = p y) : Φ i₀ x = Φ i₀ y := by
    have hxy : x / y ∈ K := QuotientGroup.eq_iff_div_mem.mp (show q x = q y from B.injective he)
    simpa only [div_mul_cancel] using hinv ⟨x / y, hxy⟩ y
  obtain ⟨s, hs⟩ := theta_elementary_family p hp Φ hΦ hdir hb i₀ hInv
  apply Submodule.mem_iSup_of_mem a
  apply Submodule.mem_iSup_of_mem e
  refine ⟨s, funext fun x ↦ ?_⟩
  let z : a.val.1 := ⟨x, Subgroup.mem_top _⟩
  have hz : A (QuotientGroup.mk z) = q x := rfl
  have he : p x = e.equiv (QuotientGroup.mk z) := by
    change e.equiv (A.symm (q x)) = _
    rw [← hz, A.symm_apply_apply]
  exact (stageRealization_of_mem a e s x (Subgroup.mem_top _)).trans ((congrArg (fun t : Multiplicative Z ↦ s.val t.toAdd) he.symm).trans (hs x))

section

variable {D G : Type*} [AddCommGroup D] [Module ℂ D]
variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem hasDerivAt_exp_affine_mul {v : ℝ → ℂ} {d : ℂ} (hv : HasDerivAt v d 0) (c b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.exp (c * t + b) : ℂ) * v t) (↑(Real.exp b) * ((c : ℂ) * v 0 + d)) 0 := by
  have hw : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t + b)) (Real.exp b * c) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul c).add_const b).exp
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hw).mul hv
  convert h using 1
  · rfl
  change ↑(Real.exp b) * ((c : ℂ) * v 0 + d) = (↑(Real.exp b * c) : ℂ) * v 0 + ↑(Real.exp (c * 0 + b)) * d
  rw [mul_zero, zero_add, Complex.ofReal_mul]
  ring

private theorem weightedTheta_derivative (m : G →ₜ* ℝ≥0ˣ)
    (θ : D →ₗ[ℂ] C(G, ℂ)) (a : ℝ) (u : LCATopologicalLie G) (f d : D)
    (hd : ∀ g, HasDerivAt (fun t : ℝ ↦ θ f (u (Multiplicative.ofAdd t) * g)) (θ d g) 0) :
    ∃ j : D, ∀ g,
      HasDerivAt (fun t : ℝ ↦
        (Real.exp (a * (logNormHom m.toMonoidHom m.continuous (u (Multiplicative.ofAdd t) * g)).toAdd) : ℂ) *
          θ f (u (Multiplicative.ofAdd t) * g))
        ((Real.exp (a * (logNormHom m.toMonoidHom m.continuous g).toAdd) : ℂ) * θ j g) 0 := by
  let l := logNormHom m.toMonoidHom m.continuous
  let c := a * (l (u (Multiplicative.ofAdd 1))).toAdd
  refine ⟨(c : ℂ) • f + d, fun g ↦ ?_⟩
  have heq (t : ℝ) : a * (l (u (Multiplicative.ofAdd t) * g)).toAdd =
      c * t + a * (l g).toAdd := by
    rw [map_mul, toAdd_mul]
    change a * (((l.comp u) (Multiplicative.ofAdd t)).toAdd + (l g).toAdd) = _
    rw [lcaTopologicalLie_real]
    dsimp [c]
    ring
  have hv : θ f (u (Multiplicative.ofAdd (0 : ℝ)) * g) = θ f g := by
    change θ f (u 1 * g) = θ f g
    rw [map_one, one_mul]
  change HasDerivAt (fun t : ℝ ↦
    (Real.exp (a * (l (u (Multiplicative.ofAdd t) * g)).toAdd) : ℂ) *
      θ f (u (Multiplicative.ofAdd t) * g)) _ 0
  simpa only [heq, hv, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul] using
    (hasDerivAt_exp_affine_mul (hd g) c (a * (l g).toAdd))

end

private theorem log_moment_of_exp_bounds {G : Type*} (l : G → ℝ) (f : G → ℂ)
    {a δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∃ C, 0 ≤ C ∧ ∀ g, ‖(Real.exp ((a - δ) * l g) : ℂ) * f g‖ ≤ C)
    (h₂ : ∃ C, 0 ≤ C ∧ ∀ g, ‖(Real.exp ((a + δ) * l g) : ℂ) * f g‖ ≤ C)
    (k : ℕ) : ∃ C : ℝ, ∀ g, |l g| ^ k * ‖(Real.exp (a * l g) : ℂ) * f g‖ ≤ C := by
  obtain ⟨A, hA, h₁⟩ := h₁
  obtain ⟨B, hB, h₂⟩ := h₂
  let D := (k.factorial : ℝ) / δ ^ k
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * max A B, fun g ↦ ?_⟩
  have hval : |l g| ^ k ≤ D * Real.exp (δ * |l g|) := by
    have he := Real.pow_div_factorial_le_exp (δ * |l g|)
      (mul_nonneg hδ.le (abs_nonneg _)) k
    rw [mul_pow, div_le_iff₀ (by positivity)] at he
    have hmul : |l g| ^ k * δ ^ k ≤ Real.exp (δ * |l g|) * (k.factorial : ℝ) :=
      (mul_comm _ _).le.trans he
    have hv := (le_div_iff₀ (pow_pos hδ k)).mpr hmul
    exact hv.trans_eq (by dsimp [D]; ring)
  have hbound : ‖(Real.exp ((a * l g) + δ * |l g|) : ℂ) * f g‖ ≤ max A B := by
    rcases le_or_gt 0 (l g) with hg | hg
    · rw [abs_of_nonneg hg, ← add_mul]
      exact (h₂ g).trans (le_max_right _ _)
    · rw [abs_of_neg hg, mul_neg, ← sub_eq_add_neg, ← sub_mul]
      exact (h₁ g).trans (le_max_left _ _)
  calc
    _ ≤ (D * Real.exp (δ * |l g|)) * ‖(Real.exp (a * l g) : ℂ) * f g‖ :=
      mul_le_mul_of_nonneg_right hval (norm_nonneg _)
    _ = D * ‖(Real.exp ((a * l g) + δ * |l g|) : ℂ) * f g‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hD

section

variable {A G : Type*} [CommGroup A] [TopologicalSpace A]
variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Nearby admissible weights control logarithmic moments. The directional
derivative identities then give Schwartz membership on an elementary quotient. -/
private theorem weightedTheta_of_estimates (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    (I : Set ℝ) (hopen : IsOpen I) (hint : OrdConnected I) (hne : I.Nonempty)
    (θ : SchwartzBruhat A →ₗ[ℂ] C(G, ℂ))
    (heval : ∀ g, Continuous (fun f ↦ θ f g))
    (hb : ∀ a ∈ I, ∀ f, ∃ C, 0 ≤ C ∧
      ∀ g, ‖((((m g).val : ℝ) ^ a : ℝ) : ℂ) * θ f g‖ ≤ C)
    (hfixed : ∀ f, ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsBruhatGoodSubgroup K ∧
      ∀ k : K, ∀ g, θ f (k.val * g) = θ f g)
    (hder : ∀ u : LCATopologicalLie G, ∀ f, ∃ d, ∀ g,
      HasDerivAt (fun t : ℝ ↦ θ f (u (Multiplicative.ofAdd t) * g)) (θ d g) 0) :
    ∃ T : SchwartzBruhat A →L[ℂ] ModulatedExponentialDecay m I, ∀ f g, (T f).val g = θ f g := by
  let l := logNormHom m.toMonoidHom m.continuous
  let Φ (a : ℝ) (f : SchwartzBruhat A) (g : G) := (Real.exp (a * (l g).toAdd) : ℂ) * θ f g
  have hΦ (a : ℝ) (f : SchwartzBruhat A) : Continuous (Φ a f) :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_toAdd.comp l.continuous)).rexp)).mul (θ f).continuous
  have hw (a : ℝ) (g : G) :
      Real.exp (a * (l g).toAdd) = ((m g).val : ℝ) ^ a := by
    change Real.exp (a * (positiveRealLogEquiv (m g)).toAdd) = _
    rw [positiveRealLogEquiv_apply, mul_comm, Real.rpow_def_of_pos
      (NNReal.coe_pos.mpr (Units.zero_lt (m g)))]
  have hbound (a : ℝ) (ha : a ∈ I) (f : SchwartzBruhat A) (N : ℕ) :
      ∃ C : ℝ, ∀ g, |(l g).toAdd| ^ N * ‖Φ a f g‖ ≤ C := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a ha
    let δ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδε : δ < ε := by dsimp [δ]; linarith
    have h₁ : a - δ ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a - δ - a = -δ by ring,
        abs_neg, abs_of_pos hδ]
      exact hδε)
    have h₂ : a + δ ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a + δ - a = δ by ring, abs_of_pos hδ]
      exact hδε)
    exact log_moment_of_exp_bounds (fun g ↦ (l g).toAdd) (θ f) hδ
      (by simpa only [hw] using hb (a - δ) h₁ f)
      (by simpa only [hw] using hb (a + δ) h₂ f) N
  have hdecay (f : SchwartzBruhat A) :
      (θ f : G → ℂ) ∈ modulatedExponentialDecaySubmodule m I := by
    apply (Submodule.mem_iInf _).mpr
    intro a
    apply Submodule.mem_comap.mpr
    obtain ⟨K, hK, hgood, hinv⟩ := hfixed f
    have hΦinv (k : K) (g : G) : Φ a f (k.val * g) = Φ a f g := by
      change (Real.exp ((a : ℝ) * (l (k.val * g)).toAdd) : ℂ) * θ f (k.val * g) = _
      have hm₁ : m k.val = 1 := compactSubgroup_le_modulation_ker m K hK k.property
      have hl : l k.val = 1 := by
        change positiveRealLogEquiv (m k.val) = 1
        rw [hm₁, map_one]
      rw [hinv, map_mul, hl, one_mul]
    have hmain := theta_on_split_group m.toMonoidHom m.continuous τ hτ hm.1 K hK hgood
      (Φ a) (hΦ a) (hbound a a.property) (fun u x ↦
        (hder u x).elim fun d hd ↦ weightedTheta_derivative m θ a u x d hd) f hΦinv
    exact (show modulationWeight m a (θ f : G → ℂ) = Φ a f from
      funext fun g ↦ congrArg (fun w : ℝ ↦ (w : ℂ) * θ f g) (hw a g).symm) ▸ hmain
  let L : SchwartzBruhat A →ₗ[ℂ] ModulatedExponentialDecay m I :=
    ((ContinuousMap.coeFnLinearMap ℂ).comp θ).codRestrict _ hdecay
  exact ⟨⟨L, continuous_decay_of_continuous_eval m hm hτ.surjective I hint hne L heval⟩,
    fun _ _ ↦ rfl⟩

end

private theorem oneParameterMap_surjective_of_covering
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (q : G →ₜ* H) (hq : IsCoveringMap q) :
    ∀ a : LCATopologicalLie H, ∃ b : LCATopologicalLie G, q.comp b = a := by
  intro a
  let f : C(ℝ, H) := ⟨fun t ↦ a (Multiplicative.ofAdd t), a.continuous⟩
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := hq.existsUnique_continuousMap_lifts f 0 1 ((map_one q).trans (map_one a).symm)
  have hv (t : ℝ) : q (g t) = a (Multiplicative.ofAdd t) := congrFun hg t
  have hmul (s t : ℝ) : g (s + t) = g s * g t := by
    let l (p : ℝ × ℝ) := g (p.1 + p.2)
    let r (p : ℝ × ℝ) := g p.1 * g p.2
    have h := hq.eq_of_comp_eq (g₁ := l) (g₂ := r) (g.continuous.comp (continuous_fst.add continuous_snd))
      ((g.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd))
      (funext fun p ↦ (hv _).trans ((map_mul a _ _).trans ((map_mul q _ _).trans (congrArg₂ (· * ·) (hv p.1) (hv p.2))).symm))
      (0, 0) (show g (0 + 0) = g 0 * g 0 by rw [zero_add, hg0, one_mul])
    exact congrFun h (s, t)
  let lift : LCATopologicalLie G :=
    { toFun t := g t.toAdd, map_one' := hg0, map_mul' s t := hmul s.toAdd t.toAdd, continuous_toFun := g.continuous }
  exact ⟨lift, ContinuousMonoidHom.ext fun t ↦ hv t.toAdd⟩

section

variable {F : Type*} [Field F] [NumberField F]

local notation "C[" F "]" => IdeleClassGroup (𝓞 F) F
local notation "𝕀[" F "]" => IdeleGroup (𝓞 F) F
local notation "classOf" => QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 F) F)
private def posExpEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ :=
  positiveRealLogEquiv.symm

/-- Every sufficiently small finite idele fixes an adelic test under dilation. -/
private theorem theta_finite_stabilizer (f : SchwartzBruhat (Multiplicative 𝔸[F])) :
    ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ x : 𝔸[F],
      f (Multiplicative.ofAdd (x.1, u.val * x.2)) = f (Multiplicative.ofAdd x) := by
  classical
  let V := IsDedekindDomain.HeightOneSpectrum (𝓞 F)
  have hunit : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v : V, u.val v ∈ v.adicCompletionIntegers F ∧ (u⁻¹).val v ∈ v.adicCompletionIntegers F := by
    have ho : IsOpen {z : 𝔸ᶠ[F] | ∀ v, z v ∈ v.adicCompletionIntegers F} :=
      RestrictedProduct.isOpen_forall_mem (fun v ↦ Valued.isOpen_valuationSubring _)
    have h₁ : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v : V, u.val v ∈ v.adicCompletionIntegers F :=
      (ho.preimage Units.continuous_val).mem_nhds (fun v ↦ (v.adicCompletionIntegers F).one_mem)
    have h₂ : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v : V, (u⁻¹).val v ∈ v.adicCompletionIntegers F :=
      (ho.preimage (Units.continuous_val.comp continuous_inv)).mem_nhds (by
        change ∀ v : V, (1 : 𝔸ᶠ[F]ˣ)⁻¹.val v ∈ v.adicCompletionIntegers F
        rw [inv_one]
        exact fun v ↦ (v.adicCompletionIntegers F).one_mem)
    filter_upwards [h₁, h₂] with u hu hv using fun v ↦ ⟨hu v, hv v⟩
  have hlocal (v : V) (S : Set (v.adicCompletion F)) (hS : IsCompact S) (hO : IsOpen S) :
      ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ x : v.adicCompletion F, u.val v * x ∈ S ↔ x ∈ S := by
    let U : Set (𝔸ᶠ[F]ˣ × v.adicCompletion F) := {p | p.1.val v * p.2 ∈ S ∧ p.1⁻¹.val v * p.2 ∈ S}
    have hp : Continuous (fun u : 𝔸ᶠ[F]ˣ ↦ u.val v) := (RestrictedProduct.continuous_eval v).comp Units.continuous_val
    have ho : IsOpen U := (hO.preimage ((hp.comp continuous_fst).mul continuous_snd)).inter
      (hO.preimage ((hp.comp continuous_fst.inv).mul continuous_snd))
    have hsub : ({1} : Set 𝔸ᶠ[F]ˣ) ×ˢ S ⊆ U := by
      rintro ⟨u, x⟩ ⟨hu, hx⟩
      obtain rfl : u = 1 := hu
      change (1 : v.adicCompletion F) * x ∈ S ∧ 1 * x ∈ S
      simpa using hx
    obtain ⟨W, T, hW, _, h1, hT, hWT⟩ := generalized_tube_lemma isCompact_singleton hS ho hsub
    filter_upwards [hW.mem_nhds (h1 (mem_singleton 1))] with u hu
    intro x
    have he (z) (hz : z ∈ S) := hWT (show (u, z) ∈ W ×ˢ T from ⟨hu, hT hz⟩)
    refine ⟨fun hz ↦ ?_, fun hz ↦ (he x hz).1⟩
    have hinv : u⁻¹.val v * u.val v = 1 := congrArg (fun t : 𝔸ᶠ[F] ↦ t v) u.inv_val
    simpa only [← mul_assoc, hinv, one_mul] using (he _ hz).2
  obtain ⟨r, c, φ, K, g, -, hg, rfl⟩ := adeleSchwartz_eq_sum_compactOpen_rectangles F f
  have hrect (i : Fin r) : ∀ᶠ u : 𝔸ᶠ[F]ˣ in 𝓝 1, ∀ v (z : v.adicCompletion F),
      u.val v * z ∈ K i v ↔ z ∈ K i v := by
    let A : Set V := {v | K i v ≠ (v.adicCompletionIntegers F : Set _)}
    have hA : A.Finite := (hg i).2.1
    have hK (v : V) : IsCompact (K i v) ∧ IsOpen (K i v) := by
      obtain ⟨a, H, hc, heq⟩ := (hg i).1 v
      rw [heq]
      exact ⟨(Homeomorph.subRight a).isCompact_preimage.mpr hc,
        H.isOpen.preimage (Homeomorph.subRight a).continuous⟩
    have happ := hA.eventually_all.mpr (fun v _ ↦ hlocal v (K i v) (hK v).1 (hK v).2)
    filter_upwards [happ, hunit] with u hu hu'
    intro v z
    by_cases hv : v ∈ A
    · exact hu _ hv z
    · have he : K i v = (v.adicCompletionIntegers F : Set _) := not_not.mp hv
      rw [he]
      have hinv : u⁻¹.val v * u.val v = 1 := congrArg (fun t : 𝔸ᶠ[F] ↦ t v) u.inv_val
      change u.val v * z ∈ (v.adicCompletionIntegers F).toSubring ↔ z ∈ (v.adicCompletionIntegers F).toSubring
      exact ⟨fun h ↦ by simpa only [← mul_assoc, hinv, one_mul] using
        (v.adicCompletionIntegers F).toSubring.mul_mem (hu' v).2 h, fun h ↦ (v.adicCompletionIntegers F).toSubring.mul_mem (hu' v).1 h⟩
  filter_upwards [eventually_all.mpr hrect] with u hu
  intro x
  let ev (y : Multiplicative 𝔸[F]) : SchwartzBruhat (Multiplicative 𝔸[F]) →ₗ[ℂ] ℂ :=
    (LinearMap.proj y).comp (schwartzBruhatSubmodule _).subtype
  change ev (Multiplicative.ofAdd (x.1, u.val * x.2)) (∑ i, c i • g i) =
    ev (Multiplicative.ofAdd x) (∑ i, c i • g i)
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (c i • ·)
  change g i (Multiplicative.ofAdd (x.1, u.val * x.2)) = g i (Multiplicative.ofAdd x)
  rw [(hg i).2.2 (x.1, u.val * x.2), (hg i).2.2 x]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  exact congrArg (fun p : Prop ↦ _ * (if p then (1 : ℂ) else 0)) (propext (forall_congr' fun v ↦ hu i v (x.2 v)))

open scoped Pointwise in
/-- Lift a sufficiently small compact structural kernel through a locally injective
open quotient. Its lifted points can all be chosen inside the prescribed neighborhood. -/
private theorem theta_small_kernel_lift {P X : Type*} [CommGroup P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] (q : P →ₜ* X) (hq : IsOpenMap q)
    (hi : IsLocallyInjective q) {U : Set P} (hU : U ∈ 𝓝 1) :
    ∃ K : Subgroup X, IsCompact (K : Set X) ∧ IsBruhatGoodSubgroup K ∧
      ∃ j : K →* P, (∀ k, j k ∈ U) ∧ ∀ k, q (j k) = k.val := by
  classical
  obtain ⟨V, hV, h1V, hiV⟩ := hi 1
  obtain ⟨W, hW, h1W, hWW⟩ := exists_open_nhds_one_mul_subset (inter_mem (hV.mem_nhds h1V) hU)
  have hWV (x : P) (hx : x ∈ W) : x ∈ V ∩ U := hWW (mul_one x ▸ Set.mul_mem_mul hx h1W)
  obtain ⟨A, hA⟩ := exists_lcaDualAnnihilator_subset_nhds ((hq W hW).mem_nhds
    (show (1 : X) ∈ q '' W from ⟨1, h1W, map_one q⟩))
  let K := lcaDualAnnihilator A.val
  have hkc : IsCompact (K : Set X) := isCompact_lcaDualAnnihilator _ A.property.1
  have hgood : IsBruhatGoodSubgroup K := by
    have he : lcaAnnihilator K = A.val := lcaAnnihilator_dualAnnihilator_of_open _ A.property.1
    exact ⟨hkc.isClosed, he.symm ▸ A.property⟩
  choose j hjW hj using fun k : K ↦ hA k.property
  let J : K →* P :=
    { toFun := j
      map_one' := hiV (hWV _ (hjW 1)).1 h1V ((hj 1).trans q.map_one.symm)
      map_mul' k l := hiV (hWV _ (hjW _)).1 (hWW (Set.mul_mem_mul (hjW k) (hjW l))).1 (by
        rw [map_mul, hj, hj, hj]; rfl) }
  exact ⟨K, hkc, hgood, J, fun k ↦ (hWV _ (hjW k)).2, hj⟩

/-- The archimedean units have an identity neighborhood containing no nontrivial subgroup. -/
private theorem theta_arch_small_powers (F : Type*) [Field F] [NumberField F] :
    ∃ U ∈ 𝓝 (1 : (InfiniteAdeleRing F)ˣ), ∀ g : (InfiniteAdeleRing F)ˣ, (∀ n : ℕ, g ^ n ∈ U) → g = 1 := by
  classical
  let V := mixedEmbedding.mixedSpace F
  let e := Units.mapEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMulEquiv
  let h := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have he : Continuous e := (continuous_ringEquiv_mixedSpace (F := F)).units_map h.toMonoidHom
  let k := Module.finrank ℝ V
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  have hv : IsLocallyEuclidean Vˣ := by
    let E := (L.toHomeomorph.isOpenEmbedding.comp (Units.isOpenEmbedding_val (R := V))).toOpenPartialHomeomorph
    apply isLocallyEuclidean_of_chart_at_one E
    simp [E]
  obtain ⟨U, hU, hpow⟩ := exists_nhds_one_of_isLocallyEuclidean hv
  refine ⟨e ⁻¹' U, he.continuousAt.preimage_mem_nhds (map_one e ▸ hU), fun g hg ↦ e.injective ?_⟩
  rw [map_one]
  exact hpow _ fun n ↦ map_pow e g n ▸ hg n

/-- Choose a compact structural kernel which acts trivially on the theta sum. Its lifts have
trivial archimedean component and stabilize the finite part of the test. -/
private theorem theta_stable_kernel (f : SchwartzBruhat (Multiplicative 𝔸[F])) :
    ∃ K : Subgroup C[F], IsCompact (K : Set C[F]) ∧ IsBruhatGoodSubgroup (G := C[F]) K ∧
      ∀ k : K, ∀ g : C[F], adelicTheta f (k.val * g) = adelicTheta f g := by
  let N := IdeleGroup.principalSubgroup (𝓞 F) F
  let q : 𝕀[F] →ₜ* C[F] := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) 𝔸ᶠ[F]
  obtain ⟨W, hW, hpow⟩ := theta_arch_small_powers F
  let V : Set 𝔸ᶠ[F]ˣ := {u | ∀ x : 𝔸[F], f (Multiplicative.ofAdd (x.1, u.val * x.2)) = f (Multiplicative.ofAdd x)}
  have hV : V ∈ 𝓝 1 := theta_finite_stabilizer f
  have hU : e ⁻¹' (W ×ˢ V) ∈ 𝓝 1 := e.continuous.continuousAt.preimage_mem_nhds (by
    change _ ∈ 𝓝 (e 1); rw [map_one]; exact prod_mem_nhds hW hV)
  have hcov : IsCoveringMap q := (N.isQuotientCoveringMap ((ideleGroup_quotient.{_, 0} F).2.2.1)).isCoveringMap
  obtain ⟨K, hK, hg, j, hj, hq⟩ := theta_small_kernel_lift (P := 𝕀[F]) (X := C[F]) q (QuotientGroup.isOpenMap_coe (N := N)) hcov.isLocalHomeomorph.isLocallyInjective hU
  refine ⟨K, hK, hg, fun k g ↦ ?_⟩
  have ha : (e (j k)).1 = 1 := hpow _ fun n ↦ by
    have hh := (hj (k ^ n)).1
    simpa only [map_pow, Prod.pow_fst] using hh
  have hx (x : 𝔸[F]) : f (Multiplicative.ofAdd ((j k).val * x)) = f (Multiplicative.ofAdd x) := by
    have he : (j k).val.1 = 1 := congrArg Units.val ha
    have hh := (hj k).2 x
    change f (Multiplicative.ofAdd ((j k).val.1 * x.1, (j k).val.2 * x.2)) = _
    rw [he, one_mul]
    exact hh
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← hq k]
  change adelicTheta f (classOf (j k) * classOf a) = adelicTheta f (classOf a)
  rw [← QuotientGroup.mk_mul, adelicTheta_mk, adelicTheta_mk]
  apply tsum_congr
  intro ξ
  rw [Units.val_mul, mul_left_comm]
  apply hx

private theorem hasDerivAt_of_exp_quotient (v : ℝ → ℂ) (d : ℂ)
    (h : Tendsto (fun t : ℝ ↦ (v t - v 0) / ((Real.exp t : ℂ) - 1)) (𝓝[≠] 0) (𝓝 d)) :
    HasDerivAt v d 0 := by
  have hs : Tendsto (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1) / (t : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    have hh := (Complex.continuous_ofReal.tendsto _).comp (Real.hasDerivAt_exp 0).tendsto_slope
    simpa [slope_def_field, Function.comp_def] using hh
  rw [hasDerivAt_iff_tendsto_slope, ← mul_one d]
  apply (h.mul hs).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (Real.exp t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show Real.exp t ≠ 1 by simpa using (show t ≠ 0 from ht)))
  simp only [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- Reparametrize the positive-real theta difference quotient by exponential time. -/
private theorem theta_orbit_derivative (γ : Multiplicative ℝ →ₜ* 𝕀[F])
    (f : SchwartzBruhat (Multiplicative 𝔸[F])) (g : C[F]) :
    HasDerivAt (fun t : ℝ ↦ adelicTheta f (classOf (γ (Multiplicative.ofAdd t)) * g))
      (adelicTheta (adeleDirectionalDeriv (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f) g) 0 := by
  let E (t : ℝ) := posExpEquiv (Multiplicative.ofAdd t)
  have h0 : E 0 = 1 := posExpEquiv.map_one
  have hlim : Tendsto E (𝓝[≠] 0) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h0 ▸ (posExpEquiv.continuous.comp continuous_ofAdd).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun he ↦ hs ((posExpEquiv.injective (he.trans h0.symm)) : s = 0)
  have hθ := (adelicTheta_directionalDeriv (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f g).comp hlim
  apply hasDerivAt_of_exp_quotient
  refine hθ.congr' (.of_forall fun t ↦ ?_)
  have hγ : γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _) (E t) = γ (Multiplicative.ofAdd t) :=
    congrArg γ (posExpEquiv.symm_apply_apply _)
  have hz : classOf (γ (Multiplicative.ofAdd (0 : ℝ))) * g = g := by
    change classOf (γ 1) * g = g
    exact (congrArg (fun x : 𝕀[F] ↦ classOf x * g) γ.map_one).trans (one_mul g)
  have hlog : Real.log (((E t).val : ℝ≥0) : ℝ) = t :=
    (positiveRealLogEquiv_apply _).symm.trans
      (congrArg Multiplicative.toAdd (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd t)))
  have hv := congrArg Real.exp hlog
  rw [Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt (E t)))] at hv
  simp only [Function.comp_apply, hγ, hz, hv]

end

private theorem weighted_theta_large_bound {G : Type*} (r : G → ℝ) (f : G → ℂ) (a : ℝ)
    (N : ℕ) (ha : a ≤ (N : ℝ)) {C : ℝ}
    (h : ∀ g, 1 ≤ r g → ‖f g‖ ≤ C * (r g ^ N)⁻¹) :
    ∀ g, 1 ≤ r g → ‖((r g ^ a : ℝ) : ℂ) * f g‖ ≤ C := by
  intro g hg
  have hp : 0 < r g := zero_lt_one.trans_le hg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  have hpow : r g ^ a ≤ r g ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hg ha
  calc
    _ ≤ (r g ^ N) * (C * (r g ^ N)⁻¹) :=
      mul_le_mul hpow (h g hg) (norm_nonneg _) (pow_nonneg hp.le _)
    _ = C := by rw [mul_left_comm, mul_inv_cancel₀ (pow_pos hp N).ne', mul_one]

section

variable {F : Type*} [Field F] [NumberField F]

local notation "C[" F "]" => IdeleClassGroup (𝓞 F) F
local notation "𝕀[" F "]" => IdeleGroup (𝓞 F) F
local notation "B" => SchwartzBruhat (Multiplicative 𝔸[F])

private theorem global_weighted_theta_bounds (a : ℝ) (ha : 1 < a) (f : B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : C[F],
      ‖(((((ideleClassNorm F g).val : ℝ) ^ a) : ℝ) : ℂ) * adelicTheta f g‖ ≤ C := by
  let r (g : C[F]) := ((ideleClassNorm F g).val : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt a
  obtain ⟨A, hA, hlarge⟩ := adelicTheta_decay_large f N
  obtain ⟨D, hD, hsmall⟩ := adelicTheta_normSum_le_small f
  refine ⟨max A D, hA.le.trans (le_max_left _ _), fun g ↦ ?_⟩
  change ‖((r g ^ a : ℝ) : ℂ) * adelicTheta f g‖ ≤ _
  rcases le_or_gt 1 (r g) with hg | hg
  · exact (weighted_theta_large_bound r (adelicTheta f) a N hN.le hlarge g hg).trans
      (le_max_left _ _)
  have hr : 0 < r g := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hz : ‖adelicTheta f g‖ ≤ D * (r g)⁻¹ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    rw [adelicTheta_mk]
    have hs : Summable (fun ξ : Fˣ ↦ ‖f (Multiplicative.ofAdd (x.val *
        algebraMap F 𝔸[F] (ξ : F)))‖) := by
      simpa only [add_zero] using
        (adelicAverage_summableUniformlyOn f {(x, 0)} isCompact_singleton).summable rfl
    simp only [mul_comm _ x.val]
    exact (norm_tsum_le_tsum_norm hs).trans (hsmall x hg.le)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r g ^ a * (D * (r g)⁻¹) := mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hr.le _)
    _ = D * (r g ^ (a - 1)) := by
      rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv, mul_left_comm]
    _ ≤ D := mul_le_of_le_one_right hD.le (Real.rpow_le_one hr.le hg.le (sub_nonneg.mpr ha.le))
    _ ≤ max A D := le_max_right _ _

private theorem global_theta_class_direction (u : LCATopologicalLie C[F]) (f : B) :
    ∃ d : B, ∀ g : C[F], HasDerivAt (fun t : ℝ ↦ adelicTheta f (u (Multiplicative.ofAdd t) * g))
      (adelicTheta d g) 0 := by
  let N := IdeleGroup.principalSubgroup (𝓞 F) F
  let q : 𝕀[F] →ₜ* C[F] := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hq : IsCoveringMap q :=
    (N.isQuotientCoveringMap (ideleGroup_quotient.{_, 0} F).2.2.1).isCoveringMap
  obtain ⟨γ, hγ⟩ := oneParameterMap_surjective_of_covering q hq u
  refine ⟨adeleDirectionalDeriv (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f, fun g ↦ ?_⟩
  have h (t : ℝ) : q (γ (Multiplicative.ofAdd t)) = u (Multiplicative.ofAdd t) :=
    DFunLike.congr_fun hγ _
  exact (funext fun t : ℝ ↦ congrArg (fun z : C[F] ↦ adelicTheta f (z * g)) (h t)) ▸
    theta_orbit_derivative γ f g

end

/-- Paper: weighted version following Theorem 4.1.1.3, p. 151.
On an open interval of exponents above one, global theta takes values continuously
in the weighted Schwartz–Bruhat space of the idele class group. -/
theorem adelicTheta_continuous_weighted (I : Set ℝ) (hopen : IsOpen I)
    (hint : Set.OrdConnected I) (hne : I.Nonempty) (hI : I ⊆ Set.Ioi 1) :
    ∃ T : ℬ𝔽 →L[ℂ] ModulatedExponentialDecay (⟨m𝔽, (isProperMap_ideleClassNorm F).continuous⟩ :
      C𝔽 →ₜ* ℝ≥0ˣ) I, ∀ f g, (T f).val g = adelicTheta f g := by
  let : SecondCountableTopology (IdeleGroup (𝓞 F) F) := idele_secondCountable F
  let : SecondCountableTopology C𝔽 :=
    (ideleGroup_quotient.{_, 0} F).2.2.2.2.1.secondCountableTopology
  obtain ⟨s, hs, hinv⟩ := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.2.1
  let m : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩
  have hm : IsModulation m := ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
  refine weightedTheta_of_estimates (A := Multiplicative 𝔸[F]) m hm ⟨s, hs⟩ hinv I hopen hint hne
    (adelicThetaLinearMap F) adelicTheta_eval_continuous
    (fun a ha ↦ global_weighted_theta_bounds (F := F) a (hI ha)) ?_ ?_
  · exact theta_stable_kernel (F := F)
  · exact global_theta_class_direction (F := F)

section

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}
local notation "Rₛ" => FinitePlaceProduct F S
local notation "Aₛ" => SAdeleRing F S
local notation "Bₛ" => SchwartzBruhat (Multiplicative Aₛ)
local notation "Pₛ" => (SAdeleRing F S)ˣ
local notation "Gₛ" => SIdeleQuotient F S

/-- A local test has a common additive period in all the finite coordinates. -/
private theorem sLocal_finite_period (f : Bₛ) :
    ∃ V : OpenAddSubgroup Rₛ, ∀ z ∈ V, ∀ x : Aₛ,
      f (Multiplicative.ofAdd (x.1, x.2 + z)) = f (Multiplicative.ofAdd x) := by
  let (v : S) : LocallyCompactSpace (v.val.adicCompletion F) := locallyCompactSpace_adicCompletion v.val
  let : LocallyCompactSpace (Multiplicative Aₛ) :=
    inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × Rₛ))
  let : T2Space (Multiplicative Aₛ) := inferInstanceAs
    (T2Space (((v : InfinitePlace F) → v.Completion) × Rₛ))
  obtain ⟨b, e, s, hs⟩ := (mem_schwartzBruhatSubmodule_iff (f : Multiplicative Aₛ → ℂ)).mp f.property
  obtain ⟨W, hW, hp⟩ := stage_kernel_contains_small_powers b e
  let j : Multiplicative Rₛ →* Multiplicative Aₛ :=
    (AddMonoidHom.inr (InfiniteAdeleRing F) Rₛ).toMultiplicative
  have hj : Continuous (j ∘ Multiplicative.ofAdd) := continuous_const.prodMk continuous_id
  have hJ : (j ∘ Multiplicative.ofAdd) ⁻¹' W ∈ 𝓝 (0 : Rₛ) :=
    hj.continuousAt.preimage_mem_nhds (show W ∈ 𝓝 (j 1) by rw [map_one]; exact hW)
  rw [nhds_pi] at hJ
  obtain ⟨J, _, t, ht, hjt⟩ := Filter.mem_pi.mp hJ
  choose U hUsub using fun v ↦ NonarchimedeanAddGroup.is_nonarchimedean (t v) (ht v)
  let Q : AddSubgroup Rₛ := AddSubgroup.pi Set.univ (fun v ↦ (U v).toAddSubgroup)
  let V : OpenAddSubgroup Rₛ := ⟨Q, isOpen_set_pi Set.finite_univ fun v _ ↦ (U v).isOpen⟩
  refine ⟨V, fun z hz x ↦ ?_⟩
  have hk : j (Multiplicative.ofAdd z) ∈ OrderDual.ofDual b.val.2 := by
    apply hp
    intro n
    rw [← map_pow, ← ofAdd_nsmul]
    exact hjt (fun v _ ↦ hUsub v ((V.nsmul_mem hz n) v (Set.mem_univ _)))
  have he : j (Multiplicative.ofAdd z) * Multiplicative.ofAdd x =
      Multiplicative.ofAdd (x.1, x.2 + z) := by
    change Multiplicative.ofAdd (0 + x.1, z + x.2) = _
    rw [zero_add, add_comm z]
  rw [← he, ← hs]
  exact stage_realization_mul_kernel b e s hk _

private theorem sLocal_theta_finite_stabilizer (f : Bₛ) :
    ∀ᶠ u : Rₛˣ in 𝓝 1, ∀ x : Aₛ,
      f (Multiplicative.ofAdd (x.1, u.val * x.2)) = f (Multiplicative.ofAdd x) := by
  obtain ⟨V, hV⟩ := sLocal_finite_period f
  obtain ⟨C, hC, hsupp, _⟩ := sAdeleSchwartz_exists_decay_bound F S f
  let O : Set (Rₛˣ × Rₛ) := {p | (p.1.val - 1) * p.2 ∈ V}
  have hO : IsOpen O := V.isOpen.preimage
    (((Units.continuous_val.comp continuous_fst).sub continuous_const).mul continuous_snd)
  have hsub : ({1} : Set Rₛˣ) ×ˢ C ⊆ O := by
    rintro ⟨u, x⟩ ⟨hu, -⟩
    obtain rfl : u = 1 := hu
    change ((1 : Rₛ) - 1) * x ∈ V
    rw [sub_self, zero_mul]
    exact V.zero_mem
  obtain ⟨U, W, hU, _, h1, hCW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hC hO hsub
  have hnear : U ∈ 𝓝 (1 : Rₛˣ) := hU.mem_nhds (h1 (Set.mem_singleton _))
  have hinv : ∀ᶠ u : Rₛˣ in 𝓝 1, u⁻¹ ∈ U :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa only [inv_one] using hnear)
  filter_upwards [hnear, hinv] with u hu hu'
  have hfix (t : Rₛˣ) (ht : t ∈ U) (x : Aₛ) (hx : x.2 ∈ C) :
      f (Multiplicative.ofAdd (x.1, t.val * x.2)) = f (Multiplicative.ofAdd x) := by
    have hz := hUW (show (t, x.2) ∈ U ×ˢ W from ⟨ht, hCW hx⟩)
    have he : x.2 + (t.val - 1) * x.2 = t.val * x.2 := by rw [sub_mul, one_mul, add_sub_cancel]
    exact he ▸ hV _ hz x
  intro x
  by_cases hx : x.2 ∈ C
  · exact hfix u hu x hx
  by_cases hy : u.val * x.2 ∈ C
  · have hh := hfix u⁻¹ hu' (x.1, u.val * x.2) hy
    have hi : (u⁻¹ : Rₛˣ).val * u.val = 1 := u.inv_val
    simpa only [← mul_assoc, hi, one_mul, Prod.mk.eta] using hh.symm
  · exact (hsupp (x.1, u.val * x.2) hy).trans (hsupp x hx).symm

private theorem sLocal_theta_covering (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsCoveringMap (QuotientGroup.mk' (sProjectedDiagonal F S)) :=
  ((sProjectedDiagonal F S).isQuotientCoveringMap
    (SetLike.isDiscrete_iff_discreteTopology.mpr
      (discreteTopology_sProjectedDiagonal (F := F) (S := S)))).isCoveringMap

private theorem sLocal_theta_stable_kernel (f : Bₛ) :
    ∃ K : Subgroup Gₛ, IsCompact (K : Set Gₛ) ∧ IsBruhatGoodSubgroup K ∧
      ∀ k : K, ∀ g : Gₛ, sLocalAdelicThetaOnClasses F S f (k.val * g) =
        sLocalAdelicThetaOnClasses F S f g := by
  let : LocallyCompactSpace Pₛ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let q : Pₛ →ₜ* Gₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) Rₛ
  obtain ⟨W, hW, hp⟩ := theta_arch_small_powers F
  let V : Set Rₛˣ := {u | ∀ x : Aₛ,
      f (Multiplicative.ofAdd (x.1, u.val * x.2)) = f (Multiplicative.ofAdd x)}
  have hV : V ∈ 𝓝 1 := sLocal_theta_finite_stabilizer f
  have hU : e ⁻¹' (W ×ˢ V) ∈ 𝓝 1 := e.continuous.continuousAt.preimage_mem_nhds (by
    change _ ∈ 𝓝 (e 1)
    rw [map_one]
    exact prod_mem_nhds hW hV)
  obtain ⟨K, hK, hg, j, hj, hq⟩ := theta_small_kernel_lift q QuotientGroup.isOpenMap_coe
    (sLocal_theta_covering F S).isLocalHomeomorph.isLocallyInjective hU
  refine ⟨K, hK, hg, fun k g ↦ ?_⟩
  have ha : (e (j k)).1 = 1 := hp _ fun n ↦ by
    have hh := (hj (k ^ n)).1
    simpa only [map_pow, Prod.pow_fst] using hh
  have hx (x : Aₛ) : f (Multiplicative.ofAdd ((j k).val * x)) = f (Multiplicative.ofAdd x) := by
    have he : (j k).val.1 = 1 := congrArg Units.val ha
    change f (Multiplicative.ofAdd ((j k).val.1 * x.1, (j k).val.2 * x.2)) = _
    rw [he, one_mul]
    exact (hj k).2 x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← hq k]
  change sLocalAdelicThetaOnClasses F S f (QuotientGroup.mk (j k) * QuotientGroup.mk a) =
    sLocalAdelicThetaOnClasses F S f (QuotientGroup.mk a)
  rw [← QuotientGroup.mk_mul, sLocalAdelicThetaOnClasses_mk, sLocalAdelicThetaOnClasses_mk,
    sLocalAdelicTheta_apply, sLocalAdelicTheta_apply]
  apply tsum_congr
  intro ξ
  change f (Multiplicative.ofAdd (Units.val (sUnitEmbedding F S ξ * (j k * a)))) =
    f (Multiplicative.ofAdd (Units.val (sUnitEmbedding F S ξ * a)))
  rw [mul_left_comm (sUnitEmbedding F S ξ), Units.val_mul]
  apply hx

private theorem sLocal_weighted_theta_bounds (a : ℝ) (ha : 0 < a) (f : Bₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Gₛ,
      ‖(((((sIdeleQuotientNorm F S g).val : ℝ) ^ a) : ℝ) : ℂ) * sLocalAdelicThetaOnClasses F S f g‖ ≤ C := by
  let r (g : Pₛ) := ((sIdeleNorm F S g).val : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt a
  obtain ⟨A, hA, hlarge⟩ := sLocalAdelicTheta_decay_large F S f N
  obtain ⟨D, _, hsmall⟩ := sLocalAdelicTheta_norm_pow_bounded_threshold_one F S a ha
    {f} (isVonNBounded_singleton (𝕜 := ℂ) f)
  refine ⟨max A D, hA.le.trans (le_max_left _ _), fun g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  rw [sIdeleQuotientNorm_mk, sLocalAdelicThetaOnClasses_mk]
  rcases le_or_gt 1 (r x) with hg | hg
  · exact (weighted_theta_large_bound r (sLocalAdelicTheta F S f) a N hN.le hlarge x hg).trans
      (le_max_left _ _)
  exact ((hsmall f (Set.mem_singleton f) x hg).trans (le_max_right _ _))

private theorem sLocal_theta_orbit_derivative
    (γ : Multiplicative ℝ →ₜ* Pₛ) (f : Bₛ) (x : Pₛ) :
    HasDerivAt (fun t : ℝ ↦ sLocalAdelicTheta F S f (γ (Multiplicative.ofAdd t) * x))
      (sLocalAdelicTheta F S (sAdeleDirectionalDeriv F S
        (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f) x) 0 := by
  let γ' : ℝ≥0ˣ →ₜ* Pₛ := γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* Multiplicative ℝ)
  let E (t : ℝ) := posExpEquiv (Multiplicative.ofAdd t)
  have hγ (t : ℝ) : γ' (E t) = γ (Multiplicative.ofAdd t) :=
    congrArg γ (posExpEquiv.symm_apply_apply (Multiplicative.ofAdd t))
  have h0 : γ (Multiplicative.ofAdd (0 : ℝ)) * x = x := by
    change γ 1 * x = x
    rw [map_one, one_mul]
  have h := sLocalAdelicTheta_hasDerivAt F S γ' f x 0
  change HasDerivAt (fun t : ℝ ↦ sLocalAdelicTheta F S f (γ' (E t) * x))
    (sLocalAdelicTheta F S (sAdeleDirectionalDeriv F S γ' f) (γ' (E 0) * x)) 0 at h
  simpa only [hγ, h0] using h

private theorem sLocal_theta_class_direction
    (u : LCATopologicalLie Gₛ) (f : Bₛ) :
    ∃ d : Bₛ, ∀ g : Gₛ, HasDerivAt
      (fun t : ℝ ↦ sLocalAdelicThetaOnClasses F S f (u (Multiplicative.ofAdd t) * g))
      (sLocalAdelicThetaOnClasses F S d g) 0 := by
  let q : Pₛ →ₜ* Gₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  obtain ⟨γ, hγ⟩ := oneParameterMap_surjective_of_covering q (sLocal_theta_covering F S) u
  refine ⟨sAdeleDirectionalDeriv F S (γ.comp (posExpEquiv.symm : ℝ≥0ˣ →ₜ* _)) f,
      fun g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  have he (t : ℝ) : q (γ (Multiplicative.ofAdd t)) = u (Multiplicative.ofAdd t) :=
    DFunLike.congr_fun hγ _
  have hv (t : ℝ) :
      sLocalAdelicThetaOnClasses F S f (u (Multiplicative.ofAdd t) * QuotientGroup.mk x) =
        sLocalAdelicTheta F S f (γ (Multiplicative.ofAdd t) * x) := by
    rw [← he]
    exact (congrArg (sLocalAdelicThetaOnClasses F S f) (q.map_mul _ _).symm).trans
      (sLocalAdelicThetaOnClasses_mk F S f _)
  simp only [hv, sLocalAdelicThetaOnClasses_mk]
  exact sLocal_theta_orbit_derivative γ f x

end

/-- Paper: weighted version following Theorem 4.1.1.3, p. 151.
On an open interval of positive exponents, S-local theta takes values continuously
in the weighted Schwartz–Bruhat space of the S-idele class group. -/
theorem sLocalAdelicTheta_continuous_weighted (I : Set ℝ) (hopen : IsOpen I)
    (hint : Set.OrdConnected I) (hne : I.Nonempty) (hI : I ⊆ Set.Ioi 0) :
    ∃ T : ℬₛ →L[ℂ] ModulatedExponentialDecay (⟨mₛ, (isProperMap_sIdeleQuotientNorm F S).continuous⟩ :
      Jₛ →ₜ* ℝ≥0ˣ) I, ∀ f g, (T f).val g = sLocalAdelicThetaOnClasses F S f g := by
  have heval (g : Jₛ) : Continuous (fun f : ℬₛ ↦ sLocalAdelicThetaOnClasses F S f g) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    let : BarrelledSpace ℂ ℬₛ := (sAdeleSchwartz_montel (F := F) S).1
    let : Countable F := Countable.of_moduleFinite (R := ℚ)
    let : Countable (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ :=
      Units.val_injective.countable
    simp only [sLocalAdelicThetaOnClasses_mk]
    exact schwartzBruhat_continuous_of_hasSum _ _ fun f ↦
      (sLocalAdelicTheta_hasSumUniformlyOn F S f {x} isCompact_singleton).hasSum rfl
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let m : Jₛ →ₜ* ℝ≥0ˣ := ⟨sIdeleQuotientNorm F S, (isProperMap_sIdeleQuotientNorm F S).continuous⟩
  obtain ⟨s, hs⟩ := sIdeleQuotientNorm_exists_section F S
  have hm : IsModulation m := ⟨isProperMap_sIdeleQuotientNorm F S, by
    obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
    exact ⟨s t, (hs t).trans_ne ht⟩⟩
  let θ : ℬₛ →ₗ[ℂ] C(Jₛ, ℂ) :=
    IsLinearMap.mk' (sLocalAdelicThetaOnClasses F S)
      ⟨fun f g ↦ by
        ext x
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        simp only [ContinuousMap.add_apply, sLocalAdelicThetaOnClasses_mk, map_add],
      fun a f ↦ by
        ext x
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        simp only [ContinuousMap.smul_apply, sLocalAdelicThetaOnClasses_mk, map_smul]⟩
  refine weightedTheta_of_estimates (A := Multiplicative (SAdeleRing F S)) m hm s hs I hopen hint hne θ heval
    (fun a ha ↦ sLocal_weighted_theta_bounds a (hI ha)) ?_ ?_
  · exact sLocal_theta_stable_kernel (F := F) (S := S)
  · exact sLocal_theta_class_direction (F := F) (S := S)

end WeightedTheta

end RiemannMasullo
