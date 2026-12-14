module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec4
public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec2
import all RiemannMasullo.AppD_SchwartzBruhat.Sec3a
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-!
# Comparisons for the exponential system on monogenic quotients

Masullo, §7.4.2, pp. 347–349. The two descriptions of the annihilator use
inverse characters. In the positive-real case, normalized logarithmic
coordinates identify the quotient with the unit circle used in §7.2
and rescale its derivative seminorms by powers of the log period.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped NNReal

namespace RiemannMasullo

section Modulated

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]
variable (m : G →ₜ* ℝ≥0ˣ) (γ : G) (hm : IsModulation m) (hms : Surjective m)
  (hγ : 1 < (m γ).val)

local notation "K" => m.toMonoidHom.ker

/-- Paper: Equation (7.4.2.4), p. 348, and Remark D.3.5.2, p. 1107.
With the same lifts, phases and integer indices, the §7.4 quotient character
pulled back to the original group is the pointwise inverse of the appendix character.
Deviation: This makes the comparison of the two parametrizations explicit. -/
theorem modulatedCyclicCharacter_eq_inv_zpowers_annihilator
    (χ : PontryaginDual K → PontryaginDual G)
    (hχ : ∀ (ω : PontryaginDual K) (k : K), χ ω k.val = ω k)
    (t₀ : PontryaginDual K → ℝ)
    (ht₀ : let L := Real.log ((m γ).val : ℝ)
      ∀ ω, t₀ ω ∈ Ico 0 (2 * Real.pi / L) ∧ Circle.exp (t₀ ω * L) = χ ω γ)
    (j : PontryaginDual K × ℤ) (x : G) :
    let a := (modulatedCharacter_zpowers_annihilator m hm hms γ hγ χ hχ t₀ ht₀).choose
    modulatedCyclicCharacter m γ hγ χ t₀ ht₀ j (hχ j.1) (QuotientGroup.mk x) = ((a j).val x)⁻¹ := by
  dsimp only
  rw [modulatedCyclicCharacter_mk,
    (modulatedCharacter_zpowers_annihilator m hm hms γ hγ χ hχ t₀ ht₀).choose_spec j.1 j.2 x,
    mul_inv, ← Circle.exp_neg, ← neg_mul, neg_sub]

/-- Paper: Definition 7.4.2.1, p. 347, and Proposition 7.5.1.1(1), p. 355.
The ordinary orbit sum is complex-linear on the two-sided decay space. -/
theorem modulatedPeriodization_isLinearMap :
    IsLinearMap ℂ (modulatedPeriodization m γ hm hms hγ) := by
  have hs := modulatedPeriodization_hasSum m γ hm hms hγ
  constructor
  · intro f g
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ x => exact (hs (f + g) x).unique ((hs f x).add (hs g x))
  · intro c f
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ x => exact (hs (c • f) x).unique ((hs f x).const_smul c)

variable [MeasurableSpace G] [BorelSpace G]

/-- Paper: Definition 7.4.2.1, p. 347, and Proposition 7.5.1.1(3), p. 355.
The character-weighted orbit sum is complex-linear on the two-sided decay space. -/
theorem modulatedIsotypicPeriodization_isLinearMap (μ₁ : Measure K) [μ₁.IsHaarMeasure]
    (χ : PontryaginDual G) :
    IsLinearMap ℂ (modulatedIsotypicPeriodization m γ hm hms hγ μ₁ χ) := by
  have hs := modulatedIsotypicPeriodization_hasSum m γ hm hms hγ μ₁ χ
  have hi := modulatedIsotypicPeriodization_integrable m γ hm μ₁ χ
  constructor
  · intro f g
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ x =>
      apply (hs (f + g) x).unique
      apply ((hs f x).add (hs g x)).congr_fun
      intro n
      change (∫ k : K, (χ k.val : ℂ) * (f.val _ + g.val _) ∂μ₁) = _
      simp_rw [mul_add]
      exact integral_add (hi f n x) (hi g n x)
  · intro c f
    apply Subtype.ext
    funext z
    induction z using QuotientGroup.induction_on with
    | _ x =>
      apply (hs (c • f) x).unique
      apply ((hs f x).const_smul c).congr_fun
      intro n
      change (∫ k : K, (χ k.val : ℂ) * (c * f.val _) ∂μ₁) = _
      simp_rw [mul_left_comm (χ _ : ℂ) c]
      exact integral_const_mul _ _

end Modulated

section PositiveReal

local notation "m" => ContinuousMonoidHom.id ℝ≥0ˣ
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom m)
local notation "χ₀" => (fun _ : PontryaginDual K ↦ (1 : PontryaginDual ℝ≥0ˣ))
local notation "t₀" => (fun _ : PontryaginDual K ↦ (0 : ℝ))
local notation "T" => AddCircle (1 : ℝ)
local notation "S" => ElementarySchwartz 0 1 0 (PUnit : Type)
local notation "point" z => ((0, fun _ : Fin 1 ↦ z, 0, PUnit.unit) :
  ElementaryLieGroup 0 1 0 (PUnit : Type))

/-- Paper: Example D.3.3.4, p. 1084. The positive reals with the identity module
are a modulated group. -/
theorem identityModulation_isModulation : IsModulation m :=
  ⟨isProperMap_id, exists_ne 1⟩

variable (γ : ℝ≥0ˣ) (hγ : 1 < γ.val)

local notation "Q[" g "]" => ℝ≥0ˣ ⧸ Subgroup.zpowers g
local notation "L[" g "]" => Real.log ((Units.val g : ℝ≥0) : ℝ)

include hγ in
/-- Paper: Situation 7.4.2.3(5), p. 347, and Remark 7.4.2.8, p. 350.
For the trivial lift, the prescribed phase is zero. -/
theorem positiveRealCyclic_trivialPhase :
    ∀ ω : PontryaginDual K, t₀ ω ∈ Ico 0 (2 * Real.pi / L[γ]) ∧
      Circle.exp (t₀ ω * L[γ]) = χ₀ ω γ := by
  intro ω
  have hL : 0 < L[γ] := Real.log_pos (by exact_mod_cast hγ)
  refine ⟨⟨le_rfl, div_pos (by positivity) hL⟩, ?_⟩
  simp

include hγ in
/-- The normalized logarithm takes the generator to one and descends to the circle. -/
private theorem positiveRealCyclicCoordinate :
    ∃ e : Q[γ] ≃ₜ* Multiplicative T, ∀ t : ℝ≥0ˣ,
      (e (QuotientGroup.mk t)).toAdd = ((L[t] / L[γ] : ℝ) : T) := by
  have hL : L[γ] ≠ 0 := (Real.log_pos (by exact_mod_cast hγ)).ne'
  let d := (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 L[γ] hL)).symm
  let c : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ := positiveRealLogEquiv.trans
    { d.toLinearEquiv.toAddEquiv.toMultiplicative with
      continuous_toFun := d.continuous
      continuous_invFun := d.symm.continuous }
  have hc (t : ℝ≥0ˣ) : (c t).toAdd = L[t] / L[γ] := by
    change (positiveRealLogEquiv t).toAdd * (L[γ])⁻¹ = _
    rw [positiveRealLogEquiv_apply, div_eq_mul_inv]
  have hgen : c γ = Multiplicative.ofAdd (1 : ℝ) := (hc γ).trans (div_self hL)
  let H := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  have hmap : (Subgroup.zpowers γ).map c.toMulEquiv.toMonoidHom = H := by
    rw [MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers hgen
  let q : Q[γ] ≃* Multiplicative T := QuotientGroup.congr _ H c.toMulEquiv hmap
  let e : Q[γ] ≃ₜ* Multiplicative T :=
    { q with
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        ((AddCircle.continuous_mk' (1 : ℝ)).comp c.continuous)
      continuous_invFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp c.symm.continuous) }
  exact ⟨e, fun t ↦ congrArg (fun x : ℝ ↦ (x : T)) (hc t)⟩

local notation "E₁" => ElementaryLieGroup 0 1 0 (PUnit : Type)

/-- In the elementary one-torus all factors except the circle are trivial. -/
private def elementaryCircleCoordinate : Multiplicative T ≃ₜ* Multiplicative E₁ where
  toFun z := Multiplicative.ofAdd (point z.toAdd)
  invFun g := Multiplicative.ofAdd (g.toAdd.2.1 0)
  left_inv _ := rfl
  right_inv g := by
    change (point (g.toAdd.2.1 0)) = g.toAdd
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _))
    funext i
    rw [Subsingleton.elim i 0]
  map_mul' _ _ := Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))
  continuous_toFun := continuous_const.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk
    continuous_const)
  continuous_invFun := (continuous_apply 0).comp (continuous_fst.comp continuous_snd)

include hγ in
/-- Paper: Lemma 7.2.1.2, alternative proof, p. 315, and Remark 7.4.2.8, p. 350.
The two Schwartz topologies on the positive-real cyclic quotient agree under
the coordinate log(t) / log(γ) modulo one.
Deviation: The paper uses the same space for both models. Lean states their
continuous linear equivalence and specifies it by evaluation on representatives. -/
theorem positiveRealCyclicSchwartz_equiv :
    ∃ A : SchwartzBruhat Q[γ] ≃L[ℂ] S, ∀ (f : SchwartzBruhat Q[γ]) (t : ℝ≥0ˣ),
      A f (point ((L[t] / L[γ] : ℝ) : T)) = f (QuotientGroup.mk t) := by
  refine (positiveRealCyclicCoordinate γ hγ).elim fun c hc ↦ ?_
  have : T2Space Q[γ] := c.toHomeomorph.isEmbedding.t2Space
  have : SecondCountableTopology Q[γ] := c.toHomeomorph.isEmbedding.secondCountableTopology
  let p : ElementaryLCAPresentation Q[γ] := ⟨0, 1, 0, PUnit, c.trans elementaryCircleCoordinate⟩
  have hG := (lca_elementary_iff (G := Q[γ])).mpr ⟨p⟩
  let top : (⊤ : Subgroup Q[γ]) ≃ₜ* Q[γ] :=
    ⟨Subgroup.topEquiv, continuous_subtype_val, continuous_id.subtype_mk _⟩
  let a : BruhatStructuralPair Q[γ] := ⟨(⊤, OrderDual.toDual ⊥), isOpen_univ,
    isCompactlyGeneratedGroup_of_continuousMulEquiv top.symm hG.1,
    isBruhatGoodSubgroup_bot_iff.mpr hG.2, bot_le⟩
  let q : a.quotient ≃* Q[γ] :=
    QuotientGroup.quotientKerEquivOfRightInverse a.val.1.subtype top.symm (fun _ ↦ rfl)
  let q' : a.quotient ≃ₜ* Q[γ] :=
    { q with
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_subtype_val
      continuous_invFun := QuotientGroup.continuous_mk.comp top.symm.continuous }
  let e : ElementaryLCAPresentation a.quotient := ⟨0, 1, 0, PUnit, q'.trans p.equiv⟩
  let J : S →ₗ[ℂ] SchwartzBruhat Q[γ] := schwartzBruhatStageInclusion a e
  have hJ := schwartzBruhatStage_isEmbedding a e
  have hs := schwartzBruhat_maxStage_surjective a (fun b ↦
    (show b.val.1 ≤ ⊤ ∧ (⊥ : Subgroup Q[γ]) ≤ OrderDual.ofDual b.val.2 from ⟨le_top, bot_le⟩)) e
  let B := ContinuousLinearEquiv.ofIsHomeomorph (LinearEquiv.ofBijective J ⟨hJ.injective, hs⟩)
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hJ, hs⟩)
  refine ⟨B.symm, fun f t ↦ ?_⟩
  have hval (s : S) : B s (QuotientGroup.mk t) = s (point ((L[t] / L[γ] : ℝ) : T)) := by
    change schwartzBruhatStageRealization a e s (QuotientGroup.mk t) = _
    rw [schwartzBruhatStageRealization_apply, dite_eq_left (Subgroup.mem_top _)]
    change s (point ((c (QuotientGroup.mk t)).toAdd)) = _
    rw [hc]
  rw [← hval, B.apply_symm_apply]

variable (A : SchwartzBruhat Q[γ] ≃L[ℂ] S)
  (hA : ∀ (f : SchwartzBruhat Q[γ]) (t : ℝ≥0ˣ),
    A f (point ((L[t] / L[γ] : ℝ) : T)) = f (QuotientGroup.mk t))

include hA

/-- Test a transported function against an elementary circle function on representatives. -/
private theorem positiveRealCyclic_eq_of_mk (f : SchwartzBruhat Q[γ]) (s : S)
    (h : ∀ t : ℝ≥0ˣ, f (QuotientGroup.mk t) = s (point ((L[t] / L[γ] : ℝ) : T))) :
    A f = s := by
  have he (t : ℝ≥0ˣ) : f (QuotientGroup.mk t) = A.symm s (QuotientGroup.mk t) := by
    let ev (v : S) := v (point ((L[t] / L[γ] : ℝ) : T))
    exact (h t).trans ((congrArg ev (A.apply_symm_apply s)).symm.trans (hA (A.symm s) t))
  have hf : f = A.symm s :=
    Subtype.ext (funext fun z ↦ QuotientGroup.induction_on (C := fun q ↦ f q = A.symm s q) z he)
  exact (congrArg A hf).trans (A.apply_symm_apply s)

/-- Paper: Equations (7.2.1.3), p. 314, and (7.4.2.5), p. 349.
In normalized logarithmic coordinates the trivial-lift exponential of §7.4
at index n is the §7.2 exponential at index −n.
Deviation: This makes the change of index between the two conventions explicit. -/
theorem modulatedCyclicExponential_positiveReal (n : ℤ) :
    A (modulatedCyclicExponential m γ identityModulation_isModulation hγ χ₀ t₀
      (positiveRealCyclic_trivialPhase γ hγ) (1, n) (fun _ ↦ rfl)) = cyclicExponential (-n) := by
  apply positiveRealCyclic_eq_of_mk γ A hA
  intro t
  change (modulatedCyclicCharacter m γ hγ χ₀ t₀ (positiveRealCyclic_trivialPhase γ hγ)
    (1, n) (fun _ ↦ rfl) (QuotientGroup.mk t) : ℂ) = _
  refine (congrArg (fun z : Circle ↦ (z : ℂ)) (modulatedCyclicCharacter_mk m γ hγ χ₀ t₀
    (positiveRealCyclic_trivialPhase γ hγ) (1, n) (fun _ ↦ rfl) t)).trans ?_
  refine Eq.trans ?_ (cyclicExponential_apply _ (NNReal.coe_lt_coe.mpr hγ) (-n) L[t]).symm
  change (↑((1 : Circle)⁻¹ * Circle.exp ((0 - 2 * Real.pi * (n : ℝ) / L[γ]) * L[t])) : ℂ) = _
  rw [inv_one, one_mul, Circle.coe_exp]
  congr 1
  push_cast
  ring

local instance instBorelSpacePositiveRealsSec4b : BorelSpace ℝ≥0ˣ :=
  borelSpace_units_of_continuousInv₀ ℝ≥0
local instance instMeasurableSpaceCyclicQuotientSec4b : MeasurableSpace Q[γ] := borel _

variable (μ₁ : Measure K) [μ₁.IsHaarMeasure]

omit hA in
/-- Transport to the circle takes quotient Haar measure to its mass times probability Haar. -/
private theorem map_haar_cyclicCoordinate {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (c : G ≃ₜ* Multiplicative T) (ν : Measure G) [ν.IsHaarMeasure] :
    ν.map (fun q ↦ (c q).toAdd) = ν univ • (AddCircle.haarAddCircle : Measure T) := by
  let ρ : Measure T := ν.map (fun q ↦ (c q).toAdd)
  have hH := c.isHaarMeasure_map ν
  have : ρ.IsAddLeftInvariant :=
    ⟨fun z ↦ map_mul_left_eq_self (ν.map c) (Multiplicative.ofAdd z)⟩
  have : IsFiniteMeasureOnCompacts ρ := hH.toIsFiniteMeasureOnCompacts
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ρ AddCircle.haarAddCircle
  have hmass := congrArg (fun η : Measure T ↦ η univ) h
  have hρ : ρ univ = ν univ := Measure.map_apply c.continuous.measurable MeasurableSet.univ
  simp only [smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one, hρ] at hmass
  rw [hmass]
  exact h

/-- Paper: Equations (7.2.1.4), p. 314, and (7.4.2.6), p. 349, and Remark 7.4.2.7, p. 349.
With the stated quotient Haar mass, the trivial-lift coefficient at index n
is the pullback of the probability Haar Fourier coefficient at index −n.
Deviation: The index change and transport between the two models are explicit. -/
theorem modulatedCyclicFourierCoeff_positiveReal (ν : Measure Q[γ]) [ν.IsHaarMeasure]
    (hν : ν univ = ENNReal.ofReal L[γ] * μ₁ univ) (n : ℤ) :
    modulatedCyclicFourierCoeff m γ identityModulation_isModulation hγ χ₀ t₀
      (positiveRealCyclic_trivialPhase γ hγ) μ₁ ν hν (1, n) (fun _ ↦ rfl) =
        (cyclicFourierCoeff (-n)).comp A.toContinuousLinearMap := by
  refine (positiveRealCyclicCoordinate γ hγ).elim fun c hc ↦ ?_
  have : BorelSpace Q[γ] := ⟨rfl⟩
  have : Subsingleton K := ⟨fun x y ↦ Subtype.ext (x.property.trans y.property.symm)⟩
  have hL : 0 < L[γ] := Real.log_pos (NNReal.coe_lt_coe.mpr hγ)
  have hμ : 0 < μ₁.real univ := measureReal_univ_pos
  have heval (s : SchwartzBruhat Q[γ]) (q : Q[γ]) : A s (point (c q).toAdd) = s q :=
    QuotientGroup.induction_on (C := fun q ↦ A s (point (c q).toAdd) = s q) q fun t ↦
      (congrArg (fun z : T ↦ A s (point z)) (hc t)).trans (hA s t)
  let v := modulatedCyclicExponential m γ identityModulation_isModulation hγ χ₀ t₀
    (positiveRealCyclic_trivialPhase γ hγ) (1, n) (fun _ ↦ rfl)
  have hv : A v = cyclicExponential (-n) := modulatedCyclicExponential_positiveReal γ hγ A hA n
  apply ContinuousLinearMap.ext
  intro f
  let F (z : T) := fourier n z * A f (point z)
  have hF (q : Q[γ]) : f q * star (v q) = F (c q).toAdd := by
    let z := (c q).toAdd
    have hexp : v q = fourier (-n) z :=
      (heval v q).symm.trans (congrArg (fun s : S ↦ s (point z)) hv)
    have hstar : star (v q) = fourier n z :=
      (congrArg star (hexp.trans fourier_neg)).trans (star_star _)
    exact (congrArg₂ (· * ·) (heval f q).symm hstar).trans (mul_comm _ _)
  have hi : (∫ q, F (c q).toAdd ∂ν) = (ν univ).toReal • ∫ z, F z ∂AddCircle.haarAddCircle := calc
    _ = ∫ z, F z ∂ν.map (fun q ↦ (c q).toAdd) :=
      (integral_map_equiv c.toHomeomorph.toMeasurableEquiv F).symm
    _ = _ := by rw [map_haar_cyclicCoordinate c ν, integral_smul_measure]
  change (L[γ] * μ₁.real univ)⁻¹ * (∫ q, f q * star (v q) ∂ν) =
    ∫ z : T, fourier (- -n) z • A f (point z) ∂AddCircle.haarAddCircle
  let mass : ℂ := (L[γ] : ℂ) * (μ₁.real univ : ℂ)
  have hm : ((ν univ).toReal : ℂ) = mass := by
    simp only [hν, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, Complex.ofReal_mul, mass,
      Measure.real]
  have hm₀ : mass ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') (Complex.ofReal_ne_zero.mpr hμ.ne')
  have hs : (∫ q, f q * star (v q) ∂ν) = mass * ∫ z, F z ∂AddCircle.haarAddCircle :=
    (integral_congr_ae (ae_of_all _ hF)).trans
      (hi.trans ((Complex.real_smul).trans (congrArg (· * _) hm)))
  have hinv : (((L[γ] * μ₁.real univ)⁻¹ : ℝ) : ℂ) = mass⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul]
  calc
    _ = mass⁻¹ * (mass * ∫ z, F z ∂AddCircle.haarAddCircle) := congrArg₂ (· * ·) hinv hs
    _ = ∫ z, F z ∂AddCircle.haarAddCircle := inv_mul_cancel_left₀ hm₀ _
    _ = _ := congrArg (fun j ↦ ∫ z : T, fourier j z • A f (point z) ∂AddCircle.haarAddCircle)
      (neg_neg n).symm

local notation "logProfiles" =>
  Exists.choose (identityModulationExponentialDecay_equiv univ ordConnected_univ univ_nonempty)

/-- Paper: Definitions 7.2.1.1, p. 314, and 7.4.2.1, p. 347.
The ordinary periodizations agree under the logarithmic identification of
the sources and the normalized logarithmic identification of the targets.
Deviation: The comparison makes the coordinate transports explicit. -/
theorem modulatedPeriodization_positiveReal (f : PositiveRealExponentialDecay univ) :
    A (modulatedPeriodization m γ identityModulation_isModulation surjective_id hγ
      (logProfiles f)) = cyclicPeriodization γ.val (NNReal.coe_lt_coe.mpr hγ) f := by
  apply positiveRealCyclic_eq_of_mk γ A hA
  intro t
  have hs := modulatedPeriodization_hasSum m γ identityModulation_isModulation surjective_id hγ
    (logProfiles f) t
  apply hs.unique
  apply (cyclicPeriodization_hasSum γ.val (NNReal.coe_lt_coe.mpr hγ) f L[t]).congr_fun
  intro n
  refine (identityModulationExponentialDecay_equiv univ ordConnected_univ univ_nonempty).choose_spec
    f (γ ^ n * t) |>.trans (congrArg f.val ?_)
  rw [Units.val_mul, NNReal.coe_mul, Real.log_mul, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
    Real.log_zpow, add_comm]
  · exact NNReal.coe_ne_zero.mpr (γ ^ n).ne_zero
  · exact NNReal.coe_ne_zero.mpr t.ne_zero

/-- Paper: Definitions 7.2.1.1, p. 314, and 7.4.2.1, p. 347.
After the same coordinate transports, trivial-character periodization is the
§7.2 periodization multiplied by the Haar mass of the trivial norm-one group.
Deviation: The comparison makes the coordinate transports and mass factor explicit. -/
theorem modulatedIsotypicPeriodization_positiveReal (f : PositiveRealExponentialDecay univ) :
    A (modulatedIsotypicPeriodization m γ identityModulation_isModulation surjective_id hγ
      μ₁ 1 (logProfiles f)) =
        (μ₁.real univ : ℂ) • cyclicPeriodization γ.val (NNReal.coe_lt_coe.mpr hγ) f := by
  let g := logProfiles f
  let P := modulatedPeriodization m γ identityModulation_isModulation surjective_id hγ g
  let mass : ℂ := μ₁.real univ
  have hP : modulatedIsotypicPeriodization m γ identityModulation_isModulation surjective_id hγ
      μ₁ 1 g = mass • P := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | _ t =>
      apply (modulatedIsotypicPeriodization_hasSum m γ identityModulation_isModulation
        surjective_id hγ μ₁ 1 g t).unique
      apply ((modulatedPeriodization_hasSum m γ identityModulation_isModulation
        surjective_id hγ g t).const_smul mass).congr_fun
      intro n
      have hk (k : K) : k.val = 1 := k.property
      change (∫ k : K, (1 : ℂ) * g.val (γ ^ n * (k.val * t)) ∂μ₁) = mass * g.val (γ ^ n * t)
      simp only [hk, one_mul, integral_const, Complex.real_smul, mass]
  exact (congrArg A hP).trans ((A.map_smul mass P).trans
    (congrArg (mass • ·) (modulatedPeriodization_positiveReal γ hγ A hA f)))

omit hA

/-- Paper: Remark 7.4.2.8, p. 350. The order-`k` logarithmic derivative seminorm
on the quotient is the unit-circle derivative seminorm divided by `(log γ)^k`. -/
def positiveRealCyclicLogSeminorm (k : ℕ) : Seminorm ℂ (SchwartzBruhat Q[γ]) :=
  let A := (positiveRealCyclicSchwartz_equiv γ hγ).choose
  let p : Seminorm ℂ S := elementarySchwartzSeminorm (0, 0, fun _ ↦ k, 0)
  (Real.toNNReal L[γ])⁻¹ ^ k • p.comp A.toLinearMap

open scoped ContDiff ENNReal

local notation "Cover" => EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)
local notation "lift" f => (fun x : ℝ ↦ f (point (x : T)))

private theorem positiveRealCyclic_cover_eq_point (xt : Cover) (a : Fin 0 → ℤ) (b : PUnit) :
    elementaryCover xt a b = point ((xt.2 0 : ℝ) : T) := by
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _))
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

private theorem positiveRealCyclic_lift_contDiff (f : S) : ContDiff ℝ ∞ (lift f) := by
  let s (x : ℝ) : Cover := (0, x • EuclideanSpace.single 0 1)
  have hs : ContDiff ℝ ∞ s := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have he (x : ℝ) : elementaryCover (s x) 0 PUnit.unit = point (x : T) := by
    rw [positiveRealCyclic_cover_eq_point]
    simp [s, PiLp.smul_apply]
  simpa only [Function.comp_def, he] using (f.property.1 0 PUnit.unit).comp hs

/-- On the one-torus the mixed partial differentiates repeatedly in its only coordinate. -/
private theorem positiveRealCyclic_partial_eq (f : S) (k : ℕ) (xt : Cover)
    (a : Fin 0 → ℤ) (b : PUnit) :
    elementaryPartial f.val 0 (fun _ ↦ k) xt a b = iteratedDeriv k (lift f) (xt.2 0) := by
  let L : Cover →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let v : Cover := (0, EuclideanSpace.single 0 1)
  let directions : List Cover := List.replicate k v
  have hdirs :
      (List.ofFn (fun j : Fin 0 ↦ List.replicate ((0 : Fin 0 → ℕ) j)
        ((EuclideanSpace.single j 1, 0) : Cover))).flatten ++
      (List.ofFn (fun j : Fin 1 ↦ List.replicate k
        ((0, EuclideanSpace.single j 1) : Cover))).flatten = directions := by
    simp [directions, v, List.ofFn_succ]
  dsimp only [elementaryPartial]
  rw [hdirs]
  simp only [positiveRealCyclic_cover_eq_point]
  change iteratedFDeriv ℝ directions.length ((lift f) ∘ L) xt directions.get = _
  rw [L.iteratedFDeriv_comp_right (positiveRealCyclic_lift_contDiff f) xt (by simp)]
  have hL : L v = 1 := by simp [L, v]
  have hget : (fun j : Fin directions.length ↦ L (directions.get j)) = fun _ ↦ 1 := by
    funext j
    simp [directions, List.get_eq_getElem, hL]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hget,
    ← iteratedDeriv_eq_iteratedFDeriv, show directions.length = k by simp [directions]]
  rfl

/-- The compact interval `[0, 1]` contains a representative for each torus point. -/
private theorem positiveRealCyclic_unitSeminorm_apply (f : S) (k : ℕ) :
    elementarySchwartzSeminorm (0, 0, fun _ ↦ k, 0) f =
      ⨆ x : Icc (0 : ℝ) 1, ‖iteratedDeriv k (lift f) x.val‖ := by
  let g (x : ℝ) := ‖iteratedDeriv k (lift f) x‖₊
  let s (x : ℝ) : Cover := (0, x • EuclideanSpace.single 0 1)
  have hs (x : ℝ) : (s x).2 0 = x := by simp [s, PiLp.smul_apply]
  have hbound : elementarySchwartzBound f.val (0, 0, fun _ ↦ k, 0) =
      ⨆ x : Icc (0 : ℝ) 1, (g x.val : ℝ≥0∞) := by
    simp only [elementarySchwartzBound, Fin.prod_univ_zero, mul_one, one_mul]
    apply le_antisymm
    · refine iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
      obtain ⟨x, hx, he⟩ := AddCircle.eq_coe_Ico ((xt.2 0 : ℝ) : T)
      have hcover : elementaryCover (s x) a b = elementaryCover xt a b := by
        rw [positiveRealCyclic_cover_eq_point, positiveRealCyclic_cover_eq_point, hs, he]
      have hd := elementaryPartial_descends f.val 0 (fun _ ↦ k) a b (f.property.1 a b)
      rw [← hd.2 (s x) xt hcover, positiveRealCyclic_partial_eq, hs]
      exact le_iSup (fun y : Icc (0 : ℝ) 1 ↦ (g y.val : ℝ≥0∞))
        ⟨x, Ico_subset_Icc_self hx⟩
    · refine iSup_le fun x ↦ ?_
      refine le_iSup_of_le (s x.val) (le_iSup_of_le 0 (le_iSup_of_le PUnit.unit ?_))
      rw [positiveRealCyclic_partial_eq, hs]
  change (elementarySchwartzBound f.val (0, 0, fun _ ↦ k, 0)).toReal = _
  rw [hbound, ENNReal.toReal_iSup (fun _ ↦ ENNReal.coe_ne_top)]
  rfl

private theorem positiveRealLogEquiv_symm_log (x : ℝ) :
    L[positiveRealLogEquiv.symm (Multiplicative.ofAdd x)] = x :=
  (positiveRealLogEquiv_apply _).symm.trans
    (congrArg Multiplicative.toAdd (positiveRealLogEquiv.apply_symm_apply _))

/-- Paper: Remark 7.4.2.8, p. 350. In the coordinate `x = log t`, the seminorm
is the supremum of the norm of the periodic lift's `k`th derivative on `[0, log γ]`. -/
theorem positiveRealCyclicLogSeminorm_apply (k : ℕ) (f : SchwartzBruhat Q[γ]) :
    positiveRealCyclicLogSeminorm γ hγ k f =
      ⨆ x : Icc (0 : ℝ) L[γ], ‖iteratedDeriv k (fun y : ℝ ↦
        f (QuotientGroup.mk (positiveRealLogEquiv.symm (Multiplicative.ofAdd y)))) x.val‖ := by
  let A := (positiveRealCyclicSchwartz_equiv γ hγ).choose
  let u : ℝ → ℂ := lift (A f)
  have hL : 0 < L[γ] := Real.log_pos (NNReal.coe_lt_coe.mpr hγ)
  have hinv : 0 ≤ L[γ]⁻¹ := inv_nonneg.mpr hL.le
  have hlift : (fun y : ℝ ↦
      f (QuotientGroup.mk (positiveRealLogEquiv.symm (Multiplicative.ofAdd y)))) =
        (fun y : ℝ ↦ u (L[γ]⁻¹ * y)) := by
    funext y
    have h := (positiveRealCyclicSchwartz_equiv γ hγ).choose_spec f
      (positiveRealLogEquiv.symm (Multiplicative.ofAdd y))
    simpa only [u, A, positiveRealLogEquiv_symm_log, div_eq_inv_mul] using h.symm
  have hu : ContDiff ℝ k u :=
    (positiveRealCyclic_lift_contDiff (A f)).of_le (by simp)
  rw [hlift, iteratedDeriv_comp_const_smul hu]
  change (↑((Real.toNNReal L[γ])⁻¹ ^ k) : ℝ) *
      elementarySchwartzSeminorm (0, 0, fun _ ↦ k, 0) (A f) = _
  simp only [NNReal.coe_pow, NNReal.coe_inv, Real.coe_toNNReal _ hL.le, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hinv k),
    positiveRealCyclic_unitSeminorm_apply, Real.mul_iSup_of_nonneg (pow_nonneg hinv k)]
  let scale (x : Icc (0 : ℝ) L[γ]) : Icc (0 : ℝ) 1 :=
    ⟨L[γ]⁻¹ * x.val, mul_nonneg hinv x.property.1,
      (mul_le_mul_of_nonneg_left x.property.2 hinv).trans_eq (inv_mul_cancel₀ hL.ne')⟩
  have hscale : Surjective scale := by
    intro y
    refine ⟨⟨L[γ] * y.val, mul_nonneg hL.le y.property.1,
      (mul_le_mul_of_nonneg_left y.property.2 hL.le).trans_eq (mul_one _)⟩, ?_⟩
    apply Subtype.ext
    exact inv_mul_cancel_left₀ hL.ne' _
  let g (x : Icc (0 : ℝ) 1) := L[γ]⁻¹ ^ k * ‖iteratedDeriv k u x.val‖
  exact congrArg sSup (hscale.range_comp g).symm

/-- Paper: Remark 7.4.2.8, p. 350. The logarithmic derivative seminorms generate
the Schwartz topology on the positive-real cyclic quotient. -/
theorem positiveRealCyclicLogSeminorm_withSeminorms :
    WithSeminorms (positiveRealCyclicLogSeminorm γ hγ) := by
  let e : ℕ ≃ ElementarySchwartzIndex 0 1 0 :=
    { toFun := fun k ↦ (0, 0, fun _ ↦ k, 0)
      invFun := fun i ↦ i.2.2.1 0
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨a, b, c, d⟩
        have ha : a = 0 := Subsingleton.elim _ _
        have hb : b = 0 := Subsingleton.elim _ _
        have hc : (fun _ : Fin 1 ↦ c 0) = c :=
          funext fun j ↦ congrArg c (Subsingleton.elim 0 j)
        have hd : d = 0 := Subsingleton.elim _ _
        simp only [ha, hb, hc, hd] }
  let p : SeminormFamily ℂ S (ElementarySchwartzIndex 0 1 0) := elementarySchwartzSeminorm
  let A := (positiveRealCyclicSchwartz_equiv γ hγ).choose
  let q := SeminormFamily.comp (p ∘ e) A.toLinearMap
  have hp : WithSeminorms p := elementarySchwartz_withSeminorms
  have hA : Topology.IsInducing A.toLinearMap := A.toHomeomorph.isInducing
  have hq : WithSeminorms q := hA.withSeminorms (hp.congr_equiv e)
  let c (k : ℕ) : ℝ≥0 := (Real.toNNReal L[γ])⁻¹ ^ k
  have hL : 0 < L[γ] := Real.log_pos (NNReal.coe_lt_coe.mpr hγ)
  have hc (k : ℕ) : c k ≠ 0 := pow_ne_zero k (inv_ne_zero (Real.toNNReal_pos.mpr hL).ne')
  have hdef (k : ℕ) : positiveRealCyclicLogSeminorm γ hγ k = c k • q k := rfl
  refine hq.congr ?_ ?_
  · intro k
    use {k}, c k
    rw [Seminorm.comp_id, Finset.sup_singleton, hdef]
  · intro k
    use {k}, (c k)⁻¹
    rw [Seminorm.comp_id, Finset.sup_singleton, hdef, smul_smul, inv_mul_cancel₀ (hc k), one_smul]

/-- Paper: Remark 7.4.2.8, p. 350. The order-`k` seminorm of the trivial-lift
character at frequency `n` equals `(2π |n| / log γ)^k`, including value one at order zero. -/
theorem positiveRealCyclicLogSeminorm_exponential (k : ℕ) (n : ℤ) :
    positiveRealCyclicLogSeminorm γ hγ k
        (modulatedCyclicExponential m γ identityModulation_isModulation hγ χ₀ t₀
          (positiveRealCyclic_trivialPhase γ hγ) (1, n) (fun _ ↦ rfl)) =
      (2 * Real.pi * |(n : ℝ)| / L[γ]) ^ k := by
  let v := modulatedCyclicExponential m γ identityModulation_isModulation hγ χ₀ t₀
    (positiveRealCyclic_trivialPhase γ hγ) (1, n) (fun _ ↦ rfl)
  let F (x : ℝ) : ℂ := fourier (-n) (x : AddCircle L[γ])
  have hv : (fun x : ℝ ↦ v (QuotientGroup.mk
      (positiveRealLogEquiv.symm (Multiplicative.ofAdd x)))) = F := by
    funext x
    let t := positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
    refine (congrArg (fun z : Circle ↦ (z : ℂ)) (modulatedCyclicCharacter_mk m γ hγ χ₀ t₀
      (positiveRealCyclic_trivialPhase γ hγ) (1, n) (fun _ ↦ rfl) t)).trans ?_
    change (↑((1 : Circle)⁻¹ * Circle.exp ((0 - 2 * Real.pi * (n : ℝ) / L[γ]) * L[t])) : ℂ) =
      fourier (-n) (x : AddCircle L[γ])
    rw [show L[t] = x from positiveRealLogEquiv_symm_log x,
      inv_one, one_mul, Circle.coe_exp, fourier_coe_apply]
    congr 1
    push_cast
    ring
  let frequency : ℂ := 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) / L[γ]
  have hd : iteratedDeriv k F = fun x ↦ frequency ^ k * F x := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h : HasDerivAt F (frequency * F x) x := hasDerivAt_fourier L[γ] (-n) x
      rw [(h.const_mul (frequency ^ j)).deriv, pow_succ, mul_assoc]
  have hL : 0 < L[γ] := Real.log_pos (NNReal.coe_lt_coe.mpr hγ)
  have hfreq : ‖frequency‖ = 2 * Real.pi * |(n : ℝ)| / L[γ] := by
    simp [frequency, Complex.norm_intCast, abs_of_pos Real.pi_pos, abs_of_pos hL]
  have hF (x : ℝ) : ‖F x‖ = 1 := by
    change ‖fourier (-n) (x : AddCircle L[γ])‖ = 1
    rw [fourier_apply, Circle.norm_coe]
  have : Nonempty (Icc (0 : ℝ) L[γ]) := ⟨⟨0, le_rfl, hL.le⟩⟩
  rw [positiveRealCyclicLogSeminorm_apply]
  change (⨆ x : Icc (0 : ℝ) L[γ], ‖iteratedDeriv k (fun y ↦ v (QuotientGroup.mk
    (positiveRealLogEquiv.symm (Multiplicative.ofAdd y)))) x.val‖) = _
  simp only [hv, hd, norm_mul, norm_pow, hfreq, hF, mul_one, ciSup_const]

end PositiveReal

end RiemannMasullo
