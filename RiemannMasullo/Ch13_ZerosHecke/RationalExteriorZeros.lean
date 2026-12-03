module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.Ch13_ZerosHecke.Targets

/-! # The exterior zeros over ℚ and Dirichlet GRH

`traceFormula_exteriorZeros` (Theorem 12.5.1.1, pp. 519–520) is a recorded gap: for a test
vanishing on the norm-one classes, the zero terms outside an open strip of positive half-width
sum to zero. This file states, for F = ℚ, that this cancellation holds exactly when Dirichlet
GRH holds, in the form of the target `DirichletLNonvanishingRightOfHalf` (`Statements.lean`),
together with the classification of the characters involved by primitive Dirichlet characters.
-/

@[expose] public noncomputable section

open NumberFieldKB.Chebotarev.RatIdele NumberField
open Filter Function IsDedekindDomain MeasureTheory Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

local notation "Cℚ" => IdeleClassGroup (𝓞 ℚ) ℚ

/-! ### Congruence quotients of the rational idele class group -/

private def classResidue (N : ℕ) [NeZero N] : Cℚ →* (ZMod N)ˣ :=
  QuotientGroup.lift _ (resMod N).toHomUnits (by
    rintro _ ⟨a, rfl⟩
    exact Units.ext (resMod_diag N a))

private theorem continuous_classResidue (N : ℕ) [NeZero N] : Continuous (classResidue N) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  change Continuous (resMod N).toHomUnits
  apply continuous_of_continuousAt_one
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_resMod_eq_one N] with x hx
  exact Units.ext (by simpa using hx.symm)

private theorem resMod_eq_nat_iff (N : ℕ) [NeZero N] (x : IdQ) (a : ℕ) :
    resMod N x = a ↔ ∀ p : N.primeFactors,
      redP p.val (Nat.prime_of_mem_primeFactors p.property) (N.factorization p)
        (compV (placeP N p) (unitPart x)).val = a := by
  rw [← (ZMod.equivPi N (NeZero.ne N)).injective.eq_iff, resMod_apply, resModFun,
    RingEquiv.apply_symm_apply, map_natCast, funext_iff]
  rfl

private theorem classResidue_reduce {d N : ℕ} [NeZero d] [NeZero N] (hd : d ∣ N) (c : Cℚ) :
    ZMod.unitsMap hd (classResidue N c) = classResidue d c := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  apply Units.ext
  change ZMod.castHom hd (ZMod d) (resMod N x) = resMod d x
  let a := (resMod N x).val
  have ha : (a : ZMod N) = resMod N x := ZMod.natCast_zmod_val _
  rw [← ha, map_natCast, eq_comm, resMod_eq_nat_iff]
  intro p
  let q : N.primeFactors := ⟨p, Nat.primeFactors_mono hd (NeZero.ne N) p.property⟩
  have hq := (resMod_eq_nat_iff N x a).mp ha.symm q
  have hp := Nat.prime_of_mem_primeFactors p.property
  let : Fact p.val.Prime := ⟨hp⟩
  have he := (Nat.factorization_le_iff_dvd (NeZero.ne d) (NeZero.ne N)).mpr hd p.val
  let r := ZMod.castHom (pow_dvd_pow p.val he) (ZMod (p.val ^ d.factorization p.val))
  have h := congrArg r hq
  rw [map_natCast] at h
  rw [redP_of_le (valued_unitPart _ _).le] at h ⊢
  exact (PadicInt.cast_toZModPow (d.factorization p) (N.factorization p) he _).symm.trans h

private theorem unitPart_of_integral {x : IdQ} (hpos : 0 < realPart x)
    (u : (v : Pl) → (v.adicCompletionIntegers ℚ)ˣ)
    (hu : ∀ v, (compV v x).val = (u v).val.val) : unitPart x = x := by
  have hr := ratPart_eq_one_of hpos (fun v ↦ by
    change (compV v x).val ∈ _ ∧ (compV v x⁻¹).val ∈ _
    refine ⟨hu v ▸ (u v).val.property, ?_⟩
    change Valued.v (compV v x⁻¹).val ≤ 1
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hu,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp (u v).isUnit, inv_one])
  simp [unitPart_apply, hr]

private theorem local_nat_unit (v : Pl) (a : ℕ) (h : ¬pr v ∣ a) :
    IsUnit (a : v.adicCompletionIntegers ℚ) := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v (a : v.adicCompletion ℚ) = 1
  rw [← Rat.cast_natCast, valued_ratCast,
    show (a : ℚ) = algebraMap (𝓞 ℚ) ℚ (a : 𝓞 ℚ) by simp,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff,
    natCast_mem_asIdeal_iff]
  exact h

private theorem classResidue_surjective (N : ℕ) [NeZero N] : Surjective (classResidue N) := by
  classical
  intro b
  let a := b.val.val
  have ha : (a : ZMod N) = b.val := ZMod.natCast_zmod_val _
  have hc := (ZMod.isUnit_iff_coprime a N).mp (ha ▸ b.isUnit)
  let u (v : Pl) : (v.adicCompletionIntegers ℚ)ˣ :=
    if h : ¬pr v ∣ a then (local_nat_unit v a h).unit else 1
  obtain ⟨e, he⟩ := ratIdeleClassGroup_decomposition
  obtain ⟨g, hinf, hfin, _⟩ := he 1 u
  have hpos : 0 < realPart g := by
    change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal _ _
    rw [hinf]
    norm_num
  refine ⟨QuotientGroup.mk g, Units.ext ?_⟩
  change resMod N g = b.val
  rw [← ha, resMod_eq_nat_iff]
  intro p
  have hdiv := Nat.dvd_of_mem_primeFactors p.property
  have hnd := (Nat.prime_of_mem_primeFactors p.property).coprime_iff_not_dvd.mp
    (hc.symm.coprime_dvd_left hdiv)
  have hu : ¬pr (placeP N p) ∣ a := by rwa [pr_placeOf]
  rw [unitPart_of_integral hpos u hfin, coe_compV, hfin]
  simpa [u, hu] using redP_natCast (p := p.val) (hp := Nat.prime_of_mem_primeFactors p.property)
    (e := N.factorization p.val) a

private theorem local_eq_one_of_residues (p : ℕ) (hp : p.Prime) (u : (Op p hp)ˣ)
    (h : ∀ n : ℕ, redP p hp n u.val.val = 1) : u = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let e := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, hp⟩ : Nat.Primes)).symm
  apply Units.ext
  apply e.injective
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change PadicInt.toZModPow n (e u.val) = PadicInt.toZModPow n (e 1)
  rw [map_one, map_one]
  exact (redP_of_le (p := p) (hp := hp) (e := n) u.val.property).symm.trans (h n)

private theorem norm_residues_separate {c : Cℚ} (hn : ideleClassNorm ℚ c = 1)
    (h : ∀ (N : ℕ) [NeZero N], classResidue N c = 1) : c = 1 := by
  obtain ⟨e, he⟩ := ratIdeleClassGroup_decomposition
  obtain ⟨⟨t, u⟩, rfl⟩ := e.surjective c
  obtain ⟨g, hinf, hfin, hg⟩ := he t u
  have hpos : 0 < realPart g := by
    change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal _ _
    rw [hinf]
    exact_mod_cast Units.zero_lt t
  -- The residue at each prime power recovers one reduction of the corresponding local unit.
  have hu : u = 1 := by
    funext v
    obtain ⟨p, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
    apply local_eq_one_of_residues p.val p.property
    intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      let N := p.val ^ (n + 1)
      let : NeZero N := ⟨pow_ne_zero _ p.property.ne_zero⟩
      have hN := congrArg Units.val (h N)
      rw [hg] at hN
      change resMod N g = 1 at hN
      have hprime : p.val ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨p.property, dvd_pow_self _ (by omega), NeZero.ne N⟩
      have hr := (resMod_eq_nat_iff N g 1).mp (by simpa using hN) ⟨p.val, hprime⟩
      rw [unitPart_of_integral hpos u hfin, coe_compV, hfin] at hr
      have hexp : N.factorization p.val = n + 1 := Nat.factorization_pow_self p.property
      rw [hexp] at hr
      simp only [Nat.cast_one, placeP, placeOf] at hr
      convert! hr using 1
  subst u
  rw [hg] at hn
  change ideleNorm ℚ g = 1 at hn
  have hnorm := ((ideleNorm_spec ℚ).1 g).2
  have hf (v : Pl) : g.val.2 v = 1 := hfin v
  have hreal := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
    Rat.isReal_infinitePlace).norm_map_of_map_zero (map_zero _) (g.val.1 Rat.infinitePlace)
  rw [hinf] at hreal
  rw [hn, Fintype.prod_subsingleton _ Rat.infinitePlace] at hnorm
  simp only [hf, norm_one, finprod_one, mul_one, ← hreal, InfinitePlace.mult,
    Rat.isReal_infinitePlace, ↓reduceIte, pow_one, Real.norm_eq_abs] at hnorm
  have ht : t = 1 :=
    Units.ext (NNReal.coe_injective ((abs_of_nonneg t.val.2).symm.trans hnorm.symm))
  rw [ht]
  exact map_one e

private theorem nnrealUnit_root (t : ℝ≥0ˣ) {n : ℕ} (hn : 0 < n) :
    ∃ u : ℝ≥0ˣ, u ^ n = t :=
  ⟨Units.map (NNReal.rpowMonoidHom (n : ℝ)⁻¹) t,
    Units.ext (NNReal.rpow_inv_natCast_pow t.val hn.ne')⟩

private theorem exists_congruence_kernel (ψ : PontryaginDual Cℚ) :
    ∃ (N : ℕ) (_ : NeZero N), (ideleClassNorm ℚ).ker ⊓ (classResidue N).ker ≤ ψ.toMonoidHom.ker := by
  let K (n : ℕ+) := (ideleClassNorm ℚ).ker ⊓ (classResidue n.val).ker
  have shrink {a b : ℕ+} (hd : a.val ∣ b.val) : K b ≤ K a := by
    rintro x ⟨hn, hr⟩
    refine ⟨hn, ?_⟩
    change classResidue a.val x = 1
    rw [← classResidue_reduce hd, MonoidHom.mem_ker.mp hr, map_one]
  have hdir : Directed (· ⊇ ·) (fun n : ℕ+ ↦ (K n : Set Cℚ)) := fun a b ↦
    ⟨a * b, shrink (dvd_mul_right _ _), shrink (dvd_mul_left _ _)⟩
  have hclosed (n : ℕ+) : IsClosed ((classResidue n.val).ker : Set Cℚ) :=
    isClosed_singleton.preimage (continuous_classResidue n.val)
  have hk : IsCompact ((ideleClassNorm ℚ).ker : Set Cℚ) :=
    (isProperMap_ideleClassNorm ℚ).isCompact_preimage (isCompact_singleton (x := 1))
  have hc : IsClosed ((ideleClassNorm ℚ).ker : Set Cℚ) :=
    isClosed_singleton.preimage (isProperMap_ideleClassNorm ℚ).continuous
  have hinter : (⋂ n : ℕ+, (K n : Set Cℚ)) = {1} := by
    ext x
    constructor
    · intro hx
      have hall := mem_iInter.mp hx
      exact norm_residues_separate (hall 1).1 (fun N _ ↦ (hall ⟨N, NeZero.pos N⟩).2)
    · rintro rfl
      exact mem_iInter.mpr fun n ↦ (K n).one_mem
  let A := Circle.centeredArc (Real.pi / 2)
  have hA : A ∈ 𝓝 (1 : Circle) := by
    simpa [A] using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  have hW : ψ ⁻¹' A ∈ 𝓝ˢ (⋂ n : ℕ+, (K n : Set Cℚ)) := by
    rw [hinter, nhdsSet_singleton]
    exact ψ.continuous.continuousAt.preimage_mem_nhds (show A ∈ 𝓝 (ψ 1) by rwa [map_one])
  -- A compact decreasing family with intersection {1} eventually lies in the half-circle.
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hdir
    (fun n ↦ hk.inter_right (hclosed n)) (fun n ↦ hc.inter (hclosed n)) hW
  refine ⟨n.val, inferInstance, fun x hx ↦ ?_⟩
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro k _
  rw [← map_pow]
  exact hn ((K n).pow_mem hx k)

private theorem exists_residue_character (τ : ℝ≥0ˣ →ₜ* Cℚ)
    (hτ : RightInverse τ (ideleClassNorm ℚ)) (ψ : PontryaginDual Cℚ)
    (hψ : ∀ t, ψ (τ t) = 1) :
    ∃ (N : ℕ) (_ : NeZero N) (f : (ZMod N)ˣ →* Circle),
      ∀ x : Cℚ, f (classResidue N x) = ψ x := by
  obtain ⟨N, hN, h⟩ := exists_congruence_kernel ψ
  have hτr (t : ℝ≥0ˣ) : classResidue N (τ t) = 1 := by
    obtain ⟨u, rfl⟩ := nnrealUnit_root t (Fintype.card_pos (α := (ZMod N)ˣ))
    rw [map_pow, map_pow, pow_card_eq_one]
  have hker : (classResidue N).ker ≤ ψ.toMonoidHom.ker := by
    intro x hx
    let t := ideleClassNorm ℚ x
    have hz : x / τ t ∈ (ideleClassNorm ℚ).ker ⊓ (classResidue N).ker := by
      constructor
      · apply MonoidHom.mem_ker.mpr
        rw [map_div, hτ t]
        exact div_self' t
      · apply MonoidHom.mem_ker.mpr
        rwa [map_div, hτr t, div_one]
    have hv := MonoidHom.mem_ker.mp (h hz)
    change ψ (x / τ t) = 1 at hv
    change ψ x = 1
    simpa only [map_div, hψ, div_one] using hv
  let f := (classResidue N).liftOfSurjective (classResidue_surjective N) ⟨ψ.toMonoidHom, hker⟩
  exact ⟨N, hN, f, fun x ↦ MonoidHom.liftOfRightInverse_comp_apply ..⟩

/-- A unitary character of the rational idele class group that is trivial on a norm section
comes from a primitive Dirichlet character with the same finite L-function on `Re s > 1`. -/
theorem exists_primitive_finiteHeckeL_eq_of_trivial_on_section (τ : ℝ≥0ˣ →ₜ* Cℚ)
    (hτ : Function.RightInverse τ (ideleClassNorm ℚ)) (ψ : PontryaginDual Cℚ)
    (hψ : ∀ t : ℝ≥0ˣ, ψ (τ t) = 1) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N), χ.IsPrimitive ∧
      ∀ s : ℂ, ∀ hs : 1 < s.re, finiteHeckeL ψ ⟨s, hs⟩ = LSeries (χ ·) s := by
  obtain ⟨N, hN, f, hf⟩ := exists_residue_character τ hτ ψ hψ
  let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (Circle.toUnits.comp f)⁻¹
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨η, _, hη, hL⟩ := DirichletCharacter.IsPrimitive.exists_finiteHeckeL_eq_with_values
    χ.primitiveCharacter_isPrimitive
  suffices h : η = ψ from
    ⟨χ.conductor, inferInstance, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, h ▸ hL⟩
  ext1 c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  apply Circle.ext
  rw [hη, coe_ideleChar]
  let c : Cℚ := QuotientGroup.mk x
  change ((χ.primitiveCharacter.toUnitHom (classResidue χ.conductor c) : ℂˣ) : ℂ)⁻¹ = ψ c
  rw [← classResidue_reduce χ.conductor_dvd_level]
  have hc := congrArg (fun ξ : DirichletCharacter ℂ N ↦ ξ.toUnitHom)
    χ.changeLevel_primitiveCharacter
  rw [DirichletCharacter.changeLevel_toUnitHom] at hc
  change ((((χ.primitiveCharacter.toUnitHom.comp (ZMod.unitsMap χ.conductor_dvd_level))
    (classResidue N c)) : ℂˣ) : ℂ)⁻¹ = _
  rw [hc, MulChar.coe_toUnitHom, MulChar.ofUnitHom_coe]
  change (((f (classResidue N c) : Circle) : ℂ)⁻¹)⁻¹ = _
  rw [inv_inv, hf]

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b

local notation "C₁" => (ideleClassNorm ℚ).ker
local notation "μℚ" => ideleClassTamagawaMeasure ℚ
local notation "mℚ" =>
  (⟨ideleClassNorm ℚ, (isProperMap_ideleClassNorm ℚ).continuous⟩ : Cℚ →ₜ* ℝ≥0ˣ)
local notation "hmℚ" => (⟨isProperMap_ideleClassNorm ℚ, ideleClassNorm_ne_one (F := ℚ)⟩ :
  IsModulation mℚ)
local notation "M(" φ ", " c ")" =>
  modulatedFourierMellin mℚ univ hmℚ μℚ (φ : BruhatCompactSupport Cℚ).val c
local notation "twist(" χ ", " s ")" => ideleClassNormTwist (F := ℚ) χ s
local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := ℚ) χ) univ s
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * M(φ, twist((z).val.1.val, (z).val.2 - 1 / 2))
local notation "exteriorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual Cℚ // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}

/- `DirichletGRH` abbreviates the statement of `DirichletLNonvanishingRightOfHalf`
(`Statements.lean`), which a module cannot import. -/
local notation "DirichletGRH" =>
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)

/-! ### Transfer of zeros between the completed Hecke and Dirichlet L-functions -/

private theorem finiteOrder_trivial_on_section (ψ : PontryaginDual Cℚ) (hψ : IsOfFinOrder ψ)
    (τ : ℝ≥0ˣ →ₜ* Cℚ) (t : ℝ≥0ˣ) : ψ (τ t) = 1 := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hψ
  obtain ⟨u, rfl⟩ := nnrealUnit_root t hn
  rw [map_pow, map_pow]
  exact (ContinuousMonoidHom.pow_apply (ψ : Cℚ →ₜ* Circle) n (τ u)).symm.trans
    (congrArg (fun f : PontryaginDual Cℚ ↦ f (τ u)) hp)

private theorem completed_divisor_pos (ψ : PontryaginDual Cℚ) (s : ℂ) :
    0 < ord(ψ, s) ↔ 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) s := by
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec ψ
  have h₂ : meromorphicOrderAt (continuedCompletedHeckeL ψ) 2 ≠ ⊤ := by
    intro h
    have hz : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) 2 := by simp [h]
    have := completedHeckeL_continuation_zeros ψ _ hL heq (by norm_num : 0 < (2 : ℂ).re) hz
    norm_num at this
  have hs := hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ s) h₂
  rw [MeromorphicOn.divisor_apply hL.meromorphicOn (mem_univ s),
    ← WithTop.coe_lt_coe (α := ℤ), WithTop.coe_untop₀_of_ne_top hs]
  rfl

private theorem comparison_order {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (ψ : PontryaginDual Cℚ)
    (h : ∀ z : ℂ, ∀ hz : 1 < z.re, finiteHeckeL ψ ⟨z, hz⟩ = LSeries (χ ·) z)
    {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt (DirichletCharacter.LFunction χ) s =
      meromorphicOrderAt (continuedCompletedHeckeL ψ) s :=
  meromorphicOrderAt_finiteHeckeL_continuation ψ (meromorphic_dirichletLFunction χ)
    (fun z ↦ (χ.LFunction_eq_LSeries z.property).trans (h z z.property).symm) hs

private theorem analytic_dirichlet_off_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {1}ᶜ :=
    fun z hz ↦ (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hs)

private theorem re_le_half_of_dirichletGRH (hGRH : DirichletGRH)
    (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (ψ : PontryaginDual Cℚ) (hψ : ∀ t, ψ (τ t) = 1) {s : ℂ}
    (hz : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) s) : s.re ≤ 1 / 2 := by
  by_contra! hs
  have hs₀ : 0 < s.re := lt_trans (by norm_num) hs
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec ψ
  have hs₁ := completedHeckeL_continuation_zeros ψ _ hL heq hs₀ hz
  have hne : s ≠ 1 := fun h ↦ by simp [h] at hs₁
  obtain ⟨N, hN, χ, _, hχ⟩ := exists_primitive_finiteHeckeL_eq_of_trivial_on_section τ hτ ψ hψ
  rw [← comparison_order χ ψ hχ hs₀] at hz
  have ha := analytic_dirichlet_off_one χ hne
  exact hz.ne' (ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    (hGRH N χ s hs (.inr hne)))

private theorem reflected_order (ψ : PontryaginDual Cℚ) (s : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL ψ⁻¹) (1 - s) =
      meromorphicOrderAt (continuedCompletedHeckeL ψ) s := by
  obtain ⟨hL, h⟩ := continuedCompletedHeckeL_spec ψ
  obtain ⟨hD, h'⟩ := continuedCompletedHeckeL_spec ψ⁻¹
  obtain ⟨ε, hε, hu, hfe⟩ := completedHeckeL_continuation_functionalEquation ψ _ _ hL h hD h'
  calc
    _ = meromorphicOrderAt ((continuedCompletedHeckeL ψ⁻¹) ∘ (fun z : ℂ ↦ 1 - z)) s :=
      (meromorphicOrderAt_comp_of_deriv_ne_zero (f := continuedCompletedHeckeL ψ⁻¹)
        (show AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s by fun_prop)
        (show deriv (fun z : ℂ ↦ 1 - z) s ≠ 0 by simp)).symm
    _ = _ := by rw [show (continuedCompletedHeckeL ψ⁻¹) ∘ (fun z : ℂ ↦ 1 - z) =
        ε * continuedCompletedHeckeL ψ from funext hfe,
        meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt s) (hu s)]

private theorem grh_of_empty_reciprocal (τ : ℝ≥0ˣ →ₜ* Cℚ)
    (hempty : ∀ n : ℕ, IsEmpty exteriorZeros(τ, (1 / (n + 1 : ℝ)))) : DirichletGRH := by
  intro N _ χ s hs hreg
  by_cases h₁ : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re hreg h₁
  have hne : s ≠ 1 := fun h ↦ by simp [h] at h₁
  have hs₀ : 0 < s.re := lt_trans (by norm_num) hs
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ξ := χ.primitiveCharacter
  intro hz
  rw [← χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ξ (.inr hne)] at hz
  obtain hξ | hf := mul_eq_zero.mp hz
  · obtain ⟨ψ, hψ, hL⟩ := DirichletCharacter.IsPrimitive.exists_finiteHeckeL_eq
      χ.primitiveCharacter_isPrimitive
    have ha := analytic_dirichlet_off_one ξ hne
    have ho := lt_of_le_of_ne ha.meromorphicOrderAt_nonneg fun he ↦
      ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp he.symm hξ
    rw [comparison_order ξ ψ hL hs₀] at ho
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
    exact (hempty n).false ⟨(⟨ψ, finiteOrder_trivial_on_section ψ hψ τ⟩, s),
      (completed_divisor_pos ψ s).mpr ho, hn.le.trans (le_abs_self _)⟩
  · obtain ⟨p, hp, hpz⟩ := Finset.prod_eq_zero_iff.mp hf
    exact hs₀.ne' (dirichletEulerFactor_zero_re_eq_zero ξ (Nat.prime_of_mem_primeFactors hp) hpz)

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Over ℚ, for every norm section, positive half-width
and test vanishing on the norm-one classes, the exterior zero terms sum to zero, assuming
Dirichlet GRH.
Deviation: Only F = ℚ, and Dirichlet GRH (the statement of `DirichletLNonvanishingRightOfHalf`)
is a hypothesis. The printed argument claims the cancellation unconditionally; it is the recorded
gap `traceFormula_exteriorZeros`. -/
theorem traceFormula_exteriorZeros_rat_of_dirichletGRH (hGRH : DirichletGRH)
    (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ))
    (φ : BruhatCompactSupport Cℚ) (hφ : ∀ g : C₁, φ.val g = 0) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0 := by
  apply (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr _ φ hφ
  constructor
  rintro ⟨⟨⟨ψ, hψ⟩, s⟩, hz, hw⟩
  have ho := (completed_divisor_pos ψ s).mp hz
  have hu := re_le_half_of_dirichletGRH hGRH τ hτ ψ hψ ho
  have hd := re_le_half_of_dirichletGRH hGRH τ hτ ψ⁻¹
    (fun t ↦ by
      change (ψ (τ t))⁻¹ = 1
      rw [hψ, inv_one])
    ((reflected_order ψ s).symm ▸ ho)
  rw [Complex.sub_re, Complex.one_re] at hd
  change α ≤ |s.re - 1 / 2| at hw
  rw [show s.re = 1 / 2 by linarith, sub_self, abs_zero] at hw
  exact hα.not_ge hw

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Over ℚ, the exterior-zero cancellation for every norm
section, positive half-width and test vanishing on the norm-one classes implies Dirichlet GRH.
Deviation: Only F = ℚ. This is the converse of `traceFormula_exteriorZeros_rat_of_dirichletGRH`:
any proof of the gap over ℚ proves the statement of `DirichletLNonvanishingRightOfHalf`. -/
theorem dirichletGRH_of_traceFormula_exteriorZeros_rat
    (hgap : ∀ (τ : ℝ≥0ˣ →ₜ* Cℚ) (_ : RightInverse τ (ideleClassNorm ℚ))
      (φ : BruhatCompactSupport Cℚ) (_ : ∀ g : C₁, φ.val g = 0) (α : ℝ) (_ : 0 < α),
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) :
    DirichletGRH := by
  let q : IdQ →ₜ* Cℚ := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ := q.comp ⟨ratIdeleNormSection, ratIdeleNormSection_continuous⟩
  have hτ : RightInverse τ (ideleClassNorm ℚ) := ratIdeleNormSection_class_rightInverse
  apply grh_of_empty_reciprocal τ
  intro n
  exact (hasSum_exteriorZeros_iff_isEmpty τ hτ _).mp
    (fun φ hφ ↦ hgap τ hτ φ hφ _ (by positivity))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Over ℚ, the exterior-zero cancellation of
`traceFormula_exteriorZeros`, with its quantifiers over norm sections, positive half-widths and
tests vanishing on the norm-one classes, holds exactly when Dirichlet GRH holds.
Deviation: Only F = ℚ. The right side is the statement of `DirichletLNonvanishingRightOfHalf`. -/
theorem traceFormula_exteriorZeros_rat_iff_dirichletGRH :
    (∀ (τ : ℝ≥0ˣ →ₜ* Cℚ) (_ : RightInverse τ (ideleClassNorm ℚ))
      (φ : BruhatCompactSupport Cℚ) (_ : ∀ g : C₁, φ.val g = 0) (α : ℝ) (_ : 0 < α),
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔ DirichletGRH := by
  exact ⟨dirichletGRH_of_traceFormula_exteriorZeros_rat,
    fun h τ hτ φ hφ _ hα ↦ traceFormula_exteriorZeros_rat_of_dirichletGRH h τ hτ φ hφ hα⟩

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Over ℚ, for one fixed norm section, the exterior-zero
cancellation at the half-widths `1/(n+1)` for every test vanishing on the norm-one classes holds
exactly when Dirichlet GRH holds.
Deviation: Only F = ℚ, one section and countably many widths. The right side is the statement of
`DirichletLNonvanishingRightOfHalf`. -/
theorem traceFormula_exteriorZeros_rat_reciprocalWidths_iff_dirichletGRH
    (τ : ℝ≥0ˣ →ₜ* Cℚ)
    (hτ : RightInverse τ (ideleClassNorm ℚ)) :
    (∀ (n : ℕ) (φ : BruhatCompactSupport Cℚ), (∀ g : C₁, φ.val g = 0) →
      HasSum (fun z : exteriorZeros(τ, (1 / (n + 1 : ℝ))) ↦ zeroTerm(φ, z)) 0) ↔
      DirichletGRH := by
  exact ⟨fun h ↦ grh_of_empty_reciprocal τ
    (fun n ↦ (hasSum_exteriorZeros_iff_isEmpty τ hτ _).mp (h n)),
    fun h n φ hφ ↦ traceFormula_exteriorZeros_rat_of_dirichletGRH h τ hτ φ hφ (by positivity)⟩

end RiemannMasullo
