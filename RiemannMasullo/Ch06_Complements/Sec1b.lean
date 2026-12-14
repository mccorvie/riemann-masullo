module

public import RiemannMasullo.Ch06_Complements.Sec1a

import RiemannMasullo.Ch03_IdelicZeta.Sec3_RhoGrowth
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.UniformReflectedRatio
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Basic
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Completion
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup

/-! # Uniform multiplier bounds and chart maps

Masullo, §6.1, pp. 293–297. -/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set Topology UniformSpace
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "Ω" => PontryaginDual (sIdeleQuotientNorm F S).ker

local notation "I₊" => Ioi (0 : ℝ)

local notation "chart(" B ")" => Completion (InductiveTensor (SchwartzBruhat Ω) (SchwartzBergman B))

local notation "surjₛ" => (sIdeleQuotientNormSection_rightInverse F S).surjective
local notation "modₛ" => (show IsModulation mₛ from
  ⟨isProperMap_sIdeleQuotientNorm F S, (surjₛ).exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩)
local notation "coord(" B ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization mₛ modₛ surjₛ B ho hc hn).exists.choose

local notation "twist(" χ ", " s ")" => quasiCharacterNormTwist (sIdeleQuotientNorm F S) (mₛ).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ)) (s)

variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "liftχ(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose
local notation "ρ(" ω ", " s ")" => sLocalRhoFactor (F := F) (S := S) (twist(liftχ(ω), s))

section RelativeMultiplierBounds

section GammaHeightBounds

open Complex

private theorem reflected_height_bound {z t : ℂ} {a r M k : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hz : z.re ∈ Icc 0 r) (ha : 0 ≤ a) (ht : ‖t‖+a ≤ M*(1+k)) :
    1 + ‖1-(z+t)+a‖ ≤ (2+|r|+M) * (1+k+|z.im|) := by
  have h₁ := norm_add_le (1-(z+t)) (a:ℂ)
  have h₂ := norm_sub_le (1:ℂ) (z+t)
  have h₃ := norm_add_le z t
  have h₄ := Complex.norm_le_abs_re_add_abs_im z
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h₁
  rw [norm_one] at h₂
  rw [abs_of_nonneg hz.1] at h₄
  nlinarith only [h₁,h₂,h₃,h₄,hz.2,ht, le_abs_self r, hk, abs_nonneg z.im,
    mul_nonneg (abs_nonneg r) hk, mul_nonneg (abs_nonneg r) (abs_nonneg z.im), mul_nonneg hM (abs_nonneg z.im)]

private theorem uniform_reflected_gamma_on_level {A : Type*} (len : A → ℕ)
    (freq : A → ℂ) (ang : A → ℝ) (hf : ∀ a, (freq a).re = 0) (ha : ∀ a, 0 ≤ ang a)
    (hsize : ∃ M ≥ (0:ℝ), ∀ a, ‖freq a‖ + ang a ≤ M * (1 + (len a : ℝ)))
    (l r : ℝ) (hl : 0 < l) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a z, z.re ∈ Icc l r →
      let x := z + freq a + (ang a : ℂ)
      let y := 1 - (z + freq a) + (ang a : ℂ)
      max ‖Complex.Gammaℝ x / Complex.Gammaℝ y‖ ‖Complex.Gammaℂ x / Complex.Gammaℂ y‖ ≤
        C * (1 + (len a : ℝ) + |z.im|) ^ N := by
  obtain ⟨C,N,hC,h⟩ := uniform_reflected_gamma (r := r) hl
  obtain ⟨M,hM,hb⟩ := hsize
  refine ⟨C*(2+|r|+M)^N,N,mul_nonneg hC (pow_nonneg (by positivity) _),fun a z hz ↦ ?_⟩
  have harg := reflected_height_bound (Nat.cast_nonneg (len a)) hM ⟨hl.le.trans hz.1,hz.2⟩ (ha a) (hb a)
  refine (h z (freq a) (ang a) hz (hf a) (ha a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg _) hC

private theorem uniform_shifted_reflected_gamma {A : Type*} (len : A → ℕ)
    (t : A → ℂ) (a : A → ℝ) (ht : ∀ w, (t w).re = 0) (ha : ∀ w, 0 ≤ a w)
    (hs : ∃ M ≥ (0:ℝ), ∀ w, ‖t w‖+a w ≤ M*(1+(len w:ℝ)))
    (l r d : ℝ) (hd : 0 ≤ d) (hl : 0 < l+d) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w (z : ℂ), z.re ∈ Icc l r →
      let u := z+t w+(a w : ℂ)+2*(d:ℂ)
      let v := 1-(z+t w)+(a w:ℂ)
      max ‖Complex.Gammaℝ u/Complex.Gammaℝ v‖ ‖Complex.Gammaℂ u/Complex.Gammaℂ v‖ ≤
        C*(1+(len w:ℝ)+|z.im|)^N := by
  obtain ⟨M,hM,hm⟩ := hs
  have hsize : ∃ K ≥ (0:ℝ), ∀ w, ‖t w‖+(a w+d) ≤ K*(1+(len w:ℝ)) := by
    exact ⟨M+d,add_nonneg hM hd,fun w ↦ by nlinarith [hm w,mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (len w))]⟩
  obtain ⟨C,N,hC,h⟩ := uniform_reflected_gamma_on_level len t (fun w ↦ a w+d) ht
    (fun w ↦ add_nonneg (ha w) hd) hsize (l+d) (r+d) hl
  refine ⟨C,N,hC,fun w z hz ↦ ?_⟩
  have hz' : (z+(d:ℂ)).re ∈ Icc (l+d) (r+d) := by
    simpa only [Complex.add_re,Complex.ofReal_re] using ⟨add_le_add_left hz.1 d,add_le_add_left hz.2 d⟩
  have hh := h w (z+(d:ℂ)) hz'
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.ofReal_add] at hh
  rw [show z+(d:ℂ)+t w+(a w+d : ℂ) = z+t w+(a w:ℂ)+2*(d:ℂ) by ring,
    show 1-(z+(d:ℂ)+t w)+(a w+d : ℂ) = 1-(z+t w)+(a w:ℂ) by ring] at hh
  exact hh

end GammaHeightBounds

section Frequencies

private theorem norm_parameter_le_wordLength {G E ι : Type*} [Group G] [SeminormedAddCommGroup E]
    [Finite ι] (gen : Group.Generators G ι) (p : G →* Multiplicative E) :
    ∃ C ≥ (0 : ℝ), ∀ g, ‖(p g).toAdd‖ ≤ C * gen.wordLength g := by
  classical
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i ↦ ‖(p (gen.val i)).toAdd‖)).bddAbove
  let B := max C 0
  have hg (i : ι) : ‖(p (gen.val i)).toAdd‖ ≤ B := (hC (Set.mem_range_self i)).trans (le_max_left _ _)
  have h (l : List (ι × Bool)) : ‖(p (gen.wordProd l)).toAdd‖ ≤ B * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨i,b⟩ := a
      rw [gen.wordProd_cons, map_mul]
      change ‖(p (cond b (gen.val i) (gen.val i)⁻¹)).toAdd + _‖ ≤ _
      have hi : ‖(p (cond b (gen.val i) (gen.val i)⁻¹)).toAdd‖ ≤ B := by
        cases b <;> simpa using hg i
      refine (norm_add_le _ _).trans ((add_le_add hi ih).trans_eq ?_)
      simp [mul_add, add_comm]
  refine ⟨B, le_max_right _ _, fun g ↦ ?_⟩
  obtain ⟨l, hl, he⟩ := gen.exists_isGeodesic g
  exact he ▸ hl.eq.symm ▸ h l

end Frequencies

private theorem finite_character_profiles {A K ι : Type*} [CommGroup A]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [TotallyDisconnectedSpace K] [Finite ι] (gen : Group.Generators A ι)
    (χ : A →* PontryaginDual K) : (Set.range χ).Finite := by
  classical
  have ha : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Circle) := by
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  let W : Set K := {u | ∀ i, χ (gen.val i) u ∈ Circle.centeredArc (Real.pi / 2)}
  have hW : W ∈ 𝓝 1 := Filter.eventually_all.mpr fun i ↦
    ((χ (gen.val i)).continuous.tendsto' _ _ (map_one (χ (gen.val i)))).eventually ha
  obtain ⟨V, _, hV⟩ := exists_compact_openSubgroup_sub_mem_nhds hW
  let H := lcaAnnihilator V.toSubgroup
  have hgen (i : ι) : χ (gen.val i) ∈ H := by
    apply (mem_lcaAnnihilator_iff _ _).mpr
    intro u
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n _
    rw [← map_pow]
    exact hV (V.pow_mem u.property n) i
  have hle : ⊤ ≤ H.comap χ := by
    rw [← gen.closure_eq_top]
    exact (Subgroup.closure_le _).mpr (fun _ ⟨i, hi⟩ ↦ hi ▸ hgen i)
  have hf : (H : Set (PontryaginDual K)).Finite :=
    (isCompact_lcaAnnihilator V.toSubgroup V.isOpen).finite_of_discrete
  exact hf.subset (fun _ ⟨a, ha⟩ ↦ ha ▸ hle (Subgroup.mem_top a))

private theorem finite_profile_uniform_bound {A K : Type*} (profile : A → K)
    (hf : (range profile).Finite) (f : A → ℂ → ℂ)
    (hshift : ∀ a b, profile a = profile b → ∃ t : ℂ, t.re = 0 ∧ ∀ z, f a z = f b (z+t))
    (l r : ℝ) (hb : ∀ a, ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc l r → ‖f a z‖ ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ a z, z.re ∈ Icc l r → ‖f a z‖ ≤ C := by
  classical
  let : Finite (range profile) := hf.to_subtype
  choose v hv using fun k : range profile ↦ k.property
  choose B hB using hb
  obtain ⟨M, hM⟩ := (finite_range (fun k : range profile ↦ B (v k))).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun a z hz ↦ ?_⟩
  let k : range profile := ⟨profile a, mem_range_self a⟩
  obtain ⟨t, ht, he⟩ := hshift a (v k) (hv k).symm
  rw [he]
  exact (hB _ _ (by simpa [Complex.add_re, ht] using hz)).trans
    ((hM (mem_range_self k)).trans (le_max_left _ _))

private theorem chart_translate_of_unit_values {G U : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group U] (m : G →* ℝ≥0ˣ) (hm : Continuous m)
    (π : G) (ι : U →* G) (hπ : (m π).val ≠ 1) (hι : ∀ u, m (ι u) = 1)
    (hd : ∀ g : G, ∃ (n : ℤ) (u : U), g = π ^ n * ι u)
    (α β : PontryaginDual G) (h : ∀ u, α (ι u) = β (ι u)) :
    let c : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    ∃ t : ℂ, t.re = 0 ∧ ∀ z, quasiCharacterNormTwist m hm (c.comp α) z =
      quasiCharacterNormTwist m hm (c.comp β) (z + t) := by
  intro c
  let r : ℝ := (m π).val
  have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hlog : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr
    (by dsimp only [r]; exact_mod_cast hπ)
  let a : ℂ := α π
  let b : ℂ := β π
  have hb : b ≠ 0 := Circle.coe_ne_zero _
  have ha : a ≠ 0 := Circle.coe_ne_zero _
  let t := Complex.log (a / b) / (Real.log r : ℝ)
  have hre : t.re = 0 := by
    simp [t, Complex.div_ofReal_re, Complex.log_re, a, b, Circle.norm_coe]
  have hpow : (r : ℂ) ^ t = a / b := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]
    dsimp only [t]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlog), Complex.exp_log (div_ne_zero ha hb)]
  let u := c.comp α
  let v := quasiCharacterNormTwist m hm (c.comp β) t
  have he : u = v := by
    have hep : u π = v π := by
      change a = b * (r : ℂ) ^ t
      rw [hpow, mul_div_cancel₀ _ hb]
    have heu (g : U) : u (ι g) = v (ι g) := by
      change (α (ι g) : ℂ) = (β (ι g) : ℂ) * (((m (ι g)).val : ℝ) : ℂ) ^ t
      rw [h g, hι]; simp
    ext1 x
    obtain ⟨n,g,hx⟩ := hd x
    rw [hx, map_mul, map_mul, map_zpow, map_zpow, hep, heu]
  refine ⟨t,hre, fun z ↦ ?_⟩
  ext1 g
  let d : ℝ := (m g).val
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt (m g))).ne'
  have hg := DFunLike.congr_fun he g
  change (α g : ℂ) = (β g : ℂ) * (d : ℂ) ^ t at hg
  change (α g : ℂ) * (d : ℂ) ^ z = (β g : ℂ) * (d : ℂ) ^ (z+t)
  rw [hg, Complex.cpow_add _ _ hd0]
  ring

section LocalParameters

local notation "circleComp(" χ ")" =>
  (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ)
local notation "realPar(" χ ")" =>
  existsUnique_realUnits_character_parameters (circleComp(χ)) (fun _ ↦ Circle.norm_coe _)
local notation "complexPar(" χ ")" =>
  existsUnique_complexUnits_character_parameters (circleComp(χ)) (fun _ ↦ Circle.norm_coe _)

private theorem real_parameter_hom :
    ∃ p : PontryaginDual ℝˣ →* Multiplicative ℂ, ∀ χ,
      (p χ).toAdd = (realPar(χ)).exists.choose.1 := by
  refine ⟨MonoidHom.mk' (fun χ ↦ Multiplicative.ofAdd (realPar(χ)).exists.choose.1) ?_, fun _ ↦ rfl⟩
  intro χ ψ
  let p := (realPar(χ)).exists.choose
  let q := (realPar(ψ)).exists.choose
  have h := realPar(χ * ψ)
  have hp := (realPar(χ)).exists.choose_spec
  have hq := (realPar(ψ)).exists.choose_spec
  apply Multiplicative.toAdd.injective
  apply congrArg Prod.fst (a₂ := (p.1+q.1,p.2+q.2))
  apply h.unique h.exists.choose_spec
  refine ⟨by simp only [p,q,Complex.add_re,hp.1,hq.1,add_zero], fun x ↦ ?_⟩
  let e := if 0 < (x : ℝ) then (1 : ℂ) else -1
  have he : e ^ (p.2+q.2).val = e ^ p.2.val * e ^ q.2.val := by
    by_cases hx : 0 < (x : ℝ)
    · simp [e, hx]
    · have ha (i j : Fin 2) : (-1 : ℂ) ^ (i+j).val = (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val := by
        fin_cases i <;> fin_cases j <;> norm_num [Fin.add_def]
      simpa only [e, ite_eq_right hx] using ha p.2 q.2
  change ((χ x : ℂ) * (ψ x : ℂ)) = (‖(x : ℝ)‖ : ℂ) ^ (p.1+q.1) * e ^ (p.2+q.2).val
  have hχ : (χ x : ℂ) = (‖(x : ℝ)‖ : ℂ) ^ p.1 * e ^ p.2.val := hp.2 x
  have hψ : (ψ x : ℂ) = (‖(x : ℝ)‖ : ℂ) ^ q.1 * e ^ q.2.val := hq.2 x
  rw [hχ, hψ, he, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
  ring

private theorem complex_parameter_hom :
    ∃ p : PontryaginDual ℂˣ →* Multiplicative (ℂ × ℤ), ∀ χ,
      (p χ).toAdd = (complexPar(χ)).exists.choose := by
  refine ⟨MonoidHom.mk' (fun χ ↦ Multiplicative.ofAdd (complexPar(χ)).exists.choose) ?_, fun _ ↦ rfl⟩
  intro χ ψ
  let p := (complexPar(χ)).exists.choose
  let q := (complexPar(ψ)).exists.choose
  have h := complexPar(χ * ψ)
  have hp := (complexPar(χ)).exists.choose_spec
  have hq := (complexPar(ψ)).exists.choose_spec
  apply Multiplicative.toAdd.injective
  change h.exists.choose = (p.1+q.1, p.2+q.2)
  apply h.unique h.exists.choose_spec
  refine ⟨by simp only [p,q,Complex.add_re,hp.1,hq.1,add_zero], fun x ↦ ?_⟩
  let r := ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ)
  let v := (x : ℂ) / (‖(x : ℂ)‖ : ℂ)
  change ((χ x : ℂ) * (ψ x : ℂ)) = r ^ (p.1+q.1) * v ^ (p.2+q.2)
  have hχ : (χ x : ℂ) = r ^ p.1 * v ^ p.2 := hp.2 x
  have hψ : (ψ x : ℂ) = r ^ q.1 * v ^ q.2 := hq.2 x
  have hx := norm_ne_zero_iff.mpr x.ne_zero
  rw [hχ, hψ, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hx)),
    zpow_add₀ (div_ne_zero x.ne_zero (Complex.ofReal_ne_zero.mpr hx))]
  ring

end LocalParameters

section LocalFactors

open Complex Filter
open scoped NumberField.AdeleRing ComplexConjugate


variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "localIdeles" => SIdeleQuotient F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "classOf" => (QuotientGroup.mk : Iₛ → localIdeles)
local notation "modℂ[" m "," g "]" => (((m g : ℝ≥0) : ℝ) : ℂ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "localIdeleNorm" => sIdeleQuotientNorm F S
local notation "localNormContinuous" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "m∞(" w ")" => ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
  (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ)
local notation "m𝔭(" v ")" => (Units.map nnNormHom.toMonoidHom :
  (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
local notation "h∞(" w ")" => continuous_infiniteLocalModule w
local notation "h𝔭(" v ")" => continuous_finiteLocalModule v
local notation "chartₛ(" χ ")" => quasiCharacterNormTwist (G := localIdeles) localIdeleNorm localNormContinuous ((circleToComplex).comp χ)
local notation "chart∞[" w "," χ "]" =>
  quasiCharacterNormTwist m∞(w) h∞(w) ((circleToComplex).comp χ)
local notation "chart𝔭[" v "," χ "]" =>
  quasiCharacterNormTwist m𝔭(v) h𝔭(v) ((circleToComplex).comp χ)
local notation "q(" v ")" => (Ideal.absNorm (HeightOneSpectrum.asIdeal v))
local notation "eProd" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "eArch" => ContinuousMulEquiv.piUnits (M := InfinitePlace.Completion (K := F))
local notation "eFin" => ContinuousMulEquiv.piUnits (M := fun v : S ↦ HeightOneSpectrum.adicCompletion F (Subtype.val v))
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
private theorem exists_infiniteInsertion_chart (w : InfinitePlace F) :
    ∃ i : w.Completionˣ →ₜ* localIdeles, ∀ (χ : PontryaginDual localIdeles) (s : ℂ),
      sLocalInfiniteRestriction w (chartₛ(χ) s) = chart∞[w, χ.comp i] s := by
  let h := sLocalInfiniteInsertion_properties (S := S) w
  let i : w.Completionˣ →ₜ* localIdeles := ⟨⟨⟨archAt(w), h.1⟩, h.2.1⟩, h.2.2⟩
  refine ⟨i, fun χ s ↦ ?_⟩
  ext1 g
  change (χ (i g) : ℂ) * (modℂ[localIdeleNorm, i g]) ^ s = (χ (i g) : ℂ) * _ ^ s
  have hm := sLocalInfiniteRestriction_norm (S := S) w g
  change ((1 : PontryaginDual localIdeles) (i g) : ℂ) * (modℂ[localIdeleNorm, i g]) ^ (1 : ℂ) = _ at hm
  simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using
    congrArg (fun t : ℂ ↦ (χ (i g) : ℂ) * t ^ s) hm

/-- Restriction of a unitary S-local chart to a finite place of `S` is the chart of one
unitary character of the place, given by composing with a fixed insertion. -/
theorem exists_finiteInsertion_chart (v : S) :
    ∃ i : (v.val.adicCompletion F)ˣ →ₜ* localIdeles, ∀ (χ : PontryaginDual localIdeles) (s : ℂ),
      sLocalFiniteRestriction v (chartₛ(χ) s) = chart𝔭[v.val, χ.comp i] s := by
  let h := sLocalFiniteInsertion_properties v
  let i : (v.val.adicCompletion F)ˣ →ₜ* localIdeles := ⟨⟨⟨finAt(v), h.1⟩, h.2.1⟩, h.2.2⟩
  refine ⟨i, fun χ s ↦ ?_⟩
  ext1 g
  change (χ (i g) : ℂ) * (modℂ[localIdeleNorm, i g]) ^ s = (χ (i g) : ℂ) * _ ^ s
  have hm := sLocalFiniteRestriction_norm v g
  change ((1 : PontryaginDual localIdeles) (i g) : ℂ) * (modℂ[localIdeleNorm, i g]) ^ (1 : ℂ) = _ at hm
  simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] using
    congrArg (fun t : ℂ ↦ (χ (i g) : ℂ) * t ^ s) hm

/-- The dual of a unitary S-local chart has the inverse unitary base and the reflected
parameter. -/
theorem dual_sLocal_chart (χ : PontryaginDual localIdeles) (s : ℂ) :
    dualQuasiCharacter (G := localIdeles) localIdeleNorm localNormContinuous (chartₛ(χ) s) = chartₛ(χ⁻¹) (1 - s) := by
  ext1 u
  let N : ℂ := (((localIdeleNorm u : ℝ≥0) : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (localIdeleNorm u).ne_zero)
  change N * chartₛ(χ) s u⁻¹ = (χ⁻¹ u : ℂ) * N ^ (1 - s)
  rw [map_inv]
  change N * ((χ u : ℂ) * N ^ s)⁻¹ = (χ u : ℂ)⁻¹ * N ^ (1 - s)
  rw [mul_inv_rev, Complex.cpow_sub 1 s hN, Complex.cpow_one, div_eq_mul_inv]
  ac_rfl

private theorem real_module_model (w : InfinitePlace F) (hw : w.IsReal) (x : ℝˣ) :
    (((m∞(w) (Units.map (realModel(hw)).symm.toMonoidHom x) : ℝ≥0) : ℝ)) = ‖x.val‖ := by
  have hn : ‖(realModel(hw)).symm x.val‖ = ‖x.val‖ :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
      (map_zero (realModel(hw)).symm) x.val
  simp [InfinitePlace.mult, hw, hn]

private theorem complex_module_model (w : InfinitePlace F) (hw : w.IsComplex) (x : ℂˣ) :
    (((m∞(w) (Units.map (complexModel(hw)).symm.toMonoidHom x) : ℝ≥0) : ℝ)) = ‖x.val‖ ^ 2 := by
  have hn : ‖(complexModel(hw)).symm x.val‖ = ‖x.val‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
      (map_zero (complexModel(hw)).symm) x.val
  simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw, hn]

private theorem real_chart_shape (w : InfinitePlace F) (hw : w.IsReal)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (a : Fin 2) (hc : realShape[hw, unit(χ), t, a])
    (z : ℂ) : realShape[hw, chart∞[w, χ] z, z + t, a] := by
  intro x
  let u := Units.map (realModel(hw)).symm.toMonoidHom x
  change unit(χ) u * ((((m∞(w) u : ℝ≥0) : ℝ)) : ℂ) ^ z = _
  rw [hc x, real_module_model, Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
  ring

private theorem complex_chart_shape (w : InfinitePlace F) (hw : w.IsComplex)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (r : ℤ) (hc : complexShape[hw, unit(χ), t, r])
    (z : ℂ) : complexShape[hw, chart∞[w, χ] z, z + t, r] := by
  intro x
  let u := Units.map (complexModel(hw)).symm.toMonoidHom x
  change unit(χ) u * ((((m∞(w) u : ℝ≥0) : ℝ)) : ℂ) ^ z = _
  rw [hc x, complex_module_model, Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr x.ne_zero)))]
  ring

/-- The inverse of a real unitary character has the negated exponent and the same parity. -/
private theorem real_inv_shape (w : InfinitePlace F) (hw : w.IsReal)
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
private theorem complex_inv_shape (w : InfinitePlace F) (hw : w.IsComplex)
    (χ : PontryaginDual w.Completionˣ) (t : ℂ) (r : ℤ)
    (hc : complexShape[hw, unit(χ), t, r]) :
    complexShape[hw, unit(χ⁻¹), -t, -r] := by
  intro x
  have h := hc x
  change ((χ (Units.map (complexModel(hw)).symm.toMonoidHom x) : Circle) : ℂ) = _ at h
  change ((χ (Units.map (complexModel(hw)).symm.toMonoidHom x) : Circle) : ℂ)⁻¹ = _
  rw [h, mul_inv, Complex.cpow_neg, zpow_neg]

private theorem real_euler_of_shape (w : InfinitePlace F) (hw : w.IsReal)
    (c : QuasiCharacter w.Completionˣ) (z : ℂ) (a : Fin 2) (h : realShape[hw, c, z, a]) :
    infiniteLocalEulerFactor w c = Complex.Gammaℝ (z + a.val) := by
  have hp := (realLocalEulerParameters w hw c).unique
    (realLocalEulerParameters w hw c).exists.choose_spec (y₂ := (z, a)) h
  simp only [infiniteLocalEulerFactor, hw, ↓reduceDIte, hp]

private theorem complex_euler_of_shape (w : InfinitePlace F) (hw : w.IsComplex)
    (c : QuasiCharacter w.Completionˣ) (z : ℂ) (r : ℤ) (h : complexShape[hw, c, z, r]) :
    infiniteLocalEulerFactor w c = Complex.Gammaℂ (z + r.natAbs / 2) / 2 := by
  have hp := (complexLocalEulerParameters w hw c).unique
    (complexLocalEulerParameters w hw c).exists.choose_spec (y₂ := (z, r)) h
  simp only [infiniteLocalEulerFactor, InfinitePlace.not_isReal_iff_isComplex.mpr hw,
    ↓reduceDIte, hp]


private theorem arch_ratio_parameters {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) (w : InfinitePlace F) :
    ∃ (t : A → ℂ) (k : A → ℝ) (γ : ℂ → ℂ),
      (γ = Complex.Gammaℝ ∨ γ = Complex.Gammaℂ) ∧ (∀ a, (t a).re = 0) ∧ (∀ a, 0 ≤ k a) ∧
      (∀ a, ∃ j : ℕ, k a = (j : ℝ)/2) ∧
      (∃ M ≥ (0:ℝ), ∀ a, ‖t a‖+k a ≤ M*(1+(gen.wordLength a:ℝ))) ∧
      ∀ (a : A) (z : ℂ),
        infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ a) z)) /
          infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ((χ a)⁻¹) (1-z))) =
        γ (z+t a+(k a:ℂ))/γ (1-(z+t a)+(k a:ℂ)) := by
  obtain ⟨i, hi⟩ := exists_infiniteInsertion_chart (S := S) w
  have hinv (a : A) : ((χ a)⁻¹).comp i = ((χ a).comp i)⁻¹ := ContinuousMonoidHom.ext fun _ ↦ rfl
  by_cases hw : w.IsReal
  · let j : ℝˣ →ₜ* w.Completionˣ := ⟨Units.map (realModel(hw)).symm.toMonoidHom,
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous.units_map _⟩
    let ψ := (PontryaginDual.map (i.comp j)).toMonoidHom.comp χ
    let par (a : A) := (existsUnique_realUnits_character_parameters (unit(ψ a))
      (fun _ ↦ Circle.norm_coe _)).exists
    let t (a : A) := (par a).choose.1
    let k (a : A) := (par a).choose.2
    obtain ⟨p,hp⟩ := real_parameter_hom
    obtain ⟨B,hB,hb⟩ := norm_parameter_le_wordLength gen (p.comp ψ)
    have hs : ∃ M ≥ (0 : ℝ), ∀ a, ‖t a‖ + ((k a).val : ℝ) ≤ M*(1+gen.wordLength a) := by
      refine ⟨B+1,by positivity,fun a ↦ ?_⟩
      have e : (p (ψ a)).toAdd = t a := hp _
      have h := hb a
      change ‖(p (ψ a)).toAdd‖ ≤ _ at h
      rw [e] at h
      have hk : (k a).val ≤ 1 := by have := (k a).isLt; omega
      have hk' : ((k a).val : ℝ) ≤ 1 := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) (gen.wordLength a)]
    refine ⟨t,fun a ↦ ((k a).val:ℝ),Complex.Gammaℝ,Or.inl rfl,
      fun a ↦ (par a).choose_spec.1,fun _ ↦ by positivity,
      (fun a ↦ ⟨2*(k a).val,by push_cast <;> ring⟩),hs,fun a z ↦ ?_⟩
    have sh : realShape[hw,unit((χ a).comp i),t a,k a] := (par a).choose_spec.2
    have sh' := real_inv_shape w hw _ _ _ sh
    rw [hi (χ a)]
    erw [hi (χ a)⁻¹]
    rw [hinv,real_euler_of_shape w hw _ _ _ (real_chart_shape w hw _ _ _ sh z),
      real_euler_of_shape w hw _ _ _ (real_chart_shape w hw _ _ _ sh' (1-z))]
    push_cast
    congr 2 <;> ring
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let j : ℂˣ →ₜ* w.Completionˣ := ⟨Units.map (complexModel(hc)).symm.toMonoidHom,
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).symm.continuous.units_map _⟩
    let ψ := (PontryaginDual.map (i.comp j)).toMonoidHom.comp χ
    let par (a : A) := (existsUnique_complexUnits_character_parameters (unit(ψ a))
      (fun _ ↦ Circle.norm_coe _)).exists
    let t (a : A) := (par a).choose.1
    let k (a : A) := (par a).choose.2
    obtain ⟨p,hp⟩ := complex_parameter_hom
    obtain ⟨B,hB,hb⟩ := norm_parameter_le_wordLength gen (p.comp ψ)
    have hs : ∃ M ≥ (0 : ℝ), ∀ a, ‖t a‖ + ((k a).natAbs : ℝ)/2 ≤ M*(1+gen.wordLength a) := by
      refine ⟨2*B,by positivity,fun a ↦ ?_⟩
      have e : (p (ψ a)).toAdd = (t a,k a) := hp _
      have h := hb a
      change ‖(p (ψ a)).toAdd‖ ≤ _ at h
      rw [e, Prod.norm_def, max_le_iff] at h
      obtain ⟨h₁,h₂⟩ := h
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h₂
      nlinarith
    refine ⟨t,fun a ↦ ((k a).natAbs:ℝ)/2,Complex.Gammaℂ,Or.inr rfl,
      fun a ↦ (par a).choose_spec.1,fun _ ↦ by positivity,
      (fun a ↦ ⟨(k a).natAbs,rfl⟩),hs,fun a z ↦ ?_⟩
    have sh : complexShape[hc,unit((χ a).comp i),t a,k a] := (par a).choose_spec.2
    have sh' := complex_inv_shape w hc _ _ _ sh
    rw [hi (χ a)]
    erw [hi (χ a)⁻¹]
    rw [hinv,complex_euler_of_shape w hc _ _ _ (complex_chart_shape w hc _ _ _ sh z),
      complex_euler_of_shape w hc _ _ _ (complex_chart_shape w hc _ _ _ sh' (1-z)),
      Int.natAbs_neg,div_div_div_cancel_right₀ (by norm_num)]
    push_cast
    congr 2 <;> ring


private theorem uniform_infinite_euler_ratio {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) (w : InfinitePlace F)
    (l r : ℝ) (hl : 0 < l) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
      ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ a) z))‖ /
        ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ((χ a)⁻¹) (1 - z)))‖ ≤
        C * (1 + (gen.wordLength a : ℝ) + |z.im|)^N := by

  obtain ⟨t,k,γ,hγ,ht,hk,_,hs,he⟩ := arch_ratio_parameters gen χ w
  obtain ⟨C,N,hC,h⟩ := uniform_reflected_gamma_on_level gen.wordLength t k ht hk hs l r hl
  refine ⟨C,N,hC,fun a z hz ↦ ?_⟩
  rw [← norm_div,he]
  rcases hγ with rfl | rfl
  · exact (le_max_left _ _).trans (h a z hz)
  · exact (le_max_right _ _).trans (h a z hz)

private theorem exists_finite_norm_uniformizer (v : Primes) :
    ∃ p : (v.adicCompletion F)ˣ, ‖p.val‖ = (q(v) : ℝ)⁻¹ := by
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨a, ha⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  exact ⟨Units.mk0 a ha.ne_zero, norm_uniformizer_adicCompletion v _ ha⟩
private theorem finite_integer_unit_norm (v : Primes) (u : (v.adicCompletionIntegers F)ˣ) :
    ‖(Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u : (v.adicCompletion F)ˣ).val‖ = 1 :=
  Valued.toNormedField.norm_eq_one_iff.mpr
    ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)).mp ⟨u.val.prop, u.inv.prop⟩)
private theorem uniform_finite_epsilon {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) (v : S) (l r : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
      ‖finiteLocalEpsilonFactor v.val (sLocalFiniteRestriction v (chartₛ(χ a) z))‖ ≤ C := by
  obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
  let O := v.val.adicCompletionIntegers F
  let U : Oˣ →ₜ* (v.val.adicCompletion F)ˣ :=
    ⟨Units.map O.subtype.toMonoidHom,continuous_subtype_val.units_map _⟩
  let ψ := (PontryaginDual.map i).toMonoidHom.comp χ
  let profile := (PontryaginDual.map U).toMonoidHom.comp ψ
  let : CompactSpace O := compactSpace_adicCompletionIntegers v.val
  let : TotallyDisconnectedSpace O := inferInstanceAs (TotallyDisconnectedSpace {x : v.val.adicCompletion F // _})
  let : TotallyDisconnectedSpace Oˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let f (a : A) (z : ℂ) := finiteLocalEpsilonFactor v.val (chart𝔭[v.val, ψ a] z)
  have hf := finite_character_profiles gen profile
  have hb (a : A) : ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc l r → ‖f a z‖ ≤ C := by
    obtain ⟨C,hC⟩ := exists_norm_finiteLocalEpsilonFactor_chart_le v.val (ψ a) l r
    exact ⟨C,fun z hz ↦ hC z hz.1 hz.2⟩
  obtain ⟨p,hp⟩ := exists_finite_norm_uniformizer v.val
  obtain ⟨e,hep,heu⟩ := finitePlace_unitDecomposition v.val p hp
  have hd (x : (v.val.adicCompletion F)ˣ) : ∃ n : ℤ, ∃ u : Oˣ, x = p^n * U u := by
    refine ⟨(e x).1.toAdd,(e x).2,e.injective ?_⟩
    change e x = e (p^_ * Units.map _ _)
    rw [map_mul,map_zpow,hep,heu]
    exact Prod.ext (by change (e x).1.toAdd = (e x).1.toAdd * 1 + 0; simp) (by simp)
  have hq : 1 < (q(v.val) : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hπ : (m𝔭(v.val) p).val ≠ 1 := by
    intro h
    have he : ‖p.val‖ = 1 := congrArg (fun n : ℝ≥0 ↦ (n : ℝ)) h
    exact (hp.trans_lt (inv_lt_one_of_one_lt₀ hq)).ne he
  have hu (u : Oˣ) : m𝔭(v.val) (U u) = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact finite_integer_unit_norm v.val u
  have hs (a b : A) (h : profile a = profile b) : ∃ t : ℂ, t.re = 0 ∧ ∀ z, f a z = f b (z+t) := by
    obtain ⟨t,ht,he⟩ := chart_translate_of_unit_values m𝔭(v.val) h𝔭(v.val) p U.toMonoidHom hπ hu hd
      (ψ a) (ψ b) (fun u ↦ DFunLike.congr_fun h u)
    exact ⟨t,ht,fun z ↦ congrArg (finiteLocalEpsilonFactor v.val) (he z)⟩
  obtain ⟨C,hC,h⟩ := finite_profile_uniform_bound profile hf f hs l r hb
  refine ⟨C,hC,fun a z hz ↦ ?_⟩
  rw [hi]
  exact h a z hz


private theorem uniform_rho_of_factorization {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a (z : ℂ), z.re ∈ Icc x₀ x₁ →
      sLocalRhoFactor (chartₛ(χ a) z) = sLocalEpsilonFactor (chartₛ(χ a) z) *
        (sLocalHeckeL (chartₛ(χ a) z) /
          sLocalHeckeL (dualQuasiCharacter (G := localIdeles) localIdeleNorm localNormContinuous (chartₛ(χ a) z))) →
      ‖sLocalRhoFactor (chartₛ(χ a) z)‖ ≤ C * (1 + (gen.wordLength a : ℝ) + |z.im|)^N := by
  classical
  choose Cw Nw hCw hbw using fun w : InfinitePlace F ↦ uniform_infinite_euler_ratio gen χ w x₀ x₁ hx₀
  choose Ce hCe hbe using fun v : S ↦ uniform_finite_epsilon gen χ v x₀ x₁
  have hq1 (v : S) : (1 : ℝ) < q(v.val) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  let Q (v : S) : ℝ := (1 - (q(v.val) : ℝ) ^ (-x₀))⁻¹ * (1 + (q(v.val) : ℝ) ^ (x₁ - 1))
  have hlt (v : S) : (q(v.val) : ℝ) ^ (-x₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (hq1 v) (neg_neg_of_pos hx₀)
  have hQ (v : S) : 0 < Q v := by
    have := hlt v
    have : 0 < 1 - (q(v.val) : ℝ) ^ (-x₀) := sub_pos.mpr this
    positivity
  have hfin_euler (a : A) (v : S) (z : ℂ) (h0 : x₀ ≤ z.re) (h1 : z.re ≤ x₁) :
      ‖finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ a) z))‖ /
        ‖finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ((χ a)⁻¹) (1 - z)))‖ ≤
      Q v := by
    obtain ⟨i, hi⟩ := exists_finiteInsertion_chart (S := S) v
    rw [hi (χ a) z]
    erw [hi (χ a)⁻¹ (1 - z)]
    rw [div_eq_mul_inv, ← norm_inv]
    have hq0 : (0 : ℝ) < q(v.val) := zero_lt_one.trans (hq1 v)
    apply mul_le_mul
    · refine (norm_finiteLocalEulerFactor_chart_le v.val _ (hx₀.trans_le h0)).trans ?_
      apply inv_anti₀ (sub_pos.mpr (hlt v))
      have : (q(v.val) : ℝ) ^ (-z.re) ≤ (q(v.val) : ℝ) ^ (-x₀) :=
        Real.rpow_le_rpow_of_exponent_le (hq1 v).le (by linarith)
      linarith
    · refine (norm_inv_finiteLocalEulerFactor_chart_le v.val _ (1 - z)).trans ?_
      have hre : -(1 - z).re = z.re - 1 := by simp
      rw [hre]
      have : (q(v.val) : ℝ) ^ (z.re - 1) ≤ (q(v.val) : ℝ) ^ (x₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le (hq1 v).le (by linarith)
      linarith
    · exact norm_nonneg _
    · have := sub_pos.mpr (hlt v); positivity

  let C := (∏ w, Cw w) * (∏ v, Ce v) * (∏ v, Q v)
  have hQP := Finset.prod_nonneg fun (v : S) (_ : v ∈ Finset.univ) ↦ (hQ v).le
  have hEP := Finset.prod_nonneg fun (v : S) (_ : v ∈ Finset.univ) ↦ hCe v
  have hWP := Finset.prod_nonneg fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) ↦ hCw w
  refine ⟨C,∑ w, Nw w,mul_nonneg (mul_nonneg hWP hEP) hQP,fun a z hz heq ↦ ?_⟩
  let H := 1 + (gen.wordLength a : ℝ) + |z.im|
  rw [heq, dual_sLocal_chart, sLocalEpsilonFactor, sLocalHeckeL, sLocalHeckeL, norm_mul, norm_div,
    norm_mul, norm_mul, norm_mul, norm_prod, norm_prod, norm_prod, norm_prod, norm_prod, norm_prod,
    Finset.prod_eq_one (fun w _ ↦ norm_infiniteLocalEpsilonFactor w _), one_mul, mul_div_mul_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  have hW : ∏ w, ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ a) z))‖ /
        ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ((χ a)⁻¹) (1-z)))‖ ≤
      (∏ w, Cw w) * H ^ (∑ w, Nw w) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun w _ ↦ hbw w a z hz)
  have hE := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ ↦ norm_nonneg _)
    (fun v _ ↦ hbe v a z hz)
  have hV := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun v _ ↦ hfin_euler a v z hz.1 hz.2)
  have hWP' : 0 ≤ (∏ w, Cw w) * H ^ ∑ w, Nw w :=
    mul_nonneg hWP (pow_nonneg (by dsimp only [H]; positivity) _)
  calc _ ≤ (∏ v, Ce v) * (((∏ w, Cw w) * H ^ ∑ w, Nw w) * ∏ v, Q v) :=
        mul_le_mul hE (mul_le_mul hW hV (Finset.prod_nonneg fun _ _ ↦ by positivity) hWP')
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)) hEP
    _ = _ := by dsimp only [C,H]; ring

private theorem uniform_level_rho {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) {l r : ℝ} (hl : 0 < l) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
      ‖sLocalRhoFactor (chartₛ(χ a) z)‖ ≤ C * (1+(gen.wordLength a : ℝ)+|z.im|)^N := by
  obtain ⟨C,N,hC,h⟩ := uniform_rho_of_factorization gen χ (x₀ := l/2) (x₁ := r+1) (by positivity)
  refine ⟨C,N,hC,fun a z hz ↦ ?_⟩
  have hU : ∀ᶠ y in 𝓝 z, y.re ∈ Icc (l/2) (r+1) := by
    have h₁ : l/2 < z.re := by linarith [hz.1]
    have h₂ : z.re < r+1 := by linarith [hz.2]
    filter_upwards [continuousAt_const.eventually_lt Complex.continuous_re.continuousAt h₁,
      Complex.continuous_re.continuousAt.eventually_lt continuousAt_const h₂] with y hy₁ hy₂
    exact ⟨hy₁.le,hy₂.le⟩
  have hgood := (sLocalRhoFactor_eq_epsilon_mul (S := S) (χ a)).filter_mono (nhdsNE_le_codiscrete z)
  have hev : ∀ᶠ y in 𝓝[≠] z, ‖sLocalRhoFactor (chartₛ(χ a) y)‖ ≤
      C * (1+(gen.wordLength a : ℝ)+|y.im|)^N := by
    filter_upwards [hgood, nhdsWithin_le_nhds hU] with y he hy
    exact h a y hy he
  have han := sLocalRhoFactor_iteratedDeriv_analyticOn (χ a) 0
  rw [iteratedDeriv_zero] at han
  have hρ := (han z (hl.trans_le hz.1)).continuousAt.norm
  have hB : ContinuousAt (fun y : ℂ ↦ C * (1+(gen.wordLength a : ℝ)+|y.im|)^N) z := by fun_prop
  exact le_of_tendsto_of_tendsto (hρ.tendsto.mono_left nhdsWithin_le_nhds)
    (hB.tendsto.mono_left nhdsWithin_le_nhds) hev

private theorem uniform_arch_clear {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) (w : InfinitePlace F) :
    ∃ D R : A → ℂ → ℂ, (∀ a, Differentiable ℂ (D a)) ∧
      (∀ a, DifferentiableOn ℂ (R a) {z | -(1/2:ℝ) < z.re}) ∧
      (∀ l r : ℝ, ∃ C ≥ (0:ℝ), ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
        ‖D a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)) ∧
      (∀ l : ℝ, 0 < l → ∃ c > (0:ℝ), ∀ (a : A) (z : ℂ), l ≤ z.re → c ≤ ‖D a z‖) ∧
      (∀ l r : ℝ, -(1/2:ℝ) < l → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
        ‖R a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N) ∧
      ∀ a (z : ℂ), 0 < z.re → D a z *
        (infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ a) z)) /
          infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ((χ a)⁻¹) (1-z)))) = R a z := by
  obtain ⟨t,k,γ,hγ,ht,hk,_,hs,he⟩ := arch_ratio_parameters gen χ w
  let u (a : A) (z : ℂ) := z+t a+(k a:ℂ)
  let v (a : A) (z : ℂ) := 1-(z+t a)+(k a:ℂ)
  let D (a : A) (z : ℂ) := u a z/(2*(Real.pi:ℂ))
  have hπ : 0 < 2*Real.pi := by positivity
  have hden : ‖2*(Real.pi:ℂ)‖ = 2*Real.pi := by rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have hD (a : A) : Differentiable ℂ (D a) := by dsimp only [D,u]; fun_prop
  have hUp (l r : ℝ) : ∃ C ≥ (0:ℝ), ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
      ‖D a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|) := by
    obtain ⟨M,hM,hm⟩ := hs
    let C := 1+|l|+|r|+M
    refine ⟨C/(2*Real.pi),div_nonneg (by dsimp only [C]; positivity) hπ.le,fun a z hz ↦ ?_⟩
    have hz' := Complex.norm_le_abs_re_add_abs_im z
    have hzre : |z.re| ≤ |l|+|r| := abs_le.mpr ⟨by linarith [hz.1,neg_abs_le l,abs_nonneg r],
      by linarith [hz.2,le_abs_self r,abs_nonneg l]⟩
    have hu := (norm_add_le (z+t a) (k a : ℂ)).trans (add_le_add_left (norm_add_le z (t a)) _)
    rw [Complex.norm_real,Real.norm_of_nonneg (hk a)] at hu
    change ‖(z+t a+(k a:ℂ)) / (2*(Real.pi:ℂ))‖ ≤ _
    rw [norm_div,hden,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hπ.le
    dsimp only [C]
    nlinarith only [hu,hz',hzre,hm a,Nat.cast_nonneg (α := ℝ) (gen.wordLength a),abs_nonneg z.im,
      mul_nonneg (abs_nonneg l) (Nat.cast_nonneg (α := ℝ) (gen.wordLength a)),
      mul_nonneg (abs_nonneg r) (Nat.cast_nonneg (α := ℝ) (gen.wordLength a)),
      mul_nonneg (abs_nonneg l) (abs_nonneg z.im),mul_nonneg (abs_nonneg r) (abs_nonneg z.im),mul_nonneg hM (abs_nonneg z.im)]
  have hLow (l : ℝ) (hl : 0<l) : ∃ c > (0:ℝ), ∀ (a : A) (z : ℂ), l ≤ z.re → c ≤ ‖D a z‖ := by
    refine ⟨l/(2*Real.pi),div_pos hl hπ,fun a z hz ↦ ?_⟩
    change _ ≤ ‖u a z / (2*(Real.pi:ℂ))‖
    rw [norm_div,hden]
    apply div_le_div_of_nonneg_right _ hπ.le
    refine le_trans ?_ (Complex.re_le_norm (u a z))
    simp only [u,Complex.add_re,Complex.ofReal_re,ht,add_zero]
    linarith [hk a]
  have hgeneric (δ : ℝ) (hδ : 1/2 ≤ δ)
      (hinv : Differentiable ℂ (fun z ↦ (γ z)⁻¹))
      (hnz : ∀ z : ℂ, 0<z.re → γ z ≠ 0)
      (hrec : ∀ z : ℂ, z ≠ 0 → γ (z+2*(δ:ℂ)) = γ z*z/(2*(Real.pi:ℂ))) :
      ∃ R : A → ℂ → ℂ, (∀ a, DifferentiableOn ℂ (R a) {z | -(1/2:ℝ)<z.re}) ∧
        (∀ l r : ℝ, -(1/2:ℝ)<l → ∃ (C:ℝ) (N:ℕ), 0≤C ∧ ∀ a (z:ℂ), z.re ∈ Icc l r →
          ‖R a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N) ∧
        ∀ a (z:ℂ), 0<z.re → D a z * (γ (u a z)/γ (v a z)) = R a z := by
    let R (a : A) (z : ℂ) := γ (u a z+2*(δ:ℂ))/γ (v a z)
    refine ⟨R,fun a z hz ↦ ?_,fun l r hl ↦ ?_,fun a z hz ↦ ?_⟩
    · have hr : 0 < (u a z+2*(δ:ℂ)).re := by
        simp [u,ht]; change -(1/2:ℝ) < z.re at hz; linarith [hk a]
      have hdiff : DifferentiableAt ℂ γ (u a z+2*(δ:ℂ)) := by
        have hh := (hinv _).inv (inv_ne_zero (hnz _ hr))
        change DifferentiableAt ℂ (fun y ↦ ((γ y)⁻¹)⁻¹) _ at hh
        simpa only [inv_inv] using hh
      have hp : DifferentiableAt ℂ (fun y ↦ u a y + 2*(δ:ℂ)) z := by dsimp only [u]; fun_prop
      have hq : DifferentiableAt ℂ (v a) z := by dsimp only [v]; fun_prop
      exact ((hdiff.comp z hp).mul ((hinv _).comp z hq)).differentiableWithinAt
    · obtain ⟨C,N,hC,h⟩ := uniform_shifted_reflected_gamma gen.wordLength t k ht hk hs l r δ (by linarith) (by linarith)
      refine ⟨C,N,hC,fun a z hz ↦ ?_⟩
      rcases hγ with rfl|rfl
      · exact (le_max_left _ _).trans (h a z hz)
      · exact (le_max_right _ _).trans (h a z hz)
    · have hne : u a z ≠ 0 := by
        have hh : 0 < (u a z).re := by simp [u,ht]; linarith [hk a]
        exact fun e ↦ hh.ne' (congrArg Complex.re e)
      dsimp only [D,R]
      rw [hrec _ hne]
      ring
  have hdata : ∃ R : A → ℂ → ℂ, (∀ a, DifferentiableOn ℂ (R a) {z | -(1/2:ℝ)<z.re}) ∧
      (∀ l r : ℝ, -(1/2:ℝ)<l → ∃ (C:ℝ) (N:ℕ), 0≤C ∧ ∀ a (z:ℂ), z.re ∈ Icc l r →
        ‖R a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N) ∧
      ∀ a (z:ℂ), 0<z.re → D a z * (γ (u a z)/γ (v a z)) = R a z := by
    rcases hγ with rfl|rfl
    · apply hgeneric 1 (by norm_num) Complex.differentiable_Gammaℝ_inv (fun _ h ↦ Complex.Gammaℝ_ne_zero_of_re_pos h)
      intro z hz
      simpa [div_div] using Complex.Gammaℝ_add_two hz
    · apply hgeneric (1/2) le_rfl Complex.differentiable_Gammaℂ_inv
      · intro z hz
        rw [Complex.Gammaℂ_def]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by simp [Real.pi_ne_zero])) (Complex.Gamma_ne_zero_of_re_pos hz)
      · intro z hz
        convert Complex.Gammaℂ_add_one hz using 1 <;> push_cast <;> ring
  obtain ⟨R,hR,hB,hrr⟩ := hdata
  exact ⟨D,R,hD,hR,hUp,hLow,hB,fun a z hz ↦ (congrArg (D a z * ·) (he a z)).trans (hrr a z hz)⟩

local notation "unramified[" v "," c "]" => (∀ u : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ,
  c (Units.map (HeightOneSpectrum.adicCompletionIntegers F v).subtype.toMonoidHom u) = 1)

/-- The reciprocal finite Euler factor is entire, and the factor is nonzero on the positive half-plane. -/
theorem finite_euler_inv_entire (v : Primes) (χ : PontryaginDual (v.adicCompletion F)ˣ) :
    let E (s : ℂ) := finiteLocalEulerFactor v (chart𝔭[v,χ] s)
    Differentiable ℂ (fun z ↦ (E z)⁻¹) ∧ ∀ z : ℂ, 0 < z.re → E z ≠ 0 := by
  classical
  let c := (circleToComplex).comp χ
  let hπ := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π : (v.adicCompletion F)ˣ := Units.mk0 (hπ.choose : v.adicCompletion F) hπ.choose_spec.ne_zero
  let b := ‖π.val‖
  have hb : 0<b := norm_pos_iff.mpr π.ne_zero
  have hb' : b < 1 := by
    change ‖(hπ.choose : v.adicCompletion F)‖ < 1
    rw [norm_uniformizer_adicCompletion v _ hπ.choose_spec]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hu (z : ℂ) (u : (v.adicCompletionIntegers F)ˣ) :
      let y := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
      chart𝔭[v,χ] z y = c y := by
    change c _ * (‖_‖:ℂ)^z = _
    rw [finite_integer_unit_norm v u,Complex.ofReal_one,Complex.one_cpow,mul_one]
  have he (z : ℂ) : finiteLocalEulerFactor v (chart𝔭[v,χ] z) =
      if unramified[v,c] then (1 - (χ π:ℂ)*(b:ℂ)^z)⁻¹ else 1 := by
    have h : unramified[v,chart𝔭[v,χ] z] ↔ unramified[v,c] :=
      ⟨fun h u ↦ (hu z u).symm.trans (h u),fun h u ↦ (hu z u).trans (h u)⟩
    simp only [finiteLocalEulerFactor,h]
    rfl
  by_cases h : unramified[v,c]
  · have e (z : ℂ) := (he z).trans (ite_eq_left h)
    have e' : (fun z : ℂ ↦ (finiteLocalEulerFactor v (chart𝔭[v,χ] z))⁻¹) =
        fun z ↦ 1-(χ π:ℂ)*(b:ℂ)^z := funext fun z ↦ by rw [e z,inv_inv]
    dsimp only
    rw [e']
    refine ⟨(differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hb.ne')))),fun z hz ↦ ?_⟩
    rw [e z]
    apply inv_ne_zero
    intro hh
    have hn := congrArg norm (sub_eq_zero.mp hh)
    simp only [norm_one,norm_mul,Circle.norm_coe,one_mul,Complex.norm_cpow_eq_rpow_re_of_pos hb] at hn
    exact (Real.rpow_lt_one hb.le hb' hz).ne hn.symm
  · have e (z : ℂ) := (he z).trans (ite_eq_right h)
    exact ⟨fun z ↦ (differentiableAt_const (c := (1:ℂ)) : DifferentiableAt ℂ _ z).congr_of_eventuallyEq
      (.of_forall fun y ↦ by dsimp only; rw [e,inv_one]),fun z _ ↦ (e z).trans_ne one_ne_zero⟩

/-- Reciprocal finite Euler factors are bounded on right half-planes and bounded below on positive ones. -/
theorem finite_inverse_bounds (v : Primes) (l r : ℝ) :
    (∃ C ≥ (0:ℝ), ∀ (χ : PontryaginDual (v.adicCompletion F)ˣ) (z:ℂ), l ≤ z.re →
      ‖(finiteLocalEulerFactor v (chart𝔭[v,χ] z))⁻¹‖ ≤ C) ∧
    (0<r → ∃ c > (0:ℝ), ∀ (χ : PontryaginDual (v.adicCompletion F)ˣ) (z:ℂ), r ≤ z.re →
      c ≤ ‖(finiteLocalEulerFactor v (chart𝔭[v,χ] z))⁻¹‖) := by
  have hq : 1 < (q(v):ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  constructor
  · exact ⟨1+(q(v):ℝ)^(-l),by positivity,fun χ z hz ↦ (norm_inv_finiteLocalEulerFactor_chart_le v χ z).trans
      (add_le_add_right (Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hz)) _)⟩
  · intro hr
    have hc : 0 < 1-(q(v):ℝ)^(-r) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hr))
    refine ⟨_,hc,fun χ z hz ↦ ?_⟩
    have hp := hr.trans_le hz
    have h := norm_finiteLocalEulerFactor_chart_le v χ hp
    rw [norm_inv]
    have hzq := Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hz)
    have h0 := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hp))
    calc _ ≤ 1-(q(v):ℝ)^(-z.re) := sub_le_sub_left hzq _
      _ = ((1-(q(v):ℝ)^(-z.re))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ _ := inv_anti₀ (norm_pos_iff.mpr ((finite_euler_inv_entire v χ).2 z hp)) h

private theorem finite_product_height_bound {A P : Type*} [Fintype P]
    {f : P → A → ℂ → ℂ} (H : A → ℂ → ℝ) (hH : ∀ a z, 0 ≤ H a z) (B : Set ℝ)
    (h : ∀ i, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a (z:ℂ), z.re ∈ B → ‖f i a z‖ ≤ C*(H a z)^N) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a (z:ℂ), z.re ∈ B → ‖∏ i, f i a z‖ ≤ C*(H a z)^N := by
  classical
  choose C N hC hb using h
  refine ⟨∏ i, C i,∑ i,N i,Finset.prod_nonneg (fun i _ ↦ hC i),fun a z hz ↦ ?_⟩
  rw [norm_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hb i a z hz)

private theorem finite_product_lower_bound {A P : Type*} [Fintype P]
    (f : P → A → ℂ → ℂ) (l : ℝ)
    (h : ∀ i, ∃ c > (0:ℝ), ∀ a (z:ℂ), l ≤ z.re → c ≤ ‖f i a z‖) :
    ∃ c > (0:ℝ), ∀ a (z:ℂ), l ≤ z.re → c ≤ ‖∏ i, f i a z‖ := by
  choose c hc hb using h
  refine ⟨∏ i,c i,Finset.prod_pos (fun i _ ↦ hc i),fun a z hz ↦ ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (hc i).le) (fun i _ ↦ hb i a z hz)

/-- Clearing the level multiplier gives a holomorphic function with polynomial bounds on each closed substrip. -/
theorem level_cleared_rho {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) :
    ∃ D R : A → ℂ → ℂ, (∀ a, Differentiable ℂ (D a)) ∧
      (∀ a, DifferentiableOn ℂ (R a) {z | -(1/2:ℝ) < z.re}) ∧
      (∀ l r : ℝ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
        ‖D a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N) ∧
      (∀ l : ℝ, 0 < l → ∃ c > (0:ℝ), ∀ (a : A) (z : ℂ), l ≤ z.re → c ≤ ‖D a z‖) ∧
      (∀ l r : ℝ, -(1/2:ℝ) < l → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : A) (z : ℂ), z.re ∈ Icc l r →
        ‖R a z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N) ∧
      ∀ a (z : ℂ), 0 < z.re → D a z*sLocalRhoFactor (chartₛ(χ a) z) = R a z := by
  classical
  choose d g hd hg hdu hdl hgu he using uniform_arch_clear gen χ
  let H (a : A) (z : ℂ) := 1+(gen.wordLength a:ℝ)+|z.im|
  have hH (a : A) (z : ℂ) : 0 ≤ H a z := by dsimp only [H]; positivity
  let E (v : S) (c : PontryaginDual localIdeles) (z : ℂ) := finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(c) z))
  have hE (v : S) (c : PontryaginDual localIdeles) : Differentiable ℂ (fun z ↦ (E v c z)⁻¹) ∧
      ∀ z : ℂ, 0 < z.re → E v c z ≠ 0 := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    simpa only [E,hi] using finite_euler_inv_entire v.val (c.comp i)
  have hEf (v : S) (l : ℝ) : ∃ C ≥ (0:ℝ), ∀ (c : PontryaginDual localIdeles) (z:ℂ), l ≤ z.re → ‖(E v c z)⁻¹‖ ≤ C := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    obtain ⟨C,hC,h⟩ := (finite_inverse_bounds v.val l l).1
    exact ⟨C,hC,fun c z hz ↦ by simpa only [E,hi] using h (c.comp i) z hz⟩
  have hEfL (v : S) (l : ℝ) (hl : 0<l) : ∃ c > (0:ℝ), ∀ (χ : PontryaginDual localIdeles) (z:ℂ), l ≤ z.re → c ≤ ‖(E v χ z)⁻¹‖ := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    obtain ⟨c,hc,h⟩ := (finite_inverse_bounds v.val l l).2 hl
    exact ⟨c,hc,fun χ z hz ↦ by simpa only [E,hi] using h (χ.comp i) z hz⟩
  let dF (v : S) (a : A) (z : ℂ) := (E v (χ a) z)⁻¹
  let gF (v : S) (a : A) (z : ℂ) := (E v (χ a)⁻¹ (1-z))⁻¹
  let eps (a : A) (z : ℂ) := sLocalEpsilonFactor (chartₛ(χ a) z)
  let D (a : A) (z : ℂ) := (∏ w, d w a z) * ∏ v, dF v a z
  let R (a : A) (z : ℂ) := eps a z * ((∏ w, g w a z) * ∏ v, gF v a z)
  have hD (a : A) : Differentiable ℂ (D a) :=
    (Differentiable.fun_finsetProd fun w _ ↦ hd w a).mul (Differentiable.fun_finsetProd fun v _ ↦ (hE v (χ a)).1)
  have hR (a : A) : DifferentiableOn ℂ (R a) {z | -(1/2:ℝ) < z.re} := by
    apply DifferentiableOn.mul
    · exact (sLocalEpsilonFactor_entire (χ a)).differentiableOn.mono (subset_univ _)
    · apply DifferentiableOn.mul (DifferentiableOn.fun_finsetProd (fun w _ ↦ hg w a))
      exact DifferentiableOn.fun_finsetProd fun v _ ↦ (((hE v (χ a)⁻¹).1).comp
        ((differentiable_const _).sub differentiable_id)).differentiableOn
  refine ⟨D,R,hD,hR,fun l r ↦ ?_,fun l hl ↦ ?_,fun l r hl ↦ ?_,fun a z hz ↦ ?_⟩
  · obtain ⟨C,N,hC,h⟩ := finite_product_height_bound (f := d) H hH (Icc l r) (fun w ↦ by
      obtain ⟨c,hc,hb⟩ := hdu w l r
      exact ⟨c,1,hc,by simpa only [pow_one] using hb⟩)
    obtain ⟨B,k,hB,hb⟩ := finite_product_height_bound (f := dF) H hH (Icc l r) (fun v ↦ by
      obtain ⟨c,hc,hb⟩ := hEf v l
      exact ⟨c,0,hc,fun a z hz ↦ by simpa only [pow_zero,mul_one] using hb (χ a) z hz.1⟩)
    refine ⟨C*B,N+k,mul_nonneg hC hB,fun a z hz ↦ ?_⟩
    change ‖_ * _‖ ≤ (C*B)*(H a z)^(N+k)
    rw [norm_mul,pow_add,mul_mul_mul_comm C B]
    exact mul_le_mul (h a z hz) (hb a z hz) (norm_nonneg _) (mul_nonneg hC (pow_nonneg (hH a z) _))
  · obtain ⟨c,hc,h'⟩ := finite_product_lower_bound d l (fun w ↦ hdl w l hl)
    obtain ⟨b,hb,hb'⟩ := finite_product_lower_bound dF l (fun v ↦ by
      obtain ⟨c,hc,h⟩ := hEfL v l hl
      exact ⟨c,hc,fun a z hz ↦ h (χ a) z hz⟩)
    exact ⟨c*b,mul_pos hc hb,fun a z hz ↦ by simpa only [D,norm_mul] using mul_le_mul (h' a z hz) (hb' a z hz) hb.le (norm_nonneg _)⟩
  · obtain ⟨C,N,hC,h⟩ := finite_product_height_bound (f := g) H hH (Icc l r) (fun w ↦ hgu w l r hl)
    choose B hB hb using fun v : S ↦ hEf v (1-r)
    choose V hV hv using fun v : S ↦ uniform_finite_epsilon gen χ v l r
    let K := (∏ v : S,V v) * (∏ v : S,B v)
    have hKP : 0≤K := mul_nonneg (Finset.prod_nonneg fun v _ ↦ hV v) (Finset.prod_nonneg fun v _ ↦ hB v)
    refine ⟨K*C,N,mul_nonneg hKP hC,fun a z hz ↦ ?_⟩
    have heps : ‖eps a z‖ ≤ ∏ v : S,V v := by
      change ‖sLocalEpsilonFactor (chartₛ(χ a) z)‖ ≤ _
      rw [sLocalEpsilonFactor,norm_mul,norm_prod,norm_prod,
        Finset.prod_eq_one (fun w _ ↦ norm_infiniteLocalEpsilonFactor w _), one_mul]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hv v a z hz)
    have hf : ‖∏ v, gF v a z‖ ≤ ∏ v : S, B v := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hb v (χ a)⁻¹ (1-z) (by simp; linarith [hz.2]))
    change ‖eps a z * ((∏ w, g w a z) * ∏ v, gF v a z)‖ ≤ K*C*(H a z)^N
    rw [norm_mul,norm_mul]
    calc _ ≤ (∏ v : S,V v) * ((C*(H a z)^N)*(∏ v : S,B v)) :=
          mul_le_mul heps (mul_le_mul (h a z hz) hf (norm_nonneg _) (mul_nonneg hC (pow_nonneg (hH a z) _)))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.prod_nonneg fun v _ ↦ hV v)
      _ = _ := by dsimp only [K]; ring
  · have hpos : {y : ℂ | 0 < y.re} ∈ 𝓝 z := Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)
    have hgood := (sLocalRhoFactor_eq_epsilon_mul (S := S) (χ a)).filter_mono (nhdsNE_le_codiscrete z)
    have hnear : (fun y ↦ D a y*sLocalRhoFactor (chartₛ(χ a) y)) =ᶠ[𝓝[≠] z] R a := by
      filter_upwards [hgood,nhdsWithin_le_nhds hpos] with y hy hpy
      rw [hy,dual_sLocal_chart,sLocalHeckeL,sLocalHeckeL,mul_div_mul_comm,← Finset.prod_div_distrib,← Finset.prod_div_distrib]
      dsimp only [D,R,dF,gF,eps,E]
      conv_rhs => rw [show (∏ w,g w a y) = _ from Finset.prod_congr rfl (fun w _ ↦ (he w a y hpy).symm),Finset.prod_mul_distrib]
      have hv : ∀ v : S, (E v (χ a) y)⁻¹ * (E v (χ a) y / E v (χ a)⁻¹ (1-y)) = (E v (χ a)⁻¹ (1-y))⁻¹ := fun v ↦ by
        rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ ((hE v (χ a)).2 y hpy),one_mul]
      have hv' := Finset.prod_congr (s₁ := Finset.univ) rfl (fun v _ ↦ hv v)
      rw [Finset.prod_mul_distrib] at hv'
      dsimp only [E] at hv'
      rw [← hv']
      simp only [div_eq_mul_inv]
      ac_rfl
    have hρ := sLocalRhoFactor_iteratedDeriv_analyticOn (χ a) 0
    rw [iteratedDeriv_zero] at hρ
    have hr := (hR a).differentiableAt (Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show -(1/2:ℝ)<z.re by linarith)))
    exact tendsto_nhds_unique_of_eventuallyEq ((hD a z).continuousAt.mul (hρ z hz).continuousAt).continuousWithinAt
      hr.continuousAt.continuousWithinAt hnear

/-- The finite product in gamma recurrence costs at most a fixed power
of the reciprocal distance to the candidate poles. -/
private theorem shifted_ratio_bound {a b v : ℂ} {m : ℕ} {u : ℕ → ℂ} {δ B : ℝ}
    (hδ : 0 < δ) (hB : ‖b/v‖ ≤ B) (h : a⁻¹ = b⁻¹ * ∏ j ∈ Finset.range m, u j)
    (hu : ∀ j < m, δ ≤ ‖u j‖) : ‖a/v‖ ≤ (δ^m)⁻¹ * B := by
  have hp : δ^m ≤ ‖∏ j ∈ Finset.range m, u j‖ := by
    rw [norm_prod]
    conv_lhs => rw [← Finset.card_range m, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun j hj ↦ hu j (Finset.mem_range.mp hj)
  have he := congrArg Inv.inv h
  simp only [inv_inv,mul_inv] at he
  rw [he,show b * (∏ j ∈ Finset.range m, u j)⁻¹ / v = (∏ j ∈ Finset.range m, u j)⁻¹ * (b/v) by ring,
    norm_mul,norm_inv]
  exact mul_le_mul (inv_anti₀ (pow_pos hδ _) hp) hB (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg hδ.le _))

private theorem arch_ratio_away_from_candidates {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) (w : InfinitePlace F) :
    ∃ (t : A → ℂ) (k : A → ℝ) (step : ℝ),
      (∀ a, (t a).re = 0) ∧ (∀ a, 0 ≤ k a) ∧ (∀ a, ∃ j : ℕ, k a = (j : ℝ)/2) ∧ (step = 2 ∨ step = 1) ∧
      ∀ l r δ : ℝ, 0 < δ → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a (z : ℂ), z.re ∈ Icc l r →
        (∀ j : ℕ, δ ≤ ‖z + t a + (k a : ℂ) + (step:ℂ)*j‖) →
        ‖infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ a) z)) /
          infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ((χ a)⁻¹) (1-z)))‖ ≤
          C*(1+(gen.wordLength a:ℝ)+|z.im|)^N := by
  obtain ⟨t,k,γ,hγ,ht,hk,hhalf,hs,he⟩ := arch_ratio_parameters gen χ w
  have hmain (step : ℝ) (nSteps : ℕ → ℕ)
      (hrec : ∀ (x : ℂ) (n : ℕ), (γ x)⁻¹ = (γ (x+2*(n:ℂ)))⁻¹ *
        ∏ j ∈ Finset.range (nSteps n), (x+(step:ℂ)*j)/(2*Real.pi)) :
      ∀ l r δ : ℝ, 0 < δ → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a (z : ℂ), z.re ∈ Icc l r →
        (∀ j : ℕ, δ ≤ ‖z+t a+(k a:ℂ)+(step:ℂ)*j‖) →
        ‖γ (z+t a+(k a:ℂ)) / γ (1-(z+t a)+(k a:ℂ))‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N := by
    intro l r δ hδ
    obtain ⟨n,hn⟩ := exists_nat_gt (-l)
    have hl : 0 < l+(n:ℝ) := by linarith
    obtain ⟨C,N,hC,h⟩ := uniform_shifted_reflected_gamma gen.wordLength t k ht hk hs l r n (Nat.cast_nonneg _) hl
    let e := δ/‖(2:ℂ)*Real.pi‖
    have hπ : 0 < ‖(2:ℂ)*Real.pi‖ := norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hp : 0 < e := div_pos hδ hπ
    refine ⟨(e^(nSteps n))⁻¹*C,N,mul_nonneg (by positivity) hC,fun a z hz hz' ↦ ?_⟩
    let u := z+t a+(k a:ℂ)
    let v := 1-(z+t a)+(k a:ℂ)
    have hb : ‖γ (u+2*(n:ℂ))/γ v‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N := by
      rcases hγ with hR|hC'
      · rw [hR]; exact (le_max_left _ _).trans (h a z hz)
      · rw [hC']; exact (le_max_right _ _).trans (h a z hz)
    rw [mul_assoc]
    apply shifted_ratio_bound hp hb (hrec u n)
    intro j _
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hz' j) hπ.le
  rcases hγ with hR|hC
  · refine ⟨t,k,2,ht,hk,hhalf,Or.inl rfl,fun l r δ hδ ↦ ?_⟩
    obtain ⟨C,N,hC,h⟩ := hmain 2 id (fun x n ↦ by simpa only [hR,Complex.ofReal_ofNat,id_eq] using inv_Gammaℝ_eq_inv_Gammaℝ_add_mul_prod x n) l r δ hδ
    exact ⟨C,N,hC,fun a z hz hd ↦ by rw [he a z]; exact h a z hz hd⟩
  · refine ⟨t,k,1,ht,hk,hhalf,Or.inr rfl,fun l r δ hδ ↦ ?_⟩
    have hrec (x : ℂ) (n : ℕ) : (γ x)⁻¹ = (γ (x+2*(n:ℂ)))⁻¹ *
        ∏ j ∈ Finset.range (2*n), (x+(1:ℂ)*j)/(2*Real.pi) := by
      simpa only [hC,Nat.cast_mul,Nat.cast_ofNat,one_mul] using inv_Gammaℂ_eq_inv_Gammaℂ_add_mul_prod x (2*n)
    obtain ⟨C,N,hC',h⟩ := hmain 1 (fun n ↦ 2*n) (by simpa only [Complex.ofReal_one] using hrec) l r δ hδ
    exact ⟨C,N,hC',fun a z hz hd ↦ by rw [he a z]; exact h a z hz hd⟩

/-- At a nonzero value all the local factors are regular in their normalized
representatives. This permits passage from a codiscrete estimate to the point. -/
private theorem rho_continuousAt_of_ne_zero (χ : PontryaginDual localIdeles) (z : ℂ)
    (h : sLocalRhoFactor (chartₛ(χ) z) ≠ 0) :
    ContinuousAt (fun y ↦ sLocalRhoFactor (chartₛ(χ) y)) z := by
  let A (w : InfinitePlace F) (y : ℂ) := infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chartₛ(χ) y))
  let B (v : S) (y : ℂ) := finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) y))
  change (∏ w, A w z)*(∏ v, B v z) ≠ 0 at h
  have ha (w : InfinitePlace F) : MeromorphicNFAt (A w) z := by
    obtain ⟨i,hi⟩ := exists_infiniteInsertion_chart (S := S) w
    simpa only [A,hi] using (infiniteLocalTateFactor_spec w).1 (χ.comp i) (mem_univ z)
  have hb (v : S) : MeromorphicNFAt (B v) z := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    simpa only [B,hi] using (finiteLocalTateFactor_spec v.val).1 (χ.comp i) (mem_univ z)
  have analytic {f : ℂ → ℂ} (hn : MeromorphicNFAt f z) (hnz : f z ≠ 0) : ContinuousAt f z :=
    ((meromorphicNFAt_iff_analyticAt_or.mp hn).resolve_right (fun h ↦ hnz h.2.2)).continuousAt
  exact (tendsto_finsetProd Finset.univ (fun w hw ↦ analytic (ha w) ((Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h)) w hw))).mul
    (tendsto_finsetProd Finset.univ (fun v hv ↦ analytic (hb v) ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) v hv)))

/-- Paper: Theorem 6.1.1.1, p. 293. At every prescribed distance from
the progressions of Archimedean candidates, the finite denominator times
the local multiplier grows at most polynomially in height and word length. -/
theorem finite_cleared_rho_off_candidates {A ι : Type*} [CommGroup A] [Finite ι]
    (gen : Group.Generators A ι) (χ : A →* PontryaginDual localIdeles) :
    ∃ (t : InfinitePlace F → A → ℂ) (k : InfinitePlace F → A → ℝ) (s : InfinitePlace F → ℝ),
      (∀ w a, (t w a).re = 0) ∧ (∀ w a, 0 ≤ k w a) ∧ (∀ w a, ∃ j : ℕ, k w a = (j : ℝ)/2) ∧ (∀ w, s w = 2 ∨ s w = 1) ∧
      ∀ l r δ : ℝ, 0 < δ → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a (z : ℂ), z.re ∈ Icc l r →
        (∀ w (j : ℕ), δ ≤ ‖z+t w a+(k w a:ℂ)+(s w:ℂ)*j‖) →
        ‖(∏ v : S, (finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ a) z)))⁻¹) *
          sLocalRhoFactor (chartₛ(χ a) z)‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N := by
  classical
  choose t k s ht hk hhalf hs harch using arch_ratio_away_from_candidates gen χ
  refine ⟨t,k,s,ht,hk,hhalf,hs,fun l r δ hδ ↦ ?_⟩
  let l' := l-1
  let r' := r+1
  let e := δ/2
  have he : 0 < e := half_pos hδ
  choose M N hM hbound using fun w ↦ harch w l' r' e he
  let E (v : S) (ψ : PontryaginDual localIdeles) (z : ℂ) := finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(ψ) z))
  let D (a : A) (z : ℂ) := ∏ v : S, (E v (χ a) z)⁻¹
  let hgt (a : A) (z : ℂ) := 1+(gen.wordLength a:ℝ)+|z.im|
  have hh (a : A) (z : ℂ) : 0 ≤ hgt a z := by dsimp only [hgt]; positivity
  have hE (v : S) (c : PontryaginDual localIdeles) : Differentiable ℂ (fun z ↦ (E v c z)⁻¹) := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    simpa only [E,hi] using (finite_euler_inv_entire v.val (c.comp i)).1
  have hEf (v : S) : ∃ B ≥ (0:ℝ), ∀ (c : PontryaginDual localIdeles) (z : ℂ),
      1-r' ≤ z.re → ‖(E v c z)⁻¹‖ ≤ B := by
    obtain ⟨i,hi⟩ := exists_finiteInsertion_chart v
    obtain ⟨b,hb,h⟩ := (finite_inverse_bounds v.val (1-r') (1-r')).1
    exact ⟨b,hb,fun c z hz ↦ by simpa only [E,hi] using h (c.comp i) z hz⟩
  choose B hB hb using hEf
  choose V hV hv using fun v : S ↦ uniform_finite_epsilon gen χ v l' r'
  let C := (∏ w, M w)*(∏ v, V v)*(∏ v, B v)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ ↦ hM w)
    (Finset.prod_nonneg fun v _ ↦ hV v)) (Finset.prod_nonneg fun v _ ↦ hB v)
  refine ⟨C,∑ w,N w,hC,fun a z hz hnodes ↦ ?_⟩
  change ‖D a z * _‖ ≤ C*(hgt a z)^_
  by_cases hρ : sLocalRhoFactor (chartₛ(χ a) z) = 0
  · rw [hρ,mul_zero,norm_zero]; exact mul_nonneg hC (pow_nonneg (hh a z) _)
  have hDa : Differentiable ℂ (D a) := Differentiable.fun_finsetProd fun v _ ↦ hE v (χ a)
  have hc := (hDa z).continuousAt.mul (rho_continuousAt_of_ne_zero (χ a) z hρ)
  have hw : ∀ᶠ y : ℂ in 𝓝 z, y.re ∈ Icc l' r' ∧ dist y z < e := by
    have h₁ : l' < z.re := by dsimp [l']; linarith [hz.1]
    have h₂ : z.re < r' := by dsimp [r']; linarith [hz.2]
    filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (show z.re ∈ Ioo l' r' from ⟨h₁,h₂⟩),Metric.ball_mem_nhds z he] with y hy hd
    exact ⟨Ioo_subset_Icc_self hy,hd⟩
  have hBnd : ContinuousAt (fun y ↦ C*(hgt a y)^(∑ w,N w)) z := by dsimp [hgt]; fun_prop
  apply le_of_tendsto_of_tendsto (hc.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) (hBnd.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
  filter_upwards [nhdsWithin_le_nhds hw,nhdsNE_le_codiscrete z (sLocalRhoFactor_eq_epsilon_mul (S := S) (χ a))] with y hy hρy
  by_cases hD : D a y = 0
  · change ‖D a y * _‖ ≤ _; rw [hD,zero_mul,norm_zero]; exact mul_nonneg hC (pow_nonneg (hh a y) _)
  have hfin (v : S) : E v (χ a) y ≠ 0 := by
    have hn := Finset.prod_ne_zero_iff.mp hD v (Finset.mem_univ v)
    exact fun h ↦ hn (by rw [h,inv_zero])
  let G (w : InfinitePlace F) := infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ a) y)) /
    infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ((χ a)⁻¹) (1-y)))
  have hG : ‖∏ w,G w‖ ≤ (∏ w,M w)*(hgt a y)^∑ w,N w := by
    rw [norm_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro w _
    apply hbound w a y hy.1
    intro j
    let c := t w a+(k w a:ℂ)+(s w:ℂ)*j
    have hn := hnodes w j
    have hd := norm_sub_norm_le (z+c) (y+c)
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm,dist_comm] at hd
    dsimp only [c] at hd
    simp only [← add_assoc] at hd
    dsimp only [e] at hy ⊢
    linarith [hy.2]
  have heps : ‖sLocalEpsilonFactor (chartₛ(χ a) y)‖ ≤ ∏ v,V v := by
    rw [sLocalEpsilonFactor,norm_mul,norm_prod,norm_prod,Finset.prod_eq_one (fun w _ ↦ norm_infiniteLocalEpsilonFactor w _),one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hv v a y hy.1)
  have hf : ‖∏ v, (E v (χ a)⁻¹ (1-y))⁻¹‖ ≤ ∏ v,B v := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hb v (χ a)⁻¹ (1-y) (by simp; linarith [hy.1.2]))
  have hprod : D a y * sLocalRhoFactor (chartₛ(χ a) y) = (∏ w,G w) * sLocalEpsilonFactor (chartₛ(χ a) y) * ∏ v,(E v (χ a)⁻¹ (1-y))⁻¹ := by
    rw [hρy,dual_sLocal_chart,sLocalHeckeL,sLocalHeckeL,mul_div_mul_comm,← Finset.prod_div_distrib,← Finset.prod_div_distrib]
    have heq (v : S) : (E v (χ a) y)⁻¹ * (E v (χ a) y / E v (χ a)⁻¹ (1-y)) = (E v (χ a)⁻¹ (1-y))⁻¹ := by
      rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (hfin v),one_mul]
    have hp := Finset.prod_congr (s₁ := Finset.univ) rfl (fun v _ ↦ heq v)
    rw [Finset.prod_mul_distrib] at hp
    rw [← hp]
    dsimp only [D,G,E]
    ac_rfl
  change ‖D a y * _‖ ≤ _
  rw [hprod,norm_mul,norm_mul]
  calc
    _ ≤ ((∏ w,M w)*(hgt a y)^∑ w,N w)*(∏ v,V v)*(∏ v,B v) :=
      mul_le_mul (mul_le_mul hG heps (norm_nonneg _) (mul_nonneg (Finset.prod_nonneg fun w _ ↦ hM w) (pow_nonneg (hh a y) _)))
        hf (norm_nonneg _) (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ ↦ hM w) (pow_nonneg (hh a y) _)) (Finset.prod_nonneg fun v _ ↦ hV v))
    _ = _ := by dsimp only [C]; ring

end LocalFactors

end RelativeMultiplierBounds

section CauchyTruncation

open Filter

private theorem eventually_word_ball {A D ι : Type*} [Group A] [Finite ι]
    (gen : Group.Generators A ι) (e : A → D) (E : FiniteExhaustion (univ : Set D)) (n : ℕ) :
    ∃ m : ℕ, ∀ k ≥ m, ∀ a, gen.wordLength a ≤ n → e a ∈ E k := by
  classical
  have hf : {a | gen.wordLength a ≤ n}.Finite := by
    refine ((List.finite_length_le (ι × Bool) n).image gen.wordProd).subset ?_
    intro a ha
    obtain ⟨w, hw, rfl⟩ := (gen.wordLength_le_iff a).mp ha
    exact ⟨w,hw,rfl⟩
  have hex (a : A) : ∃ k, e a ∈ E k := by
    apply mem_iUnion.mp
    rw [E.iUnion_eq]
    trivial
  choose k hk using hex
  exact ⟨hf.toFinset.sup k,fun j hj a ha ↦ E.mono ((Finset.le_sup (hf.mem_toFinset.mpr ha)).trans hj) (hk a)⟩

private theorem cauchy_truncated_joint_values {Y A D I : Type*}
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    (S : I → Set ℝ) (len : A → ℕ) (embed : A → D) (E : FiniteExhaustion (univ : Set D))
    (hball : ∀ n, ∃ m : ℕ, ∀ j ≥ m, ∀ a, len a ≤ n → embed a ∈ E j)
    (J : A → ℂ → Y →ₗ[ℂ] ℂ) (p : I × ℕ × ℕ → Seminorm ℂ Y) (hp : WithSeminorms p)
    (hpbound : ∀ d k N x, IsLUB {r : ℝ | ∃ (a : A) (z : ℂ), z.re ∈ S d ∧
      r = (1 + (len a : ℝ))^k * (1 + |z.im|)^N * ‖J a z x‖} (p (d,k,N) x))
    (g : A → ℂ → ℂ) (P : ℕ → Y)
    (hg : ∀ d k N, ∃ C : ℝ, ∀ a (z : ℂ), z.re ∈ S d →
      (1+(len a : ℝ))^k * (1+|z.im|)^N * ‖g a z‖ ≤ C)
    (hP : ∀ n a z, J a z (P n) = @ite _ (embed a ∈ E n) (Classical.propDecidable _) (g a z) 0) :
    CauchySeq P := by
  classical
  apply hp.hasBasis_zero_ball.uniformity_of_nhds_zero_swapped.cauchySeq_iff.mpr
  intro ⟨s,ε⟩ hε
  have tail (j : I × ℕ × ℕ) : ∃ m : ℕ, ∀ l ≥ m, ∀ k ≥ m, p j (P l - P k) < ε := by
    obtain ⟨C,hC⟩ := hg j.1 (j.2.1+1) j.2.2
    obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
    obtain ⟨m,hm⟩ := hball n
    have he : 0 < ε := hε
    have hbig : C/(1+(n:ℝ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ he] at hn
      nlinarith
    refine ⟨m,fun l hl k hk ↦ lt_of_le_of_lt ((hpbound j.1 j.2.1 j.2.2 _).2 ?_) (max_lt he hbig)⟩
    rintro _ ⟨a,z,hz,rfl⟩
    change (1+(len a:ℝ))^j.2.1 * (1+|z.im|)^j.2.2 * ‖(J a z) (P l - P k)‖ ≤ _
    rw [map_sub,hP,hP]
    by_cases ha : len a ≤ n
    · simp [hm l hl a ha, hm k hk a ha]
    · have hw : 1+(n:ℝ) ≤ 1+(len a:ℝ) := by exact_mod_cast Nat.add_le_add_left (le_of_not_ge ha) 1
      have hterm : (1+(len a:ℝ))^j.2.1 * (1+|z.im|)^j.2.2 * ‖g a z‖ ≤ C/(1+(n:ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc _ ≤ ((1+(len a:ℝ))^j.2.1 * (1+|z.im|)^j.2.2 * ‖g a z‖) * (1+(len a:ℝ)) :=
                mul_le_mul_of_nonneg_left hw (by positivity)
          _ = (1+(len a:ℝ))^(j.2.1+1) * (1+|z.im|)^j.2.2 * ‖g a z‖ := by rw [pow_succ]; ring
          _ ≤ C := hC a z hz
      split_ifs <;> simp only [sub_self,sub_zero,zero_sub,norm_neg,norm_zero,mul_zero]
      · exact le_max_left _ _
      · exact hterm.trans (le_max_right _ _)
      · exact hterm.trans (le_max_right _ _)
      · exact le_max_left _ _
  choose N hN using tail
  refine ⟨s.sup N,fun l hl k hk ↦ ?_⟩
  change P l - P k ∈ (s.sup p).ball 0 ε
  rw [Seminorm.mem_ball_zero]
  exact Seminorm.finset_sup_apply_lt hε fun j hj ↦ hN j l ((Finset.le_sup hj).trans hl)
    k ((Finset.le_sup hj).trans hk)

private theorem exists_clm_of_truncations {X Y B D : Type*}
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [ContinuousSMul ℂ Y] [T2Space Y] [CompleteSpace Y]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [T2Space B]
    (E : FiniteExhaustion (univ : Set D)) (ev : Y →L[ℂ] (D → B))
    (f : D → X → B) (T : ℕ → X →L[ℂ] Y) (hc : ∀ x, CauchySeq (fun n ↦ T n x))
    (ht : ∀ n x a, ev (T n x) a = @ite _ (a ∈ E n) (Classical.propDecidable _) (f a x) 0) :
    ∃ M : X →L[ℂ] Y, ∀ x a, ev (M x) a = f a x := by
  classical
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hc x)
  have h : Tendsto (fun n x ↦ T n x) atTop (𝓝 g) := tendsto_pi_nhds.mpr hg
  let M : X →L[ℂ] Y := continuousLinearMapOfTendsto T h
  refine ⟨M,fun x a ↦ ?_⟩
  change ev (g x) a = f a x
  have ha : ∃ k, a ∈ E k := by apply mem_iUnion.mp; rw [E.iUnion_eq]; trivial
  obtain ⟨k,hk⟩ := ha
  refine tendsto_nhds_unique (((continuous_apply a).comp ev.continuous).continuousAt.tendsto.comp (hg x)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ((ht n x a).trans (ite_eq_left (E.mono hn hk))).symm

end CauchyTruncation

open Classical in
/-- Translate the indicator of the one-point structural stage to the given point. -/
private theorem exists_schwartzBruhat_singleton {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [DiscreteTopology A] (χ : A) :
    ∃ e : SchwartzBruhat A, ∀ ω : A, e ω = if ω = χ then 1 else 0 := by
  classical
  let B : Subgroup A := ⊥
  have hB : IsCompact (B : Set A) := (Subgroup.coe_bot : ((⊥ : Subgroup A) : Set A) = {1}) ▸ isCompact_singleton
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : CompactSpace (lcaAnnihilator B) :=
    isCompact_iff_compactSpace.mp (isCompact_lcaAnnihilator B (isOpen_discrete _))
  let a : BruhatStructuralPair A :=
    ⟨(B, OrderDual.toDual B), isOpen_discrete _, isCompactlyGeneratedGroup_of_compact,
      ⟨isClosed_discrete _, isOpen_lcaAnnihilator B hB,
        isCompactlyGeneratedGroup_of_compact (G := lcaAnnihilator B)⟩, le_rfl⟩
  let : Subsingleton a.quotient := QuotientGroup.subsingleton_iff.mpr
    (top_unique fun x _ ↦ x.property)
  let : Unique a.quotient := uniqueOfSubsingleton 1
  let Y := Multiplicative (ElementaryLieGroup 0 0 0 PUnit)
  let : Unique Y := uniqueOfSubsingleton 1
  let e : ElementaryLCAPresentation a.quotient :=
    ⟨0, 0, 0, PUnit, (MulEquiv.ofUnique : a.quotient ≃* Y).toContinuousMulEquiv
      (fun S ↦ iff_of_true (isOpen_discrete _) (isOpen_discrete _))⟩
  have hconst : (fun _ ↦ (1 : ℂ)) ∈ elementarySchwartzSubmodule 0 0 0 PUnit := by
    refine ⟨fun _ _ ↦ contDiff_const, fun i ↦ ?_⟩
    rw [Subsingleton.elim i (0, 0, 0, 0), elementarySchwartzBound_zero]
    simp
  let t : SchwartzBruhatStage e := ⟨_, hconst⟩
  let w : SchwartzBruhat A := schwartzBruhatStageInclusion a e t
  refine ⟨schwartzBruhatTranslate χ w, fun ω ↦ ?_⟩
  exact (schwartzBruhatStageRealization_apply a e t (χ⁻¹ * ω)).trans (by
    by_cases h : ω = χ
    · have hm : χ⁻¹ * ω ∈ a.val.1 := by change χ⁻¹ * ω ∈ B; simp [B, h]
      rw [dite_eq_left hm, ite_eq_left h]
    · have hm : χ⁻¹ * ω ∉ a.val.1 := by
        change χ⁻¹ * ω ∉ B
        simpa [B, inv_mul_eq_one, eq_comm] using h
      rw [dite_eq_right hm, ite_eq_right h])
section ChartwiseMultiplier

open Filter
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul
open scoped TensorProduct

local notation "closedStrips(" I ")" => {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ (I : Set ℝ)}

private theorem delta_tensor_maps {D B : Type*} [CommGroup D] [TopologicalSpace D]
    [IsTopologicalGroup D] [DiscreteTopology D] [T2Space (SchwartzBruhat D)]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [PolynormableSpace ℂ B] [T2Space B]
    (j : Completion (InductiveTensor (SchwartzBruhat D) B) →L[ℂ] (D → B))
    (hj : ∀ (u : SchwartzBruhat D) (b : B) (w : D), j (Completion.coe' (α := InductiveTensor (SchwartzBruhat D) B) (u ⊗ₜ[ℂ] b)) w = u w • b)
    (w : D) : ∃ δ : B →L[ℂ] Completion (InductiveTensor (SchwartzBruhat D) B),
      ∀ b a, j (δ b) a = @ite _ (a = w) (Classical.propDecidable _) b 0 := by
  classical
  obtain ⟨u,hu⟩ := exists_schwartzBruhat_singleton w
  let A := SchwartzBruhat D
  let T := InductiveTensor A B
  have h := ((continuous_inductiveTensor_iff (LinearMap.id (R := ℂ) (M := T))).mp continuous_id).1 u
  let L : B →L[ℂ] T := ⟨TensorProduct.mk ℂ A B u,h⟩
  let J : T →L[ℂ] Completion T := Completion.toComplL
  refine ⟨J.comp L,fun b a ↦ ?_⟩
  change j (Completion.coe' (α := T) (u ⊗ₜ[ℂ] b)) a = _
  have := hj u b a
  rw [hu] at this
  split_ifs at this ⊢ with ha <;> simpa using this

private theorem joint_weight_mul_bound {A : Type*} (len : A → ℕ) (T : Set ℝ)
    (m f : A → ℂ → ℂ)
    (hm : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ a (z : ℂ), z.re ∈ T →
      ‖m a z‖ ≤ C*(1+(len a:ℝ)+|z.im|)^n)
    (hf : ∀ j N : ℕ, ∃ C : ℝ, ∀ a (z : ℂ), z.re ∈ T →
      (1+(len a:ℝ))^j*(1+|z.im|)^N*‖f a z‖ ≤ C) (j N : ℕ) :
    ∃ C : ℝ, ∀ a (z : ℂ), z.re ∈ T →
      (1+(len a:ℝ))^j*(1+|z.im|)^N*‖m a z * f a z‖ ≤ C := by
  obtain ⟨C,n,hC,hm⟩ := hm
  obtain ⟨B,hB⟩ := hf (j+n) (N+n)
  refine ⟨C*B,fun a z hz ↦ ?_⟩
  let L := 1+(len a:ℝ)
  let H := 1+|z.im|
  have hb : 1+(len a:ℝ)+|z.im| ≤ L*H := by
    dsimp only [L,H]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (len a)) (abs_nonneg z.im)]
  have h' := (hm a z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) hC)
  change L^j*H^N*‖m a z*f a z‖ ≤ C * B
  rw [norm_mul]
  calc _ ≤ L^j*H^N*(C*(L*H)^n*‖f a z‖) := by gcongr
    _ = C*(L^(j+n)*H^(N+n)*‖f a z‖) := by rw [pow_add,pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB a z hz) hC

private theorem exists_chartwise_multiplier {X Y D : Type*}
    [CommGroup D] [Countable D] [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [BarrelledSpace ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [UniformSpace Y] [IsUniformAddGroup Y] [ContinuousSMul ℂ Y] [PolynormableSpace ℂ Y] [T2Space Y] [CompleteSpace Y]
    {I O : Set ℝ} [T2Space (SchwartzBergman O)] (j : X →L[ℂ] (D → SchwartzBergman I)) (e : Y →L[ℂ] (D → SchwartzBergman O))
    (δ : D → SchwartzBergman O →L[ℂ] Y)
    (hδ : ∀ a b w, e (δ a b) w = @ite _ (w=a) (Classical.propDecidable _) b 0)
    (M : D → SchwartzBergman I →L[ℂ] SchwartzBergman O)
    (m : D → ℂ → ℂ) (hM : ∀ w f z, z.re ∈ O → (M w f).val z = m w z * f.val z)
    (hs : ∀ x, ∃ Λ : Subgroup D, Λ.FG ∧ ∀ w ∉ Λ, j x w = 0)
    (hp : ∀ (Λ : Subgroup D), Λ.FG → ∀ {n : ℕ} (gen : Group.Generators Λ (Fin n))
      (W : Submodule ℂ Y), (∀ y, y ∈ W ↔ ∀ w ∉ Λ, e y w = 0) →
      ∃ p : closedStrips(O) × ℕ × ℕ → Seminorm ℂ W, WithSeminorms p ∧
        ∀ d k N (x : W), IsLUB {r : ℝ | ∃ (a : Λ) (z : ℂ), z.re ∈ Icc d.val.1 d.val.2 ∧
          r = (1+(gen.wordLength a:ℝ))^k*(1+|z.im|)^N*‖(e x.val a.val).val z‖} (p (d,k,N) x))
    (hb : ∀ (Λ : Subgroup D), Λ.FG → ∀ {n : ℕ} (gen : Group.Generators Λ (Fin n))
      (d : closedStrips(O)), ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : Λ) (z : ℂ), z.re ∈ Icc d.val.1 d.val.2 →
        ‖m a.val z‖ ≤ C * (1+(gen.wordLength a:ℝ)+|z.im|)^N)
    (hx : ∀ (Λ : Subgroup D), Λ.FG → ∀ {n : ℕ} (gen : Group.Generators Λ (Fin n))
      (d : closedStrips(O)) (x : X) (k N : ℕ), ∃ C : ℝ, ∀ (a : Λ) (z : ℂ), z.re ∈ Icc d.val.1 d.val.2 →
        (1+(gen.wordLength a:ℝ))^k*(1+|z.im|)^N*‖(j x a.val).val z‖ ≤ C) :
    ∃ T : X →L[ℂ] Y, ∀ x w, e (T x) w = M w (j x w) := by
  classical
  let E := (Set.to_countable (univ : Set D)).finiteExhaustion
  let T (n : ℕ) : X →L[ℂ] Y := ∑ a ∈ (E.finite n).toFinset,
    (δ a).comp ((M a).comp ((ContinuousLinearMap.proj (R := ℂ) a).comp j))
  have hT (n : ℕ) (x : X) (w : D) : e (T n x) w = if w ∈ E n then M w (j x w) else 0 := by
    simp only [T,FunLike.coe_sum,Finset.sum_apply, map_sum,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hδ, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
  refine exists_clm_of_truncations E e (fun w x ↦ M w (j x w)) T (fun x ↦ ?_) hT
  obtain ⟨Λ,hΛ,hs⟩ := hs x
  obtain ⟨n,⟨gen⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp ((Group.fg_iff_subgroup_fg Λ).mpr hΛ)
  let W : Submodule ℂ Y := ⨅ w, ⨅ (_ : w ∉ Λ), ((ContinuousLinearMap.proj (R := ℂ) w).comp e).ker
  let : IsUniformAddGroup W := W.toAddSubgroup.isUniformAddGroup
  have hW (y : Y) : y ∈ W ↔ ∀ w ∉ Λ, e y w = 0 := by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]; rfl
  let P (k : ℕ) : W := ⟨T k x,(hW _).mpr fun w hw ↦ by rw [hT,hs w hw,map_zero]; simp⟩
  obtain ⟨p,hp,hlub⟩ := hp Λ hΛ gen W hW
  let Z (a : Λ) (z : ℂ) : W →ₗ[ℂ] ℂ := (LinearMap.proj z).comp ((schwartzBergmanSubmodule O).subtype.comp
    ((LinearMap.proj a.val).comp (e.toLinearMap.comp W.subtype)))
  have hc : CauchySeq P := by
    refine cauchy_truncated_joint_values (fun d : closedStrips(O) ↦ Icc d.val.1 d.val.2)
      gen.wordLength Subtype.val E (eventually_word_ball gen Subtype.val E) Z p hp hlub
      (fun a z ↦ (M a.val (j x a.val)).val z) P (fun d k N ↦ ?_) (fun l a z ↦ ?_)
    · obtain ⟨C,hC⟩ := joint_weight_mul_bound gen.wordLength (Icc d.val.1 d.val.2)
        (fun a ↦ m a.val) (fun a ↦ (j x a.val).val) (hb Λ hΛ gen d) (hx Λ hΛ gen d x) k N
      exact ⟨C,fun a z hz ↦ (by rw [hM _ _ _ (d.property.2 hz)]; exact hC a z hz)⟩
    · change (e (T l x) a.val).val z = _
      rw [hT]
      split_ifs <;> rfl
  exact W.subtypeL.uniformContinuous.comp_cauchySeq hc

end ChartwiseMultiplier

section RelativeChartMultipliers

open scoped TensorProduct
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
  (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)

local notation "Γ" => PontryaginDual m.toMonoidHom.ker
local notation "T(" B ")" => Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman B))
local notation "j(" B "," o "," c "," b ")" => (existsUnique_relativeCauchyRealization m hm hsurj B o c b).exists.choose

include σ hσ in
private theorem relativeChartwise_multiplier
    (I O : Set ℝ) (oi : IsOpen I) (ci : I.OrdConnected) (ni : I.Nonempty)
    (oo : IsOpen O) (co : O.OrdConnected) (no : O.Nonempty) (hsub : O ⊆ I)
    (f : Γ → ℂ → ℂ)
    (hS : ∀ w : Γ, ∃ L : SchwartzBergman I →L[ℂ] SchwartzBergman O, ∀ x,
      EqOn (L x).val (fun z ↦ f w z * x.val z) (Complex.re ⁻¹' O))
    (hB : ∀ (Λ : Subgroup Γ), Λ.FG → ∀ {n : ℕ} (gen : Group.Generators Λ (Fin n))
      (l r : ℝ), l ≤ r → Icc l r ⊆ O → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
        ∀ (a : Λ) (z : ℂ), z.re ∈ Icc l r → ‖f a.val z‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N) :
    ∃ M : T(I) →L[ℂ] T(O), ∀ x w,
      EqOn (j(O,oo,co,no) (M x) w).val (fun z ↦ f w z * (j(I,oi,ci,ni) x w).val z) (Complex.re ⁻¹' O) := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman O) := (schwartzBergman_frechet O oo co no).2.2.1
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I) := (schwartzBergman_frechet I oi ci ni).2.2.1
  let : Countable Γ := normOne_dual_countable m hm
  let : PolynormableSpace ℂ T(O) := polynormableSpace_completion
  let : PolynormableSpace ℂ T(I) := polynormableSpace_completion
  let : ContinuousSMul ℂ T(I) := PolynormableSpace.continuousSMul ℂ _
  let : ContinuousSMul ℂ T(O) := PolynormableSpace.continuousSMul ℂ _
  let : BarrelledSpace ℂ T(I) := (relativeChart_coordinates_properties m hm hsurj I oi ci ni σ hσ).2
  have hO := relativeChart_coordinates_properties m hm hsurj O oo co no σ hσ
  let HD := delta_tensor_maps (j(O,oo,co,no))
    (existsUnique_relativeCauchyRealization m hm hsurj O oo co no).exists.choose_spec
  let δ (w : Γ) := (HD w).choose
  have hδ (w : Γ) := (HD w).choose_spec
  let M (w : Γ) := (hS w).choose
  have hM (w : Γ) := (hS w).choose_spec
  have hs (x : T(I)) : ∃ Λ : Subgroup Γ, Λ.FG ∧ ∀ w ∉ Λ, j(I,oi,ci,ni) x w = 0 := by
    refine (exists_relativeCauchy_characterStage m hm hsurj I oi ci ni x).elim fun Λ hΛ ↦ ?_
    refine hΛ.elim fun hfg H ↦ ?_
    exact H.elim fun _ h ↦ ⟨Λ,hfg,fun w hw ↦ relativeBergman_ext fun s hs ↦ (h.2.2 s hs).2 w hw⟩
  refine (exists_chartwise_multiplier (X := T(I)) (Y := T(O)) (D := Γ) (j(I,oi,ci,ni)) (j(O,oo,co,no)) δ hδ M f
    (fun w x z hz ↦ hM w x hz) hs ?_ ?_ ?_).elim fun T hT ↦ ?_
  · intro Λ hΛ n gen W hW
    exact relativeChart_supported_seminorms m hm hsurj O oo co no Λ hΛ gen W hW hO.1 hO.2
  · intro Λ hΛ n gen d
    exact hB Λ hΛ gen _ _ d.property.1 d.property.2
  · intro Λ hΛ n gen d x k N
    refine (chart_angular_restriction m hm Λ).elim fun R hR ↦ ?_
    exact relativeChart_joint_values_bounded m hm hsurj Λ R hR gen I oi ci ni x
      d.property.1 (d.property.2.trans hsub) k N
  · exact ⟨T,fun x w z hz ↦ (congrArg (fun b : SchwartzBergman O ↦ b.val z) (hT x w)).trans (hM w _ hz)⟩

end RelativeChartMultipliers
section ScalarChartMaps

open Filter Complex
open scoped ENNReal Topology NumberField.AdeleRing

private theorem schwartzBergman_strip_multiplier
    (I J : Set ℝ) (hI : J ⊆ I) (R : ℂ → ℂ)
    (hR : DifferentiableOn ℂ R (Complex.re ⁻¹' J))
    (hg : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J →
      ∃ C ≥ (0 : ℝ), ∃ m : ℕ, ∀ z ∈ Complex.re ⁻¹' Icc a b, ‖R z‖ ≤ C * ‖z‖ ^ m) :
    ∃ L : SchwartzBergman I →L[ℂ] SchwartzBergman J, ∀ f, EqOn (L f).val (fun z ↦ R z * f.val z) (Complex.re ⁻¹' J) := by
  classical
  have hbound (C : ℝ) (m N : ℕ) (f : SchwartzBergman I) (z : ℂ)
      (hz : ‖R z‖ ≤ C * ‖z‖ ^ m) :
      ‖z ^ N * (R z * f.val z)‖ ≤ C * ‖z ^ (N + m) * f.val z‖ := by
    simp only [norm_mul, norm_pow, pow_add]
    calc
      ‖z‖ ^ N * (‖R z‖ * ‖f.val z‖) = ‖R z‖ * (‖z‖ ^ N * ‖f.val z‖) := by ring
      _ ≤ (C * ‖z‖ ^ m) * (‖z‖ ^ N * ‖f.val z‖) := by gcongr
      _ = C * (‖z‖ ^ N * ‖z‖ ^ m * ‖f.val z‖) := by ring
  have hmem (f : SchwartzBergman I) :
      (Complex.re ⁻¹' J).indicator (fun z ↦ R z * f.val z) ∈ schwartzBergmanSubmodule J := by
    refine ⟨fun z hz ↦ indicator_of_notMem hz _, ?_, ?_⟩
    · exact (hR.mul (f.property.2.1.mono (preimage_mono hI))).congr
        (fun z hz ↦ indicator_of_mem hz _)
    · intro a b hab hsub N
      obtain ⟨C, hC, m, hm⟩ := hg a b hab hsub
      obtain ⟨B, hB⟩ := f.property.2.2 a b hab (hsub.trans hI) (N + m)
      refine ⟨C * B, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      change ‖z ^ N * (Complex.re ⁻¹' J).indicator (fun w ↦ R w * f.val w) z‖ ≤ C * B
      have hz' : z ∈ (Complex.re ⁻¹' J) := hsub hz
      rw [indicator_of_mem hz']
      exact (hbound C m N f z (hm z hz)).trans
        (mul_le_mul_of_nonneg_left (hB ⟨z, hz, rfl⟩) hC)
  let T (f : SchwartzBergman I) : (SchwartzBergman J) :=
    ⟨(Complex.re ⁻¹' J).indicator (fun z ↦ R z * f.val z), hmem f⟩
  have hT (f : SchwartzBergman I) : EqOn (T f).val (fun z ↦ R z * f.val z) (Complex.re ⁻¹' J) := by
    intro z hz
    change (Complex.re ⁻¹' J).indicator (fun w ↦ R w * f.val w) z = R z * f.val z
    exact indicator_of_mem hz _
  let L : SchwartzBergman I →ₗ[ℂ] (SchwartzBergman J) :=
    { toFun := T
      map_add' := fun f g ↦ relativeBergman_ext (fun z hz ↦ by
        change (T (f + g)).val z = (T f).val z + (T g).val z
        rw [hT (f + g) hz, hT f hz, hT g hz]
        exact mul_add _ _ _)
      map_smul' := fun c f ↦ relativeBergman_ext (fun z hz ↦ by
        change (T (c • f)).val z = c * (T f).val z
        rw [hT (c • f) hz, hT f hz]
        change R z * (c * f.val z) = c * (R z * f.val z)
        exact mul_left_comm _ _ _) }
  let P (J : Set ℝ) (i : J × ℕ) : Seminorm ℂ (SchwartzBergman J) :=
    Seminorm.of (fun f ↦ (eLpNorm (weightedVerticalTrace i.1 i.2 f.val) 2 volume).toReal)
      (schwartzBergman_l2_seminorm J i).1 (schwartzBergman_l2_seminorm J i).2
  have hP (J : Set ℝ) : WithSeminorms (P J) :=
    withGeneratingSeminorms_spec (schwartzBergmanSubmodule J) (P J)
  refine ⟨⟨L, ?_⟩, hT⟩
  apply (hP J).continuous_of_continuous_comp L
  rintro ⟨a, N⟩
  have ha : Icc (a : ℝ) a ⊆ J := by
    simpa only [Icc_self, singleton_subset_iff] using a.property
  obtain ⟨C, hC, m, hm⟩ := hg a a le_rfl ha
  let b : I := ⟨a, hI a.property⟩
  let c : ℝ≥0 := ⟨C, hC⟩
  apply Seminorm.continuous_of_le (q := c • P I (b, N + m))
    (((hP I).continuous_seminorm (b, N + m)).const_smul c)
  intro f
  let u := weightedVerticalTrace a N (T f).val
  let v := weightedVerticalTrace b (N + m) f.val
  have hu : MemLp u 2 volume :=
    schwartzBergman_trace_memLp J a 2 (by norm_num) (by norm_num) N (T f)
  have hv : MemLp v 2 volume :=
    schwartzBergman_trace_memLp I b 2 (by norm_num) (by norm_num) (N + m) f
  have hle (t : ℝ) : ‖u t‖ ≤ ‖(C • v) t‖ := by
    let z : ℂ := (a : ℝ) + (t : ℂ) * Complex.I
    have hz : z ∈ Complex.re ⁻¹' Icc (a : ℝ) a := by simp [z]
    change ‖z ^ N * (T f).val z‖ ≤ ‖C • (z ^ (N + m) * f.val z)‖
    rw [hT f (ha hz), norm_smul, Real.norm_of_nonneg hC]
    exact hbound C m N f z (hm z hz)
  change lpNorm u 2 volume ≤ C * lpNorm v 2 volume
  have hnorm : (‖C‖₊ : ℝ) = C := Real.norm_of_nonneg hC
  rw [← hnorm, ← lpNorm_const_smul]
  exact ENNReal.toReal_mono (hv.const_smul C).eLpNorm_ne_top
    (eLpNorm_mono hu.aestronglyMeasurable hle)

private theorem sLocalCechBergman_rho_bound (χ : PontryaginDual Jₛ)
    (a b : ℝ) (_hab : a ≤ b) (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∃ n : ℕ, ∀ z ∈ Complex.re ⁻¹' Icc a b, ‖sLocalRhoFactor (twist(χ, z))‖ ≤ C * ‖z‖ ^ n := by
  obtain ⟨C, T, hC, hT, hbound⟩ := exists_norm_sLocalRhoFactor_le χ (x₁ := b) ha
  let n := ⌈(Module.finrank ℚ F : ℝ) * (b - 1/2)⌉₊
  let M := max 1 T
  have hd (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ (fun w ↦ sLocalRhoFactor (twist(χ, w))) z := by
    simpa only [iteratedDeriv_zero] using sLocalRhoFactor_iteratedDeriv_analyticOn χ 0 z hz
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := b) |>.reProdIm
    (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn
      (f := fun z ↦ sLocalRhoFactor (twist(χ, z)) / z ^ n) (fun z hz ↦
        ((hd z (ha.trans_le hz.1.1)).continuousAt.div (continuousAt_id.pow n)
          (pow_ne_zero n (fun h ↦ (ha.trans_le hz.1.1).ne' (congrArg Complex.re h)))).continuousWithinAt)
  refine ⟨max C D, hC.le.trans (le_max_left _ _), n, fun z hz ↦ ?_⟩
  by_cases h : |z.im| ≤ M
  · have hq := hD z ⟨hz, abs_le.mp h⟩
    rw [norm_div, norm_pow] at hq
    have hnz : z ≠ 0 := fun he ↦ (ha.trans_le hz.1).ne' (congrArg Complex.re he)
    exact ((div_le_iff₀ (pow_pos (norm_pos_iff.mpr hnz) _)).mp hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hlarge := (lt_of_not_ge h).le
    have h1 : 1 ≤ |z.im| := (le_max_left _ _).trans hlarge
    have he : (Module.finrank ℚ F : ℝ) * (z.re - 1/2) ≤ n := by
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 _) (by positivity)).trans (Nat.le_ceil _)
    have hp := Real.rpow_le_rpow_of_exponent_le h1 he
    rw [Real.rpow_natCast] at hp
    exact (hbound z hz.1 hz.2 ((le_max_right _ _).trans hlarge)).trans
      (mul_le_mul (le_max_left _ _) (hp.trans
        (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) _)) (by positivity)
        (hC.le.trans (le_max_left _ _)))

end ScalarChartMaps
private theorem sLocalRelativeRho_scalar (I O : Set ℝ) (hsub : O ⊆ I) (hpos : O ⊆ I₊) (w : Ω) :
    ∃ L : SchwartzBergman I →L[ℂ] SchwartzBergman O, ∀ x,
      EqOn (L x).val (fun z ↦ ρ(w,z) * x.val z) (Complex.re ⁻¹' O) := by
  apply schwartzBergman_strip_multiplier I O hsub
  · have hd := sLocalRhoFactor_iteratedDeriv_analyticOn (S := S) liftχ(w) 0
    rw [iteratedDeriv_zero] at hd
    exact hd.differentiableOn.mono (preimage_mono hpos)
  · intro a b hab hs
    exact sLocalCechBergman_rho_bound (S := S) liftχ(w) a b hab (hpos (hs (left_mem_Icc.mpr hab)))

private theorem sLocalRelativeRho_bound (Λ : Subgroup Ω) {n : ℕ} (gen : Group.Generators Λ (Fin n))
    {l r : ℝ} (hl : 0 < l) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (a : Λ) (z : ℂ), z.re ∈ Icc l r →
      ‖ρ(a.val,z)‖ ≤ C*(1+(gen.wordLength a:ℝ)+|z.im|)^N := by
  refine (normalized_character_hom τ hτ).elim fun χ hχ ↦ ?_
  refine (uniform_level_rho gen (χ.comp Λ.subtype) (r := r) hl).elim fun C H ↦ ?_
  refine H.elim fun N h ↦ ⟨C,N,h.1,fun a z hz ↦ ?_⟩
  calc
    _ = ‖sLocalRhoFactor (F := F) (S := S) (twist(χ a.val,z))‖ :=
      congrArg (fun c : PontryaginDual Jₛ ↦ ‖sLocalRhoFactor (F := F) (S := S) (twist(c,z))‖) (hχ a.val).symm
    _ ≤ _ := h.2 a z hz

/-- The relative rho factor acts continuously from a chart to its restriction on a positive substrip. -/
theorem sLocalRelativeRho_multiplier (I O : Set ℝ)
    (oi : IsOpen I) (ci : I.OrdConnected) (ni : I.Nonempty)
    (oo : IsOpen O) (co : O.OrdConnected) (no : O.Nonempty) (hsub : O ⊆ I) (hpos : O ⊆ I₊) :
    ∃ L : chart(I) →L[ℂ] chart(O), ∀ x (w : Ω),
      EqOn (coord(O,oo,co,no) (L x) w).val (fun z ↦ ρ(w,z) * (coord(I,oi,ci,ni) x w).val z) (Complex.re ⁻¹' O) := by
  exact relativeChartwise_multiplier (G := Jₛ) mₛ modₛ surjₛ τ hτ I O oi ci ni oo co no hsub
    (fun (w : Ω) (z : ℂ) ↦ ρ(w,z)) (sLocalRelativeRho_scalar τ hτ I O hsub hpos)
    (fun Λ _ _ gen _ _ h hs ↦ sLocalRelativeRho_bound τ hτ Λ gen (hpos (hs (left_mem_Icc.mpr h))))
section CoordinateDifference

/-- Subtracting the two coordinate maps gives the unique continuous difference when overlap coordinates are injective. -/
theorem chart_difference_of_coordinate_maps {A B C D : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C] [IsTopologicalAddGroup C]
    {U V W : Set ℝ} (j : A →L[ℂ] (D → SchwartzBergman U)) (k : B →L[ℂ] (D → SchwartzBergman V))
    (e : C →L[ℂ] (D → SchwartzBergman W)) (he : Injective e) (ρ : D → ℂ → ℂ)
    (R : A →L[ℂ] C) (hR : ∀ x w, EqOn (e (R x) w).val (j x w).val (Complex.re ⁻¹' W))
    (M : B →L[ℂ] C) (hM : ∀ x w, EqOn (e (M x) w).val (fun z ↦ ρ w z*(k x w).val z) (Complex.re ⁻¹' W)) :
    ∃! T : A × B →L[ℂ] C, ∀ (p : A × B) (w : D) (z : ℂ), z.re ∈ W →
      (e (T p) w).val z = (j p.1 w).val z - ρ w z * (k p.2 w).val z := by
  let T := R.comp (ContinuousLinearMap.fst ℂ A B) - M.comp (ContinuousLinearMap.snd ℂ A B)
  have hT (p : A × B) (w : D) (z : ℂ) (hz : z.re ∈ W) :
      (e (T p) w).val z = (j p.1 w).val z - ρ w z*(k p.2 w).val z := by
    change (e (R p.1-M p.2) w).val z = _
    rw [map_sub]
    exact congrArg₂ (·-·) (hR p.1 w hz) (hM p.2 w hz)
  exact ⟨T,hT,fun F hF ↦ ContinuousLinearMap.ext fun x ↦ he (funext fun w ↦
    relativeBergman_ext fun z hz ↦ (hF x w z hz).trans (hT x w z hz).symm)⟩

end CoordinateDifference

end RiemannMasullo
