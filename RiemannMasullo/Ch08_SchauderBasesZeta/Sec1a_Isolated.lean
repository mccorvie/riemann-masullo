module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1a

import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Local pole progressions and conditional comparisons of residue sums

Theorem 8.1.2.3 uses one height cutoff for all places. The comparisons below identify
its contour total when separate bilateral limits are also available.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Primes" => HeightOneSpectrum (𝓞 F)
local notation "Jₛ" => SIdeleQuotient F S
local notation "normₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" => quasiCharacterNormTwist (G := Jₛ) normₛ
  (isProperMap_sIdeleQuotientNorm F S).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "Places" => InfinitePlace F ⊕ S

-- The contributing-place and assignment predicates share an elaborated proof from this instance.
local instance isolatedCh07Sec1aNormOneMeasurableSpace : MeasurableSpace (normₛ).ker := borel _

/-! ## Contributing places and valid pole assignments -/

/-- Paper: Lemma 8.1.2.2, pp. 394–395. Explicit local-pole condition indicating that a place
in `InfinitePlace F ⊕ S` contributes the pole `a` of `sLocalRhoFactor (chart(χ) ·)`. -/
def sLocalPoleContributes (χ : PontryaginDual Jₛ) : Places → ℂ → Prop :=
  Sum.elim
    (fun w a ↦
      (∃ (hw : w.IsReal) (n : ℕ),
        let p := (realLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        a = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)) ∨
      (∃ (hw : w.IsComplex) (n : ℕ),
        let p := (complexLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        a = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)))
    (fun v a ↦
      ∃ (m : ℤ) (t : ℝ),
        let period := 2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)
        t ∈ Ico 0 period ∧
          (∀ x : (v.val.adicCompletion F)ˣ,
            sLocalFiniteRestriction v (chart(χ) 0) x =
              ((‖(x : v.val.adicCompletion F)‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
          a = (((m : ℝ) * period - t : ℝ) : ℂ) * Complex.I)

/-- Paper: Lemma 8.1.2.2, pp. 394–395. A complex point is a pole of the S-local correcting
factor if and only if at least one place in `InfinitePlace F ⊕ S` contributes it. -/
theorem sLocalPoleContributes_exists_iff (χ : PontryaginDual Jₛ) (a : ℂ) :
    meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 ↔
      ∃ v : Places, sLocalPoleContributes χ v a := by
  refine (sLocalRhoFactor_poles_iff χ a).trans ?_
  constructor
  · rintro (⟨w, hw, n, h⟩ | ⟨w, hw, n, h⟩ | ⟨v, m, t, h⟩)
    · exact ⟨Sum.inl w, Or.inl ⟨hw, n, h⟩⟩
    · exact ⟨Sum.inl w, Or.inr ⟨hw, n, h⟩⟩
    · exact ⟨Sum.inr v, m, t, h⟩
  · rintro ⟨w | v, h⟩
    · rcases h with ⟨hw, n, h⟩ | ⟨hw, n, h⟩
      · exact Or.inl ⟨w, hw, n, h⟩
      · exact Or.inr (Or.inl ⟨w, hw, n, h⟩)
    · exact Or.inr (Or.inr ⟨v, h⟩)

/-- Paper: Lemma 8.1.2.2(2), p. 394. At a finite place, the explicit lattice condition agrees
with having a pole of the restricted finite local Tate factor. -/
theorem sLocalPoleContributes_finite_iff_tateFactor (χ : PontryaginDual Jₛ) (v : S) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inr v) a ↔
      meromorphicOrderAt
        (fun z ↦ finiteLocalTateFactor v.val (sLocalFiniteRestriction v (chart(χ) z))) a < 0 := by
  obtain ⟨π, hπ, h⟩ := sLocalRhoFactor_poles_iff_finite χ v
  have hψ : ∀ x : (v.val.adicCompletion F)ˣ, ‖sLocalFiniteRestriction v (chart(χ) 0) x‖ = 1 := by
    intro x
    change ‖((χ _ : Circle) : ℂ) * _ ^ (0 : ℂ)‖ = 1
    rw [Complex.cpow_zero, mul_one, Circle.norm_coe]
  rw [(h a).2.1]
  exact (sLocalRhoFactor_poles_iff_finite_explicit v.val _ hψ π hπ a).symm

/-- Paper: Lemma 8.1.2.2(1), p. 394. At a real archimedean place, the explicit condition agrees
with having a pole of the restricted infinite local Tate factor. -/
theorem sLocalPoleContributes_real_iff_tateFactor (χ : PontryaginDual Jₛ)
    (w : InfinitePlace F) (hw : w.IsReal) (a : ℂ) :
    sLocalPoleContributes χ (Sum.inl w) a ↔
      meromorphicOrderAt
        (fun z ↦ infiniteLocalTateFactor w (sLocalInfiniteRestriction w (chart(χ) z))) a < 0 := by
  rw [(sLocalRhoFactor_poles_iff_real χ w hw a).2.1]
  constructor
  · rintro (⟨_, n, h⟩ | ⟨hc, _⟩)
    · exact ⟨n, h⟩
    · exact absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc)
  · rintro ⟨n, h⟩
    exact Or.inl ⟨hw, n, h⟩

/-- Paper: Theorem 8.1.2.3, p. 396. An assignment chooses one contributing
place in `InfinitePlace F ⊕ S` for every pole of `sLocalRhoFactor (chart(χ) ·)`. -/
def IsValidPoleAssignment (χ : PontryaginDual Jₛ) (assign : ℂ → Places) : Prop :=
  ∀ a : ℂ, meromorphicOrderAt (fun z ↦ sLocalRhoFactor (chart(χ) z)) a < 0 →
    sLocalPoleContributes χ (assign a) a

/-- Every unitary S-local character admits a valid pole assignment. -/
theorem exists_isValidPoleAssignment (χ : PontryaginDual Jₛ) :
    ∃ assign : ℂ → Places, IsValidPoleAssignment χ assign := by
  classical
  refine ⟨fun a ↦ if h : ∃ v : Places, sLocalPoleContributes χ v a then h.choose
    else Sum.inl (Classical.arbitrary (InfinitePlace F)), fun a ha ↦ ?_⟩
  have hex : ∃ v : Places, sLocalPoleContributes χ v a :=
    (sLocalPoleContributes_exists_iff χ a).mp ha
  dsimp only
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-! ## Conditional comparisons with separate limits -/

open Classical in
/-- When the separate place sums converge for a given assignment,
summing their limits gives the limit of the joint pole sums along any pair of escaping heights. -/
theorem tendsto_jointPoleSum_of_separatePlaceLimits {ι : Type*} [Fintype ι]
    (poles : ℝ × ℝ → Finset ℂ) (assign : ℂ → ι) (term : ℂ → ℂ) (L : ι → ℂ)
    (hL : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (poles h).filter (assign · = v), term a)
      (atBot ×ˢ atTop) (𝓝 (L v))) {lo hi : ℕ → ℝ}
    (hlo : Tendsto lo atTop atBot) (hhi : Tendsto hi atTop atTop) :
    Tendsto (fun n ↦ ∑ a ∈ poles (lo n, hi n), term a) atTop (𝓝 (∑ v, L v)) := by
  have h := tendsto_finsetSum Finset.univ
    (fun v _ ↦ (hL v).comp (hlo.prodMk hhi))
  exact h.congr fun n ↦ Finset.sum_fiberwise (poles (lo n, hi n)) assign term

open Classical in
/-- Any two assignments for which the separate place sums converge yield the same total sum. -/
theorem sum_separatePlaceLimits_eq_of_assignments {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (poles : ℝ × ℝ → Finset ℂ) (term : ℂ → ℂ)
    (assign₁ : ℂ → ι₁) (L₁ : ι₁ → ℂ)
    (hL₁ : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (poles h).filter (assign₁ · = v), term a)
      (atBot ×ˢ atTop) (𝓝 (L₁ v)))
    (assign₂ : ℂ → ι₂) (L₂ : ι₂ → ℂ)
    (hL₂ : ∀ v, Tendsto (fun h ↦ ∑ a ∈ (poles h).filter (assign₂ · = v), term a)
      (atBot ×ˢ atTop) (𝓝 (L₂ v))) :
    ∑ v, L₁ v = ∑ v, L₂ v := by
  have hhi : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hhi
  exact tendsto_nhds_unique
    (tendsto_jointPoleSum_of_separatePlaceLimits poles assign₁ term L₁ hL₁ hlo hhi)
    (tendsto_jointPoleSum_of_separatePlaceLimits poles assign₂ term L₂ hL₂ hlo hhi)

open Classical in
/-- If the residue sum for each fiber of a pole assignment converges with independent
height cutoffs, Theorem B.3.2.1, p. 739, identifies the sum of those limits with
the normalized difference of the integrals on the witnessing vertical lines. -/
theorem sum_separatePlaceLimits_eq_verticalLineIntegral_sub {ι : Type*} [Fintype ι]
    {f Φ : ℂ → ℂ} {a b a' b' σ₁ σ₂ : ℝ} {T : ℤ → ℝ}
    (hT : SlowGrowthContour f a b σ₁ σ₂ T) (ha : a' < a) (hb : b < b')
    (hΦ : UniformlySchwartzOnStrip Φ a' b')
    (assign : ℂ → ι) (L : ι → ℂ)
    (hL : ∀ v, Tendsto (fun h : ℝ × ℝ ↦ ∑ z ∈
      (finite_rectanglePoles (t₁ := h.1) (t₂ := h.2)
        hT.meromorphic hT.left_mem hT.right_mem).toFinset.filter (assign · = v),
      complexResidue (fun s ↦ Φ s * f s) z) (atBot ×ˢ atTop) (𝓝 (L v))) :
    ∑ v, L v = (verticalLineIntegral (fun s ↦ Φ s * f s) σ₂ -
      verticalLineIntegral (fun s ↦ Φ s * f s) σ₁) / (2 * (Real.pi : ℂ) * Complex.I) := by
  have hHi : Tendsto (fun k : ℕ ↦ T (k : ℤ)) atTop atTop :=
    hT.heights.atTop.comp tendsto_natCast_atTop_atTop
  have hLo : Tendsto (fun k : ℕ ↦ T (-(k : ℤ))) atTop atBot :=
    hT.heights.atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique (tendsto_jointPoleSum_of_separatePlaceLimits _ assign _ L hL hLo hHi)
    (tendsto_rectangleResidueSum hT ha hb hΦ).2.2

/-- Paper: Theorem 8.1.2.3, p. 401. Only finitely many archimedean poles of the correcting
factor have real part in `[-A, 1]`. -/
theorem sLocalPoleContributes_archimedean_finite_in_strip (χ : PontryaginDual Jₛ) (A : ℝ) :
    {a : ℂ | a.re ∈ Icc (-A) 1 ∧ ∃ w : InfinitePlace F,
      sLocalPoleContributes χ (Sum.inl w) a}.Finite := by
  have hreal (w : InfinitePlace F) (hw : w.IsReal) :
      {a : ℂ | a.re ∈ Icc (-A) 1 ∧
        let p := (realLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        ∃ n : ℕ, a = -p.1 - ((2 * n + p.2.val : ℕ) : ℂ)}.Finite := by
    let p := (realLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
    let N : ℕ := ⌈A + (-p.1).re⌉₊ + 1
    refine ((Finset.range N).finite_toSet.image
      (fun n : ℕ ↦ -p.1 - ((2 * n + p.2.val : ℕ) : ℂ))).subset ?_
    rintro a ⟨ha, n, rfl⟩
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    have hre : (-p.1 - ((2 * n + p.2.val : ℕ) : ℂ)).re = (-p.1).re - (2 * n + p.2.val : ℝ) := by
      simp
    have hle : (n : ℝ) ≤ A + (-p.1).re := by
      have hp2 : (0 : ℝ) ≤ (p.2.val : ℝ) := Nat.cast_nonneg _
      have h1 : -A ≤ (-p.1).re - (2 * (n : ℝ) + (p.2.val : ℝ)) := by
        have ha1 : -A ≤ (-p.1 - ((2 * n + p.2.val : ℕ) : ℂ)).re := ha.1
        simpa [hre] using ha1
      linarith
    have hceil : (n : ℝ) ≤ (⌈A + (-p.1).re⌉₊ : ℝ) := hle.trans (Nat.le_ceil _)
    have hnat : n ≤ ⌈A + (-p.1).re⌉₊ := by exact_mod_cast hceil
    omega
  have hcomplex (w : InfinitePlace F) (hw : w.IsComplex) :
      {a : ℂ | a.re ∈ Icc (-A) 1 ∧
        let p := (complexLocalEulerParameters w hw
          (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
        ∃ n : ℕ, a = -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)}.Finite := by
    let p := (complexLocalEulerParameters w hw
      (sLocalInfiniteRestriction w (chart(χ) 0))).exists.choose
    let N : ℕ := ⌈A + (-p.1).re⌉₊ + 1
    refine ((Finset.range N).finite_toSet.image
      (fun n : ℕ ↦ -p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ))).subset ?_
    rintro a ⟨ha, n, rfl⟩
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    have hre : (-p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)).re =
        (-p.1).re - (p.2.natAbs : ℝ) / 2 - (n : ℝ) := by
      simp
    have hle : (n : ℝ) ≤ A + (-p.1).re := by
      have hp2 : (0 : ℝ) ≤ (p.2.natAbs : ℝ) / 2 := by positivity
      have h1 : -A ≤ (-p.1).re - (p.2.natAbs : ℝ) / 2 - (n : ℝ) := by
        have ha1 : -A ≤ (-p.1 - (p.2.natAbs : ℂ) / 2 - (n : ℂ)).re := ha.1
        simpa [hre] using ha1
      linarith
    have hceil : (n : ℝ) ≤ (⌈A + (-p.1).re⌉₊ : ℝ) := hle.trans (Nat.le_ceil _)
    have hnat : n ≤ ⌈A + (-p.1).re⌉₊ := by exact_mod_cast hceil
    omega
  have hunion :
      {a : ℂ | a.re ∈ Icc (-A) 1 ∧ ∃ w : InfinitePlace F,
        sLocalPoleContributes χ (Sum.inl w) a} =
      ⋃ w : InfinitePlace F,
        {a : ℂ | a.re ∈ Icc (-A) 1 ∧ sLocalPoleContributes χ (Sum.inl w) a} := by
    ext a
    simp
  rw [hunion]
  refine Set.finite_iUnion fun w ↦ ?_
  by_cases hw : w.IsReal
  · refine (hreal w hw).subset ?_
    rintro a ⟨ha, h⟩
    rcases h with ⟨_, n, hn⟩ | ⟨hc, _⟩
    · exact ⟨ha, n, hn⟩
    · exact absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr hc)
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    refine (hcomplex w hc).subset ?_
    rintro a ⟨ha, h⟩
    rcases h with ⟨hr, _⟩ | ⟨_, n, hn⟩
    · exact absurd hr hw
    · exact ⟨ha, n, hn⟩

/-- The absolute norm of a finite place is a positive power of the rational prime below it. -/
private theorem finitePlace_absNorm_eq_prime_pow (v : Primes) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ v.asIdeal.under ℤ = Ideal.span {(ℓ : ℤ)} ∧
      ∃ f : ℕ, 0 < f ∧ v.asIdeal.absNorm = ℓ ^ f := by
  set P := v.asIdeal.under ℤ
  have hP : P.IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hP0 : P ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot v.ne_bot
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal P).principal
  have hg' : P = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by rintro rfl; exact hP0 (by rw [hg']; simp)
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp (hg' ▸ hP)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hgp, by rw [hg', Int.span_natAbs], ?_⟩
  have : v.asIdeal.LiesOver P := ⟨rfl⟩
  refine ⟨v.asIdeal.inertiaDeg ℤ, Ideal.inertiaDeg_pos v.asIdeal ℤ, ?_⟩
  rw [← Ideal.absNorm_pow_inertiaDeg P v.asIdeal, hg', Ideal.absNorm_span_singleton]
  simp

/-- The rationals have a single height-one prime above each nonzero prime ideal of `ℤ`. -/
private theorem rat_prime_unique_above (P : Ideal ℤ) [P.IsMaximal]
    (a b : HeightOneSpectrum (𝓞 ℚ))
    (ha : a.asIdeal.under ℤ = P) (hb : b.asIdeal.under ℤ = P) : a = b := by
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 ℚ)
  rw [RingOfIntegers.rank, Module.finrank_self] at hsum
  have hcard : Fintype.card (P.primesOver (𝓞 ℚ)) ≤ 1 := by
    rw [← hsum, Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have := q.2.1
    have := q.2.2
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Ideal.ramificationIdx_pos ℤ q.1).ne' (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  let ea : P.primesOver (𝓞 ℚ) := ⟨a.asIdeal, a.isPrime, ⟨ha.symm⟩⟩
  let eb : P.primesOver (𝓞 ℚ) := ⟨b.asIdeal, b.isPrime, ⟨hb.symm⟩⟩
  exact HeightOneSpectrum.ext (congrArg Subtype.val (Fintype.card_le_one_iff.mp hcard ea eb))

/-- Finite places with multiplicatively dependent absolute norms lie over the same rational
prime. -/
private theorem finitePlace_under_eq_of_absNorm_pow_eq (v w : Primes) {m n : ℕ}
    (hm : 0 < m) (_hn : 0 < n) (h : v.asIdeal.absNorm ^ m = w.asIdeal.absNorm ^ n) :
    v.under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
  obtain ⟨ℓ, hℓ, hvP, f, hf, hvN⟩ := finitePlace_absNorm_eq_prime_pow v
  obtain ⟨ℓ', hℓ', hwP, g, hg, hwN⟩ := finitePlace_absNorm_eq_prime_pow w
  rw [hvN, hwN, ← pow_mul, ← pow_mul] at h
  have hdvd : ℓ ∣ ℓ' := hℓ.dvd_of_dvd_pow (h ▸ dvd_pow_self ℓ (by positivity))
  have hll : ℓ = ℓ' := (Nat.prime_dvd_prime_iff_eq hℓ hℓ').mp hdvd
  subst hll
  have hpr : (Ideal.span {(ℓ : ℤ)}).IsPrime := hvP ▸ Ideal.IsPrime.under ℤ v.asIdeal
  have : (Ideal.span {(ℓ : ℤ)}).IsMaximal := hpr.isMaximal (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero)
  apply rat_prime_unique_above (Ideal.span {(ℓ : ℤ)})
  · change (v.asIdeal.under (𝓞 ℚ)).under ℤ = _
    rw [Ideal.under_under, hvP]
  · change (w.asIdeal.under (𝓞 ℚ)).under ℤ = _
    rw [Ideal.under_under, hwP]

/-- Two poles contributed by the same finite place differ by an integer multiple of its period
times `i`. -/
private theorem sLocalPoleContributes_finite_sub (χ : PontryaginDual Jₛ) (v : S)
    {a₁ a₂ : ℂ} (h₁ : sLocalPoleContributes χ (Sum.inr v) a₁)
    (h₂ : sLocalPoleContributes χ (Sum.inr v) a₂) :
    ∃ k : ℤ, a₂ - a₁ =
      (((k : ℝ) * (2 * Real.pi / Real.log (v.val.asIdeal.absNorm : ℝ)) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨m₁, t₁, ht₁, hchar₁, ha₁⟩ := h₁
  obtain ⟨m₂, t₂, ht₂, hchar₂, ha₂⟩ := h₂
  obtain ⟨π, hπ, -⟩ := sLocalRhoFactor_poles_iff_finite χ v
  have hq : 1 < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  set L : ℝ := Real.log (v.val.asIdeal.absNorm : ℝ)
  have hL : 0 < L := Real.log_pos hq
  have hπ0 : 0 < ‖π.val‖ := norm_pos_iff.mpr π.ne_zero
  have hcp (t : ℝ) :
      ((‖π.val‖ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
        Complex.exp (-((t * L : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hπ0.ne'),
      ← Complex.ofReal_log hπ0.le, hπ, Real.log_inv]
    congr 1
    dsimp only [L]
    push_cast
    ring
  have heq : ((‖π.val‖ : ℝ) : ℂ) ^ ((t₁ : ℂ) * Complex.I) =
      ((‖π.val‖ : ℝ) : ℂ) ^ ((t₂ : ℂ) * Complex.I) :=
    (hchar₁ π).symm.trans (hchar₂ π)
  rw [hcp t₁, hcp t₂, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have hreal : -(t₁ * L) = -(t₂ * L) + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hdiff : t₂ - t₁ = (n : ℝ) * (2 * Real.pi / L) := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp [hLne]
    linarith
  refine ⟨m₂ - m₁ - n, ?_⟩
  rw [ha₁, ha₂]
  have hcoeff : ((m₂ : ℝ) * (2 * Real.pi / L) - t₂) -
      ((m₁ : ℝ) * (2 * Real.pi / L) - t₁) =
      (((m₂ - m₁ - n : ℤ) : ℝ) * (2 * Real.pi / L)) := by
    push_cast
    linarith [hdiff]
  calc
    (((m₂ : ℝ) * (2 * Real.pi / L) - t₂ : ℝ) : ℂ) * Complex.I -
        (((m₁ : ℝ) * (2 * Real.pi / L) - t₁ : ℝ) : ℂ) * Complex.I
      = (((((m₂ : ℝ) * (2 * Real.pi / L) - t₂) -
          ((m₁ : ℝ) * (2 * Real.pi / L) - t₁)) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
    _ = _ := by rw [hcoeff]

/-- Paper: Theorem 8.1.3.2(1), p. 408. Two finite places in `S` over distinct rational primes
contribute at most one pole in common, for every unitary S-local character `χ`. -/
theorem sLocalPoleContributes_finite_common_subsingleton (χ : PontryaginDual Jₛ)
    (v w : S) (hp : v.val.under (𝓞 ℚ) ≠ w.val.under (𝓞 ℚ)) :
    {a : ℂ | sLocalPoleContributes χ (Sum.inr v) a ∧
      sLocalPoleContributes χ (Sum.inr w) a}.Subsingleton := by
  intro a₁ ha₁ a₂ ha₂
  by_contra hne
  obtain ⟨m, hm⟩ := sLocalPoleContributes_finite_sub χ v ha₁.1 ha₂.1
  obtain ⟨n, hn⟩ := sLocalPoleContributes_finite_sub χ w ha₁.2 ha₂.2
  set lv : ℝ := Real.log (v.val.asIdeal.absNorm : ℝ)
  set lw : ℝ := Real.log (w.val.asIdeal.absNorm : ℝ)
  have hqv : 1 < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
  have hqw : 1 < (w.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.val
  have hlv : 0 < lv := Real.log_pos hqv
  have hlw : 0 < lw := Real.log_pos hqw
  have him : (m : ℝ) * (2 * Real.pi / lv) = (n : ℝ) * (2 * Real.pi / lw) := by
    have := congrArg Complex.im (hm.symm.trans hn)
    simpa only [lv, lw, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] using this
  have hreal : (m : ℝ) * lw = (n : ℝ) * lv := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : ((m : ℝ) / lv) * (2 * Real.pi) = ((n : ℝ) / lw) * (2 * Real.pi) := by
      linarith [show (m : ℝ) * (2 * Real.pi / lv) = ((m : ℝ) / lv) * (2 * Real.pi) by ring,
        show (n : ℝ) * (2 * Real.pi / lw) = ((n : ℝ) / lw) * (2 * Real.pi) by ring]
    have hdiv : (m : ℝ) / lv = (n : ℝ) / lw := mul_right_cancel₀ h2pi this
    rwa [div_eq_div_iff hlv.ne' hlw.ne'] at hdiv
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hne
    have : a₂ - a₁ = 0 := by simpa using hm
    exact (sub_eq_zero.mp this).symm
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, mul_eq_zero, hlw.ne', or_false] at hreal
    exact hm0 (by exact_mod_cast hreal)
  have habs : (m.natAbs : ℝ) * lw = (n.natAbs : ℝ) * lv := by
    have := congrArg abs hreal
    rw [abs_mul, abs_mul, abs_of_pos hlw, abs_of_pos hlv] at this
    simpa [Int.cast_abs] using this
  have hpow : ((v.val.asIdeal.absNorm ^ n.natAbs : ℕ) : ℝ) =
      ((w.val.asIdeal.absNorm ^ m.natAbs : ℕ) : ℝ) := by
    push_cast
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact hp (finitePlace_under_eq_of_absNorm_pow_eq v.val w.val
    (Int.natAbs_pos.mpr hn0) (Int.natAbs_pos.mpr hm0) (by exact_mod_cast hpow))

end RiemannMasullo.Isolated
