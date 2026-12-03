module

public import RiemannMasullo.ForMathlib.Analysis.Complex.IntegerResolvent
public import RiemannMasullo.Ch01_Introduction.Sec4
public import RiemannMasullo.Ch12_TraceGeometric.Sec5

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instNormOneIdeleClassMeasurableSec4b

variable {F : Type*} [Field F] [NumberField F]

local notation "U𝔽" => PontryaginDual (IdeleClassGroup (𝓞 F) F)
local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "win(" χ ", " a ")" =>
  {s : ℂ // 0 < ord(χ, s) ∧ |s.re - 1 / 2| < (a : ℝ)}
local notation "res(" χ ", " a ")" =>
  (fun z : ℂ ↦ ∑' r : win(χ, a), (ord(χ, r.val) : ℂ) *
    (1 / (z - (r.val - 1 / 2)) - 1 / (z + 2 - (r.val - 1 / 2))))

private theorem positive_divisor_punctured (χ : U𝔽) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, ¬ 0 < ord(χ, u + 1 / 2) := by
  have hD := (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ).eq_zero_codiscreteWithin
  have h := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hD) (z + 1 / 2) (mem_univ _)
  rw [compl_univ, union_empty] at h
  have ht : Tendsto (fun u : ℂ ↦ u + 1 / 2) (𝓝[≠] z) (𝓝[≠] (z + 1 / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun h' ↦ hu (add_right_cancel h')
  filter_upwards [ht.eventually h] with u hu
  change _ = (0 : ℤ) at hu
  rw [hu]
  exact lt_irrefl 0

private theorem even_sample_re (n : ℕ) : 1 < (2 + 2 * (n : ℂ)).re := by
  norm_num [Complex.add_re, Complex.mul_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For a fixed Hecke character, agreement of the two shift-by-two window resolvents
at every positive even integer is equivalent to the absence of omitted positive-order
zeros. Both boundaries of the narrower open strip count as omitted. -/
theorem introTrace_shiftTwo_even_eq_iff_no_exterior_zeros (χ : U𝔽) (a : ℝ) (ha : a ≤ 1 / 2) :
    (∀ n : ℕ, res(χ, a) (2 + 2 * (n : ℂ)) = res(χ, 1 / 2) (2 + 2 * (n : ℂ))) ↔
      ∀ s : ℂ, 0 < ord(χ, s) → |s.re - 1 / 2| < a := by
  classical
  rw [← introTrace_shiftTwo_resolvent_eqOn_iff_no_exterior_zeros χ a ha]
  constructor
  · intro samples
    let E := {r : win(χ, 1 / 2) // ¬ |r.val.re - 1 / 2| < a}
    let w (i : E) : ℂ := i.val.val - 1 / 2
    let m (i : E) : ℂ := ord(χ, i.val.val)
    have series (z : ℂ) (hz : 1 < z.re) : HasSum (fun i : E ↦ m i *
        (1 / (z - w i) - 1 / (z + 2 - w i))) (res(χ, 1 / 2) z - res(χ, a) z) :=
      (introTrace_shiftTwo_exterior_resolvent χ a ha).1 z hz
    have hm (i : E) : m i ≠ 0 := Int.cast_ne_zero.mpr i.val.property.1.ne'
    have hw : Injective w := fun i j hij ↦ Subtype.ext (Subtype.ext (sub_left_inj.mp hij))
    have hd (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, u ∉ range w := by
      filter_upwards [positive_divisor_punctured χ z] with u hu
      rintro ⟨i, rfl⟩
      apply hu
      simpa only [w, sub_add_cancel] using i.val.property.1
    have hr (i : E) : (w i).re ≤ 1 / 2 := by
      apply le_of_lt
      simpa [w] using (abs_lt.mp i.val.property.2).2
    let : Countable E := Set.countable_univ_iff.mp
      ((series 2 (by norm_num)).summable.countable_support.mono (by
        intro i _
        apply mul_ne_zero (hm i)
        apply sub_ne_zero.mpr
        intro he
        have hh : (2 : ℂ) - w i = 2 + 2 - w i := by simpa only [one_div, inv_inj] using he
        have := sub_left_inj.mp hh
        norm_num at this))
    have obs (n : ℕ) : HasSum (fun i : E ↦ m i / (2 + 2 * (n : ℂ) - w i) -
        m i / (4 + 2 * (n : ℂ) - w i)) 0 := by
      have hs := series (2 + 2 * (n : ℂ)) (even_sample_re n)
      rw [samples n, sub_self] at hs
      apply hs.congr_fun
      intro i
      rw [show (2 : ℂ) + 2 * n + 2 = 4 + 2 * n by ring, mul_sub, mul_one_div, mul_one_div]
    let : IsEmpty E := MasulloSampling.empty_of_even_resolvent_samples w m hw hd hr hm obs
    intro z hz
    exact (sub_eq_zero.mp ((series z hz).unique hasSum_empty)).symm
  · intro h n
    exact h (even_sample_re n)

#print axioms introTrace_shiftTwo_even_eq_iff_no_exterior_zeros

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "ext(" τ ", " a ")" =>
  {p : {χ : U𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(p.1.val, p.2) ∧ a ≤ |p.2.re - 1 / 2|}
local notation "term(" φ ", " z ")" => ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) *
  ∫ g, (φ : BruhatCompactSupport C𝔽).val g *
    ideleClassNormTwist (F := F) (z).val.1.val ((z).val.2 - 1 / 2) g ∂ideleClassTamagawaMeasure F

/-- Masullo's native fixed-width exterior trace condition is equivalent to even
resolvent samples for each character trivial on the chosen norm section. -/
theorem hasSum_exteriorZeros_iff_even_resolvent_samples
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) (a : ℝ) (ha : a ≤ 1 / 2) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : (ideleClassNorm F).ker, φ.val g = 0) →
       HasSum (fun z : ext(τ, a) ↦ term(φ, z)) 0) ↔
      ∀ χ : U𝔽, (∀ t : ℝ≥0ˣ, χ (τ t) = 1) → ∀ n : ℕ,
        res(χ, a) (2 + 2 * (n : ℂ)) = res(χ, 1 / 2) (2 + 2 * (n : ℂ)) := by
  have top := hasSum_exteriorZeros_iff_isEmpty τ hτ a
  simp only [modulatedFourierMellin, relativeVerticalStrip, Set.preimage_univ, Set.indicator_univ] at top
  rw [top]
  constructor
  · intro he χ hχ
    apply (introTrace_shiftTwo_even_eq_iff_no_exterior_zeros χ a ha).mpr
    intro s hs
    by_contra hn
    exact he.false ⟨(⟨χ, hχ⟩, s), hs, le_of_not_gt hn⟩
  · intro samples
    refine ⟨fun z ↦ ?_⟩
    have h := (introTrace_shiftTwo_even_eq_iff_no_exterior_zeros z.val.1.val a ha).mp
      (samples z.val.1.val z.val.1.property) z.val.2 z.property.1
    exact (not_lt_of_ge z.property.2) h

#print axioms hasSum_exteriorZeros_iff_even_resolvent_samples

end RiemannMasullo
