module

public import RiemannMasullo.AppB_AnalyticNT.Sec4b
public import RiemannMasullo.Ch13_ZerosHecke.Targets
public import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.LowPassBessel
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Note 21: the rational explicit formula and the left exterior zero sum

This file collects the parts of mrshu's note 21, "A nonzero discrepancy for the matched weighted
two-ended reconstruction" (issue #5571, comment 7255916395), that can be stated with what the
library defines. The note concerns §12.3, p. 514, whose body in the paper is a footnote reading
"Include section.", and the strip-zero formula (12.5.1.4), p. 520. It cites comment 7250772017
(the local wall calculation) and comment 7251093338 (the global two-ended calculation), which
define the two traces `L_β` and `G_β`. There is no §12.3 section file, so this file imports what
it uses directly. Nothing imports it, nothing else in Lean uses its statements, and it is not
known how they connect with the rest of the proof in Lean.

## What is proved

Everything is over ℚ, for the trivial character. `zetaDivisor` is the signed divisor of the
continued completed zeta function (`+` multiplicity at the zeros, `-1` at the poles `0` and `1`).

* `logMellin_ofReal_eq_probeLaplace`: the note's `K(z) = ∫ k(r) e^{zr} dr` is the logarithmic
  Mellin transform in which the explicit formula is written.
* `hasSum_zetaDivisor_logMellin_of_tsupport_subset`: for a Schwartz test supported in
  `(-log 2, 0)`, the explicit formula (`hasSum_heckeExplicitFormula`, Theorem B.4.2.2, p. 616)
  keeps only the real-place digamma term, since the prime-power samples and the value at `0`
  vanish.
* `re_pos_of_zetaDivisor_pos`: no zero lies on `Re s = 0`. This is the classical non-vanishing of
  `ζ` on `Re s = 1` (`riemannZeta_ne_zero_of_one_le_re`), reflected by the functional equation.
* `genericToHalf_neBot`: the half-widths `β` with no zero on either edge `Re s = 1/2 ± β` are
  cocountable, so the filter of generic `β ↑ 1/2` is proper.
* `tendsto_leftExteriorZeroSum`: the left exterior zero sum `S⁻_ext,β` tends to `0` as
  `β ↑ 1/2`, with no hypothesis on the zeros. It holds whatever the zeros are and says nothing
  about whether any zero lies off the critical line.
* `note21_assembly`: the last step of the note, for arbitrary functions, with every hypothesis
  explicit.
* `exists_probe_eventually_ne_of_note21Identity`: the probe of
  `exists_probe_polarMoments_eq_zero_integral_mul_lowPassH_ne_zero` as a Schwartz test, with the
  two statements above proved for it, and the implication from the note's identity and its three
  remaining limits to `L_β ≠ G_β`.

## What is not proved

The traces `L_β` and `G_β`, the two wall formulas, the low-pass crossing `Out_lo,β`, the exterior
Blaschke part `C_B,β` and the lower principal row `C_pole,β` are not defined in Lean. In the last
two theorems they are arbitrary functions `ℝ → ℂ`. The identity
`L_β - G_β = K(-1/2) - S⁻_ext,β - Out_lo,β + C_B,β - C_pole,β` and the limits
`Out_lo,β → ∫ k H`, `C_B,β → 0` (for which the note uses Ingham's zero-density estimate) and
`C_pole,β → K(-1/2)` are hypotheses there. Nothing here proves that the two reconstructed traces
differ for any `β`, and nothing here concerns the operators printed on p. 520.
-/

@[expose] public noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped SchwartzMap

namespace RiemannMasullo.Isolated

local notation "Cℚ" => IdeleClassGroup (NumberField.RingOfIntegers ℚ) ℚ
local notation "logMellin" => (fun (f : ℝ → ℂ) ↦ mellin (fun t ↦ f (Real.log t)))
local notation "Λℚ" => explicitFormulaCompletedHeckeL (1 : PontryaginDual Cℚ)

/-- Paper: (12.5.1.4), p. 520, counts zeros with their multiplicities `N(c)`.
The signed divisor of the continued completed zeta function of ℚ, that is, of the completed
Hecke L-function of the trivial idele class character: the multiplicity at a zero, `-1` at the
poles `0` and `1`, and `0` elsewhere.
Reconstruction: the zero count used in mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
def zetaDivisor (s : ℂ) : ℤ :=
  MeromorphicOn.divisor Λℚ univ s

/-- For every `z`, the logarithmic Mellin transform `∫₀^∞ t^{z-1} k(log t) dt` of the explicit
formula equals `probeLaplace k z = ∫ k(r) e^{zr} dr` (substitute `t = e^r`).
Reconstruction: this identifies the transform `K` of mrshu's note 21 (#5571, comment 7255916395,
which cites comments 7250772017 and 7251093338) with the one in `hasSum_heckeExplicitFormula`. -/
theorem logMellin_ofReal_eq_probeLaplace (k : ℝ → ℝ) (z : ℂ) :
    logMellin (fun r ↦ (k r : ℂ)) z = probeLaplace k z := by
  show mellin (fun t ↦ ((k (Real.log t) : ℝ) : ℂ)) z = _
  rw [mellin, ← integral_comp_exp, probeLaplace]
  congr 1
  funext x
  rw [Real.log_exp, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  ring_nf

/-- A Schwartz test with compact support has exponential decay in the sense of Definition
B.2.1.1(2), p. 593: all its derivatives vanish near `±∞`.
Reconstruction: needed to apply the explicit formula to the probe of mrshu's note 21 (#5571, comment
7255916395, which cites comments 7250772017 and 7251093338); the same argument is inlined in a
private proof of `Ch01_Introduction/Sec4`. -/
theorem exponentialDecay_of_hasCompactSupport (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) :
    ExponentialDecay φ := by
  have hz (j : ℕ) : iteratedDeriv j (φ : ℝ → ℂ) =ᶠ[cocompact ℝ] 0 := by
    have hh := hc.iteratedFDeriv (𝕜 := ℝ) j
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hh
    filter_upwards [hh] with x hx
    rw [iteratedDeriv_eq_iteratedFDeriv, hx]
    rfl
  exact ⟨fun j _ _ ↦ ((hz j).filter_mono atTop_le_cocompact).trans_isBigO
    (Asymptotics.isBigO_zero _ _), fun j _ _ ↦ ((hz j).filter_mono atBot_le_cocompact).trans_isBigO
    (Asymptotics.isBigO_zero _ _)⟩

/-- The real place of ℚ and the trivial character have parameters `(0, 0)`. -/
private theorem realHeckeCharacter_parameters_one_rat (w : InfinitePlace ℚ) (hw : w.IsReal) :
    (realHeckeCharacter_parameters (1 : PontryaginDual Cℚ) w hw).exists.choose = (0, 0) := by
  apply (realHeckeCharacter_parameters (1 : PontryaginDual Cℚ) w hw).unique
    (realHeckeCharacter_parameters (1 : PontryaginDual Cℚ) w hw).exists.choose_spec
  refine ⟨rfl, fun x ↦ ?_⟩
  change (1 : ℂ) * _ ^ (0 : ℂ) = (‖(x : ℝ)‖ : ℂ) ^ (0 : ℂ) * _ ^ (0 : ℕ)
  simp

open Classical in
/-- Paper: Theorem B.4.2.2, p. 616, for F = ℚ and the trivial character.
For a Schwartz test `k` with `tsupport k ⊆ (-log 2, 0)`, the signed divisor sum
`∑_ρ div(ρ) K(ρ - 1/2)` converges to the real-place digamma integral alone, with the real
parameters `(0, 0)` of the trivial character: the conductor term and the `log π` term carry
`k 0 = 0`, and every prime-power sample `k(±m log q)` lies outside the support. The two poles
`ρ = 0, 1` are included in the sum, with divisor `-1`; they contribute `-K(-1/2)` and
`-K(1/2)`.
Reconstruction: the "rational explicit formula" step of mrshu's note 21 (#5571, comment 7255916395,
which cites comments 7250772017 and 7251093338), where the probe is seen only through the real
place. -/
theorem hasSum_zetaDivisor_logMellin_of_tsupport_subset (k : 𝓢(ℝ, ℂ))
    (hk : tsupport k ⊆ Ioo (-Real.log 2) 0) :
    HasSum (fun ρ : ℂ ↦ (zetaDivisor ρ : ℂ) * logMellin k (ρ - 1 / 2))
      (∫ t in Ioi (0 : ℝ), heckeArchimedeanDigammaKernel (1 / 2) (1 / 4) (1 / 4) k t) := by
  have hkc : HasCompactSupport k := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hk.trans Ioo_subset_Icc_self)
  have hzero (x : ℝ) (hx : x ∉ Ioo (-Real.log 2) 0) : k x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hk h)
  have hk0 : k 0 = 0 := hzero 0 fun h ↦ lt_irrefl _ h.2
  obtain ⟨hL, hAgree⟩ := explicitFormulaCompletedHeckeL_spec (1 : PontryaginDual Cℚ)
  have H := hasSum_heckeExplicitFormula 1 k (exponentialDecay_of_hasCompactSupport k hkc) _ hL
    hAgree
  convert H using 1
  swap
  have hprime : ∀ j : HeightOneSpectrum (𝓞 ℚ) × ℕ, (fun j : HeightOneSpectrum (𝓞 ℚ) × ℕ ↦
      if (ideleClassNormTwist (1 : PontryaginDual Cℚ) 0).IsUnramifiedAt j.1 then
        let x := ((j.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm j.1.asIdeal : ℝ)
        ((Real.log (Ideal.absNorm j.1.asIdeal : ℝ) * Real.exp (-x / 2) : ℝ) : ℂ) *
          ((ideleClassNormTwist (1 : PontryaginDual Cℚ) 0).localValue j.1 ^ (j.2 + 1) * k x +
            (ideleClassNormTwist (1 : PontryaginDual Cℚ)⁻¹ 0).localValue j.1 ^ (j.2 + 1) *
              k (-x))
      else (0 : ℂ)) j = 0 := by
    intro j
    have hN : 1 < Ideal.absNorm j.1.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm j.1
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm j.1.asIdeal : ℝ) := by exact_mod_cast hN
    have hlog : Real.log 2 ≤ Real.log (Ideal.absNorm j.1.asIdeal : ℝ) :=
      Real.log_le_log two_pos hN2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hm : (1 : ℝ) ≤ ((j.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hx : Real.log 2 ≤ ((j.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm j.1.asIdeal : ℝ) :=
      hlog.trans (le_mul_of_one_le_left (by linarith) hm)
    simp only []
    split_ifs
    · rw [hzero _ fun h ↦ (not_lt.2 (by linarith)) h.2,
        hzero _ fun h ↦ (not_lt.2 (by linarith)) h.1]
      simp
    · rfl
  rw [hk0, mul_zero, zero_sub, tsum_congr hprime, tsum_zero, neg_zero, zero_add, Fintype.sum_unique]
  have hw : (default : InfinitePlace ℚ).IsReal :=
    Subsingleton.elim Rat.infinitePlace default ▸ Rat.isReal_infinitePlace
  rw [dite_eq_left hw]
  simp only [realHeckeCharacter_parameters_one_rat]
  norm_num
  rfl

/-- Every zero of the continued completed zeta function of ℚ has `Re s > 0`.
The library gives `Re s ∈ [0, 1]` (`explicitFormulaCompletedHeckeL_zero_re_mem`). On `Re s = 0`
the functional equation `Λ(1 - s) = ε(s) Λ(s)`, with `ε` entire and nowhere zero, moves the order
to `1 - s`, where it is the order of the Riemann zeta function; that order is `0` by
`riemannZeta_ne_zero_of_one_le_re`, and `s = 0` is a pole. This is classical and unconditional.
Reconstruction: mrshu's note 21 (#5571, comment 7255916395, which cites comments 7250772017 and
7251093338) uses it for `S⁻_ext,β → 0`. -/
theorem re_pos_of_zetaDivisor_pos {s : ℂ} (hs : 0 < zetaDivisor s) : 0 < s.re := by
  have hmem := explicitFormulaCompletedHeckeL_zero_re_mem (1 : PontryaginDual Cℚ) hs
  refine lt_of_le_of_ne hmem.1 fun h0 ↦ ?_
  rcases eq_or_ne s 0 with rfl | hs0
  · have h := (idelicExplicitFormula_trivial_poles (F := ℚ)).1
    rw [zetaDivisor, h] at hs
    norm_num at hs
  obtain ⟨hL, hAgree⟩ := explicitFormulaCompletedHeckeL_spec (1 : PontryaginDual Cℚ)
  have hAgree' : ∀ z : ↥(Complex.re ⁻¹' Ioi (1 : ℝ)),
      Λℚ z = completedHeckeL (1 : PontryaginDual Cℚ)⁻¹ z := by
    rw [inv_one]
    exact hAgree
  obtain ⟨ε, hε, hne, he⟩ :=
    completedHeckeL_continuation_functionalEquation 1 Λℚ Λℚ hL hAgree hL hAgree'
  -- the functional equation moves the order from `s` to `1 - s`
  let r (z : ℂ) := 1 - z
  have hr : HasDerivAt r (-1) s := by simpa [r] using (hasDerivAt_id s).const_sub 1
  have e : Λℚ ∘ r = fun z ↦ ε z * Λℚ z := funext he
  have ho := meromorphicOrderAt_comp_of_deriv_ne_zero (f := Λℚ)
    (show AnalyticAt ℂ r s by dsimp [r]; fun_prop) (hr.deriv.trans_ne (by norm_num))
  rw [e] at ho
  change meromorphicOrderAt (ε * Λℚ) s = _ at ho
  rw [meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt s) (hne s)] at ho
  -- on `Re = 1` the order is that of the Riemann zeta function, which has no zero there
  have hw1 : (1 - s).re = 1 := by simp [← h0]
  have hw : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
  have hζ : MeromorphicOn riemannZeta univ := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      meromorphic_dirichletLFunction (1 : DirichletCharacter ℂ 1)
  have hcmp := meromorphicOrderAt_finiteHeckeL_continuation (K := ℚ) 1 hζ
    (fun z ↦ ((finiteHeckeL_one_eq_dedekindZeta (K := ℚ) z).trans
      (dedekindZeta_rat_eq_riemannZeta z.2)).symm) (s := 1 - s) (by rw [hw1]; exact one_pos)
  have hA := analyticOn_riemannZeta (1 - s) hw
  have hz : meromorphicOrderAt riemannZeta (1 - s) = 0 := by
    rw [hA.meromorphicOrderAt_eq,
      hA.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re hw1.ge)]
    rfl
  have hord : meromorphicOrderAt Λℚ s = 0 := by
    rw [ho]
    change meromorphicOrderAt Λℚ (1 - s) = 0
    rw [← hz, hcmp]
    rfl
  rw [zetaDivisor, MeromorphicOn.divisor_apply hL.meromorphicOn (mem_univ _), hord] at hs
  exact lt_irrefl _ hs

/-- The zeros of the continued completed zeta function of ℚ form a countable set, because the
weighted multiplicities `div(ρ)/(1 + |Im ρ|)²` are summable
(`explicitFormulaCompletedHeckeL_summable_divisor_div_sq`) and all positive.
Reconstruction: used for the generic half-widths of mrshu's note 21 (#5571, comment 7255916395,
which cites comments 7250772017 and 7251093338). -/
theorem countable_setOf_zetaDivisor_pos : {s : ℂ | 0 < zetaDivisor s}.Countable := by
  have h := explicitFormulaCompletedHeckeL_summable_divisor_div_sq (1 : PontryaginDual Cℚ)
  have hc := h.countable_support
  have huniv : Function.support (fun s : {s : ℂ // 0 < MeromorphicOn.divisor Λℚ univ s} ↦
      (MeromorphicOn.divisor Λℚ univ s.val : ℝ) / (1 + |s.val.im|) ^ 2) = univ := by
    ext s
    simp only [Function.mem_support, mem_univ, iff_true]
    have : (0 : ℝ) < MeromorphicOn.divisor Λℚ univ s.val := by exact_mod_cast s.2
    positivity
  rw [huniv] at hc
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hc)

/-- Paper: (12.5.1.4), p. 520, sums over the zeros in a strip `|Re s - 1/2| ≤ α`.
A strip half-width `β` is generic when no zero lies on either edge `Re s = 1/2 ± β`. This is a
condition on the two edges only; it says nothing about the zeros elsewhere.
Reconstruction: the "generic `β`" of mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
def IsGenericHalfWidth (β : ℝ) : Prop :=
  ∀ s : ℂ, 0 < zetaDivisor s → |s.re - 1 / 2| ≠ β

/-- The generic half-widths `β < 1/2` tending to `1/2`.
Reconstruction: the limit `β ↑ 1/2` over generic `β` in mrshu's note 21 (#5571, comment 7255916395,
which cites comments 7250772017 and 7251093338). -/
def genericToHalf : Filter ℝ := 𝓝[<] (1 / 2 : ℝ) ⊓ 𝓟 {β | IsGenericHalfWidth β}

/-- The filter of generic half-widths tending to `1/2` from below is proper: the non-generic
half-widths are the values `|Re ρ - 1/2|` at the countably many zeros, and a countable set has
Lebesgue measure zero, so it cannot contain an interval `(a, 1/2)`.
Reconstruction: the limit over generic `β` of mrshu's note 21 (#5571, comment 7255916395, which
cites comments 7250772017 and 7251093338) is therefore not vacuous. -/
theorem genericToHalf_neBot : genericToHalf.NeBot := by
  rw [genericToHalf, inf_principal_neBot_iff]
  intro V hV
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
  have hB : ((fun s : ℂ ↦ |s.re - 1 / 2|) '' {s | 0 < zetaDivisor s}).Countable :=
    countable_setOf_zetaDivisor_pos.image _
  by_contra hempty
  have hIoo : Ioo a (1 / 2) ⊆ (fun s : ℂ ↦ |s.re - 1 / 2|) '' {s | 0 < zetaDivisor s} := by
    intro β hβ
    by_contra hβB
    exact hempty ⟨β, hsub hβ, fun s hs heq ↦ hβB ⟨s, hs, heq⟩⟩
  have h0 := measure_mono_null hIoo (hB.measure_zero volume)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  exact (not_le.2 (sub_pos.2 (mem_Iio.1 ha))) h0

/-- Paper: (12.5.1.4), p. 520, keeps the zeros inside a strip; this sums those to its left.
The left exterior zero sum `∑ div(ρ) K(ρ - 1/2)` over the zeros with `Re ρ < 1/2 - β`, where
`K` is the logarithmic Mellin transform of `k`. It is a `tsum`, and so `0` if the family is not
summable.
Reconstruction: the term `S⁻_ext,β` of mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
def leftExteriorZeroSum (k : ℝ → ℂ) (β : ℝ) : ℂ :=
  ∑' z : {s : ℂ // 0 < zetaDivisor s ∧ s.re < 1 / 2 - β},
    (zetaDivisor z.val : ℂ) * logMellin k (z.val - 1 / 2)

/-- For every Schwartz test with exponential decay, `S⁻_ext,β → 0` as `β ↑ 1/2`.
The terms are dominated by the absolutely summable family of the explicit formula, and each
zero leaves the left exterior once `1/2 - β < Re ρ`, since every zero has `Re ρ > 0`
(`re_pos_of_zetaDivisor_pos`). No hypothesis on the zeros is made, and the statement says
nothing about whether exterior zeros exist.
Reconstruction: the first exterior limit of mrshu's note 21 (#5571, comment 7255916395, which cites
comments 7250772017 and 7251093338). -/
theorem tendsto_leftExteriorZeroSum (k : 𝓢(ℝ, ℂ)) (hk : ExponentialDecay k) :
    Tendsto (leftExteriorZeroSum k) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
  obtain ⟨hL, hAgree⟩ := explicitFormulaCompletedHeckeL_spec (1 : PontryaginDual Cℚ)
  let term : ℂ → ℂ := fun ρ ↦ (zetaDivisor ρ : ℂ) * logMellin k (ρ - 1 / 2)
  have hsum : Summable term := (hasSum_heckeExplicitFormula 1 k hk _ hL hAgree).summable
  have hnorm : Summable fun ρ ↦ ‖term ρ‖ := summable_norm_iff.2 hsum
  let f : ℝ → ℂ → ℂ := fun β ↦ {ρ | 0 < zetaDivisor ρ ∧ ρ.re < 1 / 2 - β}.indicator term
  have heq : leftExteriorZeroSum k = fun β ↦ ∑' ρ, f β ρ :=
    funext fun β ↦ tsum_subtype {ρ | 0 < zetaDivisor ρ ∧ ρ.re < 1 / 2 - β} term
  have hpt (ρ : ℂ) : Tendsto (fun β ↦ f β ρ) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
    by_cases hρ : 0 < zetaDivisor ρ
    · have hre := re_pos_of_zetaDivisor_pos hρ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show 1 / 2 - ρ.re < 1 / 2 by linarith)] with β hβ
      refine (indicator_of_notMem (fun h ↦ ?_) _).symm
      have := h.2
      linarith [hβ.1]
    · exact tendsto_const_nhds.congr fun β ↦ (indicator_of_notMem
        (s := {ρ | 0 < zetaDivisor ρ ∧ ρ.re < 1 / 2 - β}) (fun h ↦ hρ h.1) _).symm
  rw [heq]
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ ↦ (0 : ℂ)) hnorm hpt
    (Eventually.of_forall fun β ρ ↦ norm_indicator_le_norm_self _ _)

/-- `S⁻_ext,β → 0` along the generic half-widths tending to `1/2`, a finer filter.
Reconstruction: as in `tendsto_leftExteriorZeroSum`, from mrshu's note 21 (#5571, comment
7255916395, which cites comments 7250772017 and 7251093338). -/
theorem tendsto_leftExteriorZeroSum_genericToHalf (k : 𝓢(ℝ, ℂ)) (hk : ExponentialDecay k) :
    Tendsto (leftExteriorZeroSum k) genericToHalf (𝓝 0) :=
  (tendsto_leftExteriorZeroSum k hk).mono_left inf_le_left

/-- For arbitrary functions `L G S Out CB Cp : ℝ → ℂ` and constants `Kminus I` along a proper
filter: if eventually `L - G = Kminus - S - Out + CB - Cp`, with `S → 0`, `Out → I`, `CB → 0`
and `Cp → Kminus`, then `L - G → -I`, and if moreover `I ≠ 0` then eventually `L ≠ G`.
Reconstruction: the last step of mrshu's note 21 (#5571, comment 7255916395). There `L` and `G` are
the two reconstructed traces, which the note takes from the local wall calculation (comment
7250772017) and the global two-ended calculation (comment 7251093338); here they are arbitrary, and
every hypothesis is explicit. -/
theorem note21_assembly {l : Filter ℝ} [l.NeBot] (L G S Out CB Cp : ℝ → ℂ) (Kminus I : ℂ)
    (hId : ∀ᶠ β in l, L β - G β = Kminus - S β - Out β + CB β - Cp β)
    (hS : Tendsto S l (𝓝 0)) (hOut : Tendsto Out l (𝓝 I)) (hCB : Tendsto CB l (𝓝 0))
    (hCp : Tendsto Cp l (𝓝 Kminus)) (hI : I ≠ 0) :
    Tendsto (fun β ↦ L β - G β) l (𝓝 (-I)) ∧ ∀ᶠ β in l, L β ≠ G β := by
  have hlim : Tendsto (fun β ↦ Kminus - S β - Out β + CB β - Cp β) l
      (𝓝 (Kminus - 0 - I + 0 - Kminus)) :=
    (((tendsto_const_nhds.sub hS).sub hOut).add hCB).sub hCp
  have hval : Kminus - 0 - I + 0 - Kminus = -I := by ring
  rw [hval] at hlim
  have h1 : Tendsto (fun β ↦ L β - G β) l (𝓝 (-I)) :=
    hlim.congr' (hId.mono fun β hβ ↦ hβ.symm)
  refine ⟨h1, ?_⟩
  have hne : (-I) ≠ 0 := neg_ne_zero.mpr hI
  filter_upwards [h1.eventually_ne hne] with β hβ
  exact fun h ↦ hβ (by rw [h, sub_self])

/-- There is a Schwartz test `k` supported in `(-log 2, 0)` such that: both polar moments
`K(1/2)` and `K(-1/2)` vanish; the explicit formula over ℚ sees `k` only through the real place;
the left exterior zero sum tends to `0` along the generic half-widths `β ↑ 1/2`;
`∫ k H ≠ 0`; and for all functions `L G Out CB Cp : ℝ → ℂ`, if eventually
`L - G = K(-1/2) - S⁻_ext - Out + CB - Cp`, with `Out → ∫ k H`, `CB → 0` and `Cp → K(-1/2)`,
then `L - G → -∫ k H` and eventually `L ≠ G`.
Reconstruction: mrshu's note 21 (#5571, comment 7255916395). The identity and the three limits are
hypotheses about objects that are not defined in Lean: the traces `L_β`, `G_β` (comments 7250772017
and 7251093338), the low-pass crossing, the exterior Blaschke part and the lower principal row. The
theorem proves none of them and does not show that any two traces differ. -/
theorem exists_probe_eventually_ne_of_note21Identity :
    ∃ k : 𝓢(ℝ, ℂ), tsupport k ⊆ Ioo (-Real.log 2) 0 ∧
      logMellin k (1 / 2) = 0 ∧ logMellin k (-1 / 2) = 0 ∧
      HasSum (fun ρ : ℂ ↦ (zetaDivisor ρ : ℂ) * logMellin k (ρ - 1 / 2))
        (∫ t in Ioi (0 : ℝ), heckeArchimedeanDigammaKernel (1 / 2) (1 / 4) (1 / 4) k t) ∧
      Tendsto (leftExteriorZeroSum k) genericToHalf (𝓝 0) ∧
      (∫ r, k r * (lowPassH r : ℂ)) ≠ 0 ∧
      ∀ L G Out CB Cp : ℝ → ℂ,
        (∀ᶠ β in genericToHalf, L β - G β =
          logMellin k (-1 / 2) - leftExteriorZeroSum k β - Out β + CB β - Cp β) →
        Tendsto Out genericToHalf (𝓝 (∫ r, k r * (lowPassH r : ℂ))) →
        Tendsto CB genericToHalf (𝓝 0) →
        Tendsto Cp genericToHalf (𝓝 (logMellin k (-1 / 2))) →
        Tendsto (fun β ↦ L β - G β) genericToHalf (𝓝 (-∫ r, k r * (lowPassH r : ℂ))) ∧
          ∀ᶠ β in genericToHalf, L β ≠ G β := by
  obtain ⟨-, k, -, -, -, -, hsmooth, hc, hsupp, hplus, hminus, -, hint⟩ :=
    exists_probe_polarMoments_eq_zero_integral_mul_lowPassH_ne_zero
  have hcc : HasCompactSupport fun r ↦ (k r : ℂ) := hc.comp_left Complex.ofReal_zero
  let kc : 𝓢(ℝ, ℂ) := hcc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth)
  have hkc (r : ℝ) : kc r = (k r : ℂ) := rfl
  have hsuppc : tsupport kc ⊆ Ioo (-Real.log 2) 0 :=
    (tsupport_comp_subset Complex.ofReal_zero k).trans hsupp
  have hmell (z : ℂ) : logMellin kc z = probeLaplace k z :=
    logMellin_ofReal_eq_probeLaplace k z
  have hI : (∫ r, kc r * (lowPassH r : ℂ)) ≠ 0 := by
    simp_rw [hkc, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    exact_mod_cast hint
  have hS := tendsto_leftExteriorZeroSum_genericToHalf kc
    (exponentialDecay_of_hasCompactSupport kc hcc)
  refine ⟨kc, hsuppc, by rw [hmell]; exact_mod_cast hplus, by rw [hmell]; exact_mod_cast hminus,
    hasSum_zetaDivisor_logMellin_of_tsupport_subset kc hsuppc, hS, hI,
    fun L G Out CB Cp hId hOut hCB hCp ↦ ?_⟩
  have := genericToHalf_neBot
  exact note21_assembly L G _ Out CB Cp _ _ hId hS hOut hCB hCp hI

end RiemannMasullo.Isolated
