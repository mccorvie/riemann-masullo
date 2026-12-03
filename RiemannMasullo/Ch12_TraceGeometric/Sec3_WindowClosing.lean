module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# §12.3: an acceptance test for window-positivity routes to the p. 520 step

Theorem 12.5.1.1 (Trace Formula, pp. 519–520) is the main theorem of the manuscript. The step
of its proof on p. 520 is one of the project's open steps. One proposal for supplying it goes
through positivity of Weil's window forms. Prove positivity at a base window, carry it from each
window to the next, and conclude with Weil's criterion. This file is the project's checked
acceptance test for any mechanism proposed for that continuation. Every statement in it is an
abstract core with a complete proof. Matching a manuscript statement to a hypothesis is a
reading (R1, R2 below), not Lean. Nothing imports this file.

## The window forms

Weil's distribution `𝒲` is a linear functional on test functions `φ` on the idele class group.
Its value at `φ` is the sum of the Mellin transform of `φ` over the zeros. By Weil's explicit
formula it is also the pole terms minus the local terms of the prime side, and (R1) below reads
the manuscript's statements through that prime-side expression. Fix a window
`W_X = [−L, L]` of log-norms, with `L = ½ log X`. For `h` supported in `W_X` the window form is
`Q_X(h) = 𝒲(h ⋆ h̃)`, where `h̃(g)` is the conjugate of `h(g⁻¹)`. It splits as `Q_X = A₀ + P`.
Here `A₀` collects the local terms of the prime side (Theorem 12.4.1.1, p. 514, in its full-band
limit) and `P` is the pole term, the two Mellin values at `|·|_F^{±1/2}` that p. 520 subtracts.
By Weil's criterion (Weil 1952), in the window form of Yoshida 1992 (Props. 1–2), RH holds
exactly when the window forms are positive for every `X`. Write `λ₁(X)` for the bottom of `Q_X`.
It decreases in `X`, since the windows are nested.

In Lean the windows are an increasing family `W : ℝ → Submodule ℝ E` of subspaces of a normed
space `E`. The test functions form a real vector space `V`, the map `T : E → V` stands for
`h ↦ h ⋆ h̃`, and `windowForm T 𝒲 h = 𝒲 (T h)`. Positivity at a window is `WinPos`, coercivity
with a positive constant. Of `T` only `δ₁ (T h) = ‖h‖²` is used.

## The conductor shift

Let `δ₁` be evaluation at the norm-one point, `δ₁ φ = φ(1)`. Since `δ₁(h ⋆ h̃) = ‖h‖²`, adding
`c δ₁` to Weil's distribution adds `c‖h‖²` to every window form at once. The shifted datum
`ζ_c = 𝒲 + c δ₁` has window forms `Q_X + c‖·‖²` and bottoms `λ₁(X) + c`
(`windowForm_conductor`, `shift`, `winPos_shift_iff_of_isGreatest`). In Theorem 12.4.1.1
(p. 514) this direction is the term `φ(1) log(λλ')`.

The manuscript's standing hypothesis (1.7.2.1) on p. 35 is `φ(C¹_F) = 0`. It restricts the trace
formula to tests that vanish on the norm-one classes, in particular at `1`. Every identity proved
for such tests holds for `𝒲 + c δ₁` exactly when it holds for `𝒲`, so it is blind to the shift
(`CBlind`, `agreeOn_cblind`). The same page notes that the only `φ = ψ ⋆ ψ̃` satisfying (1.7.2.1)
is `0`, and §1.4.6 (p. 30) says that Weil's positivity criterion is not used.

## The three closing cases

A mechanism *carries the step `X → X'`* if every datum `𝒲'` that satisfies it and is positive at
every window `Y ≤ X` is positive at `X'`. For each kind of mechanism below, the step is one of
(i) a collapse to positivity at the larger window, (ii) a quantitative failure, or (iii) a named
classical zero statement.

* (A) c-blind mechanisms are statements unchanged under `𝒲 ↦ 𝒲 + c δ₁`, together with every
  Boolean combination of them (`cblind_forall`, `cblind_exists`, `cblind_not`, `cblind_imp`).
  They carry no step across a strict drop of `λ₁` (`closing_A`), not even with a quantitative
  base certificate (`closing_A_certificate`). What a step needs beyond them is the conditional
  step itself (`closing_A_used_content`, case (i)). Take the classical dichotomy as hypotheses:
  RH gives `λ₁ → 0` (Zhu, arXiv:2608.24827, Thm 1.3), and ¬RH gives some `λ₁ < 0` (Weil 1952;
  Yoshida 1992, Prop. 1). Then no blind statement carries the continuation from a positive base
  (`no_blind_continuation`). A statement that does carry it excludes conductor shifts of every
  positive size (`exact_conductor_global`). A statement that tolerates every shift of size at
  most `η` carries a step only to windows with `η < λ₁(X')` (`resolution_lt_fixed`).
* (B) c-sensitive mechanisms see `𝒲` at tests with `φ(1) ≠ 0`. If they read `𝒲` only on lags
  below the new shell, they carry no step (`closing_B_window`). Nor does a set of identities that
  leaves free a signed direction (`closing_signed`) or a bounded direction above a threshold
  (`residue_threshold`). Identities that pin `𝒲` make the step equivalent to positivity of `ζ`
  at `X'`, with nothing used from window `X` (`pinning_exact_iff`, `closing_B_pinned`, case (i)).
  At a finite cutoff with certified error `η > 0` there is no step beyond some window
  (`closing_B_cutoff_fixed`, case (ii)).
* (C) The continuation in the spectral variable (§1.4.5, pp. 29–30: "since `a > 0` is
  arbitrary") has as content a zero-free strip of every width. That is Mathlib's
  `RiemannHypothesis` (`forall_zerosInStrip_iff`, case (iii)).

The closing is per mechanism, and it cannot be made uniform. Suppose the identities pin `ζ`
(rigidity, Hamburger 1921) and positivity of `ζ` is RH (Weil). Then a datum that satisfies all of
them and fails positivity exists exactly when RH fails (`semantic_obstruction_iff`).

## Modelling assumptions

* (R1) A manuscript statement used in a step is read as a predicate on the prime-side functional
  `𝒲`, with every `𝒲`-free object held fixed. This is how a statement becomes a hypothesis `H` of
  the lemmas below.
* (R2) The manuscript's statements are classified into (A), (B) and (C): which are c-blind (fixed
  tests satisfying (1.7.2.1), and statements that do not mention `𝒲`), which read `𝒲` only below
  the new shell, and which pin it. This classification is a reading of the manuscript, checked by
  hand. It is not Lean.

## Acceptance test

A new mechanism for the p. 520 step through window positivity must meet five requirements. To test
one, write the mechanism as a predicate on `𝒲` (R1) and check the hypotheses of the lemmas named
under each requirement. If the hypotheses of one of them hold, the mechanism carries no step, or
its step is positivity at the next window.

Positivity here is `WinPos`, coercivity with a positive constant on each window. For `ζ` that is
what the Riemann hypothesis gives at every window (Zhu, arXiv:2608.24827, Prop. 2.3). For a curve
over a finite field the window forms have finite rank, so on large windows positivity can only
mean a bottom of `0`, and the conductor has to be fixed exactly. Weil's proof does that through
the integer `2 − 2g`. `Sec3_WindowClosingCalibration.lean` runs the test on that proof.

1. It sees the conductor, that is, it is not c-blind. Tests: `closing_A`,
   `closing_A_used_content`, `no_blind_continuation`. The closure lemmas `cblind_forall`,
   `cblind_exists`, `cblind_not` and `cblind_imp` show that combining blind statements does not
   help.
2. It resolves the conductor, and the zero weights, to the size of the margin `λ₁(X')`. The
   round computed `λ₁(5) ≈ 9 × 10⁻¹⁸` and `λ₁(6) ≈ 7 × 10⁻²³`, and under RH
   `λ₁(X) ≤ exp(−½ √X log X)` for large `X` (Zhu, Thm 1.3). Tests: `resolution_lt_fixed`,
   `exact_conductor_global`, `closing_A_certificate`, `closing_B_cutoff_fixed` and
   `residue_threshold`. By the last one, the statements must fix `𝒲` on the new near-null
   direction of `ζ` to relative accuracy `λ₁(X')/λ₁(X)`.
3. It uses the Euler product and the functional equation together. Test:
   `semantic_obstruction_iff`. A mechanism whose model class contains a datum that is positive on
   every window up to `X` and not at `X'` carries no step `X → X'`. Over `ℚ` only rigidity
   excludes every such datum, and rigidity (Hamburger 1921) needs the Dirichlet series and the
   functional equation together. With the functional equation alone, data of
   Davenport–Heilbronn type remain. With the Euler product alone, data of Beurling type remain.
   This last part is a reading, not Lean.
4. Pinning `𝒲` is not enough. Tests: `step_family_iff`, `exists_step_failure_before`,
   `conditional_step_fails_iff`, `closing_A_used_content`, `pinning_exact_iff` and
   `closing_B_pinned`. A statement that pins `𝒲` on the larger window turns the step into
   positivity of the actual datum there and contributes nothing from the smaller windows
   (case (i)). Such a mechanism needs a separate proof of that positivity, from a source other
   than the statements that pin `𝒲`. Weil's proof for curves over finite fields is of this
   kind. For a curve `C` of genus `g` over `𝔽_q`, the term of the explicit formula at the
   norm-one point is `α(0)(2 − 2g) log q` (Deninger, arXiv:math/0204194, (2)), and `2 − 2g` is
   the self-intersection of the diagonal on `C × C`. The Castelnuovo–Severi inequality, a
   consequence of the Hodge index theorem, then proves the positivity (Milne,
   arXiv:1509.00797, §1, Thm 1.5). A step lemma also flags every failing datum before it fails,
   so an early flag is no evidence of content (`exists_step_failure_before`).
5. It is exact on the zeros, the lowest ones most. In the round's numerics, moving the lowest
   pair of zeros of ζ off the line by `10⁻¹⁴` to `10⁻²⁵` already makes a window form with
   `8 ≤ X ≤ 12` negative. Tests: `closing_B_window` and `closing_signed` (statements that read
   `𝒲` only below the new shell carry nothing), `residue_threshold`, and
   `forall_zerosInStrip_iff` (a statement about every strip width is RH).

## Sources

Weil 1952 (the positivity criterion). Yoshida, Adv. Stud. Pure Math. 21 (1992), Props. 1–2 (its
window form). Zhu, arXiv:2608.24827, Thms 1.2–1.3 (the certified base window, and `λ₁ → 0` under
RH), used only as hypotheses. Hamburger 1921 (rigidity), a hypothesis. Connes, Selecta Math. 5
(1999), for the conductor reading of the `φ(1)` terms. The abstract cores were drafted with Claude
during a research round on §12.3 and curated into this file.
-/

@[expose] public noncomputable section

open Filter Topology

namespace RiemannMasullo.WindowClosing

/-! ## 1. Windows and positivity -/

section Windows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The form `q` is `δ`-coercive on the window `K`: `δ ‖v‖² ≤ q v` for every `v ∈ K`. -/
def Coercive (q : E → ℝ) (K : Submodule ℝ E) (δ : ℝ) : Prop :=
  ∀ v ∈ K, δ * ‖v‖ ^ 2 ≤ q v

/-- Positivity of the form `q` at the window `K`: it is `δ`-coercive there for some `δ > 0`, that
is, its bottom on `K` is positive. -/
def WinPos (q : E → ℝ) (K : Submodule ℝ E) : Prop :=
  ∃ δ > 0, Coercive q K δ

/-- Coercivity passes to smaller windows. -/
theorem Coercive.mono {q : E → ℝ} {K K' : Submodule ℝ E} {δ : ℝ} (h : K ≤ K')
    (hq : Coercive q K' δ) : Coercive q K δ :=
  fun v hv ↦ hq v (h hv)

/-- Coercivity passes to smaller constants. -/
theorem Coercive.anti {q : E → ℝ} {K : Submodule ℝ E} {δ δ' : ℝ} (hδ : δ' ≤ δ)
    (hq : Coercive q K δ) : Coercive q K δ' :=
  fun v hv ↦ le_trans (mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖v‖)) (hq v hv)

/-- Positivity passes to smaller windows. -/
theorem WinPos.mono {q : E → ℝ} {K K' : Submodule ℝ E} (h : K ≤ K') (hq : WinPos q K') :
    WinPos q K := by
  obtain ⟨δ, hδ, hc⟩ := hq
  exact ⟨δ, hδ, hc.mono h⟩

/-- For nested windows, positivity at every window `Y ≤ X` is positivity at `X`. -/
theorem forall_le_winPos_iff {q : E → ℝ} {W : ℝ → Submodule ℝ E} (hW : Monotone W) (X : ℝ) :
    (∀ Y ≤ X, WinPos q (W Y)) ↔ WinPos q (W X) :=
  ⟨fun h ↦ h X le_rfl, fun h _ hY ↦ h.mono (hW hY)⟩

/-- If `lam X` is the bottom of `q` on each window `W X` (its largest coercivity constant), then
`lam` decreases: the windows are nested. -/
theorem bottom_antitone {q : E → ℝ} {W : ℝ → Submodule ℝ E} (hW : Monotone W) {lam : ℝ → ℝ}
    (hlam : ∀ X, IsGreatest {δ | Coercive q (W X) δ} (lam X)) : Antitone lam :=
  fun X Y hXY ↦ (hlam X).2 ((hlam Y).1.mono (hW hXY))

/-- Induction along the windows: positivity at a base window `X₀`, and a step of fixed length
`h > 0` from every positive window `X ≥ X₀`, give positivity at every window. -/
theorem winPos_of_base_step {q : E → ℝ} {W : ℝ → Submodule ℝ E} (hW : Monotone W)
    {X₀ h : ℝ} (hh : 0 < h) (base : WinPos q (W X₀))
    (step : ∀ X, X₀ ≤ X → WinPos q (W X) → WinPos q (W (X + h))) :
    ∀ X, WinPos q (W X) := by
  have chain : ∀ n : ℕ, WinPos q (W (X₀ + n * h)) := by
    intro n
    induction n with
    | zero => simpa using base
    | succ n ih =>
      have hle : X₀ ≤ X₀ + n * h := by
        have : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh.le
        linarith
      have := step _ hle ih
      have e : X₀ + (n : ℝ) * h + h = X₀ + ((n + 1 : ℕ) : ℝ) * h := by
        push_cast; ring
      rwa [e] at this
  intro X
  obtain ⟨n, hn⟩ := exists_nat_ge ((X - X₀) / h)
  have hX : X ≤ X₀ + n * h := by
    have := (div_le_iff₀ hh).mp hn
    linarith
  exact (chain n).mono (hW hX)

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. Given positivity at the base window, the
family of window steps `X → X + h` (`X ≥ X₀`) is equivalent to positivity at every window. As a
family, a step lemma says exactly what Weil's criterion needs.
Reconstruction: The manuscript states no window continuation. This is an abstract core of the
project's analysis of the p. 520 step. The instantiation is by the readings (R1) and (R2). -/
theorem step_family_iff {q : E → ℝ} {W : ℝ → Submodule ℝ E} (hW : Monotone W)
    {X₀ h : ℝ} (hh : 0 < h) (base : WinPos q (W X₀)) :
    (∀ X, X₀ ≤ X → WinPos q (W X) → WinPos q (W (X + h))) ↔ ∀ X, WinPos q (W X) :=
  ⟨winPos_of_base_step hW hh base, fun hall X _ _ ↦ hall (X + h)⟩

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. The same as `step_family_iff` when each
step may use positivity at every window `Y ≤ X`, as the closing lemmas below allow.
Reconstruction: An abstract core, as for `step_family_iff`. -/
theorem step_family_iff_forall_le {q : E → ℝ} {W : ℝ → Submodule ℝ E} (hW : Monotone W)
    {X₀ h : ℝ} (hh : 0 < h) (base : WinPos q (W X₀)) :
    (∀ X, X₀ ≤ X → (∀ Y ≤ X, WinPos q (W Y)) → WinPos q (W (X + h))) ↔
      ∀ X, WinPos q (W X) := by
  simp only [forall_le_winPos_iff hW]
  exact step_family_iff hW hh base

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. A datum positive at `X₀` and not at
`X₁` fails the step of any length `h > 0` at some window `X` with `X₀ ≤ X < X₁`. So a step
lemma flags every failing datum strictly before it fails, and "fails early" tests are automatic.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem exists_step_failure_before {q : E → ℝ} {W : ℝ → Submodule ℝ E} (hW : Monotone W)
    {X₀ X₁ h : ℝ} (hh : 0 < h) (base : WinPos q (W X₀)) (fail : ¬ WinPos q (W X₁)) :
    ∃ X, X₀ ≤ X ∧ X < X₁ ∧ WinPos q (W X) ∧ ¬ WinPos q (W (X + h)) := by
  set A : Set ℝ := {X | WinPos q (W X)} with hA
  have hdown : ∀ {Y Z : ℝ}, Z ≤ Y → Y ∈ A → Z ∈ A := fun hZY hY ↦ WinPos.mono (hW hZY) hY
  have hlt : ∀ Y ∈ A, Y < X₁ := by
    intro Y hY
    by_contra hge
    exact fail (hdown (not_lt.mp hge) hY)
  have hne : A.Nonempty := ⟨X₀, base⟩
  have hbdd : BddAbove A := ⟨X₁, fun Y hY ↦ (hlt Y hY).le⟩
  set Xs := sSup A with hXs
  have hX0s : X₀ ≤ Xs := le_csSup hbdd base
  have hout : ∀ Y, Xs < Y → Y ∉ A := fun Y hY hYA ↦ absurd (le_csSup hbdd hYA) (not_le.mpr hY)
  by_cases hcase : X₀ ≤ Xs - h / 2
  · refine ⟨Xs - h / 2, hcase, ?_, ?_, ?_⟩
    · linarith [csSup_le hne fun Y hY ↦ (hlt Y hY).le]
    · obtain ⟨Y, hYA, hY⟩ := exists_lt_of_lt_csSup hne (show Xs - h / 2 < Xs by linarith)
      exact hdown hY.le hYA
    · exact hout _ (by linarith)
  · exact ⟨X₀, le_rfl, hlt X₀ base, base, hout _ (by linarith)⟩

end Windows

/-! ## 2. The conductor shift -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The form `q` shifted by `c` times the squared norm, `q + c ‖·‖²`. On window forms this is the
effect of the conductor shift `𝒲 ↦ 𝒲 + c δ₁` (`windowForm_conductor`). -/
def shift (q : E → ℝ) (c : ℝ) : E → ℝ := fun v ↦ q v + c * ‖v‖ ^ 2

/-- The shifted form is `δ`-coercive exactly when the original is `(δ - c)`-coercive. -/
theorem coercive_shift_iff {q : E → ℝ} {K : Submodule ℝ E} {c δ : ℝ} :
    Coercive (shift q c) K δ ↔ Coercive q K (δ - c) := by
  constructor
  · intro h v hv
    have h1 := h v hv
    simp only [shift] at h1
    nlinarith [sq_nonneg ‖v‖]
  · intro h v hv
    have h1 := h v hv
    simp only [shift]
    nlinarith [sq_nonneg ‖v‖]

/-- The shifted form is positive at a window exactly when the original is coercive there with a
constant above `-c`. -/
theorem winPos_shift_iff {q : E → ℝ} {K : Submodule ℝ E} {c : ℝ} :
    WinPos (shift q c) K ↔ ∃ δ, -c < δ ∧ Coercive q K δ := by
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε - c, by linarith, coercive_shift_iff.mp h⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ + c, by linarith, coercive_shift_iff.mpr ?_⟩
    simpa using h

/-- If `l` is the bottom of `q` on `K` (its largest coercivity constant), the shifted form is
positive exactly when `0 < l + c`. This is how the statements below about the bottom `λ₁` read
on the shift line. -/
theorem winPos_shift_iff_of_isGreatest {q : E → ℝ} {K : Submodule ℝ E} {l : ℝ}
    (hl : IsGreatest {δ | Coercive q K δ} l) (c : ℝ) : WinPos (shift q c) K ↔ 0 < l + c := by
  rw [winPos_shift_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    linarith [hl.2 h]
  · exact fun h ↦ ⟨l, by linarith, hl.1⟩

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. A strict drop gives a failing shift:
if `q` is `δ`-coercive on `K` and some nonzero `v'` in `K'` has Rayleigh quotient at most
`m < δ`, then some shift of `q` is positive on `K` and not on `K'`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem exists_shift_step_failure {q : E → ℝ} {K K' : Submodule ℝ E} {δ m : ℝ}
    (hcoer : Coercive q K δ) {v' : E} (hv' : v' ∈ K') (hv0 : v' ≠ 0)
    (hm : q v' ≤ m * ‖v'‖ ^ 2) (hgap : m < δ) :
    ∃ c, WinPos (shift q c) K ∧ ¬ WinPos (shift q c) K' := by
  refine ⟨-(δ + m) / 2, ⟨(δ - m) / 2, by linarith, ?_⟩, ?_⟩
  · intro v hv
    have h1 := hcoer v hv
    simp only [shift]
    nlinarith [sq_nonneg ‖v‖]
  · rintro ⟨ε, hε, hc⟩
    have h1 := hc v' hv'
    simp only [shift] at h1
    have hpos : 0 < ‖v'‖ ^ 2 := by positivity
    nlinarith

end Shift

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. On the shift line, where the shifted
datum `ζ_c` has bottom `lam X + c` at window `X`, the conditional step `X → X'` fails exactly
for `c ∈ (-λ₁(X), -λ₁(X')]`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem conditional_step_fails_iff {lam : ℝ → ℝ} {X X' c : ℝ} :
    ¬ (0 < lam X + c → 0 < lam X' + c) ↔ (-lam X < c ∧ c ≤ -lam X') := by
  constructor
  · intro h
    by_contra h'
    apply h
    intro hx
    by_contra hx'
    apply h'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ h
    have := h (by linarith)
    linarith

/-! ## 3. Closing (A): c-blind statements -/

section Distributions

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]

/-- The window form of a functional `𝒲` on test functions, through the map `T` that stands for
`h ↦ h ⋆ h̃`: `windowForm T 𝒲 h = 𝒲 (T h)`. -/
def windowForm (T : E → V) (𝒲 : V →ₗ[ℝ] ℝ) : E → ℝ := fun h ↦ 𝒲 (T h)

/-- The window form is linear in the functional. -/
theorem windowForm_add_smul (T : E → V) (𝒲 v : V →ₗ[ℝ] ℝ) (t : ℝ) (h : E) :
    windowForm T (𝒲 + t • v) h = windowForm T 𝒲 h + t * windowForm T v h := by
  simp [windowForm]

/-- Paper: (1.7.2.1), p. 35. A statement `H` about the functional `𝒲` is blind to the conductor
if it holds for `𝒲 + c δ₁` exactly when it holds for `𝒲`, for every `c`.
Reconstruction: The reading (R1) of a manuscript statement as a predicate on `𝒲`. Under it,
(1.7.2.1) makes every identity on the manuscript's tests blind in this sense (`agreeOn_cblind`).
Deviation: Blindness is defined for the evaluation `δ₁` at `1`. Tests with (1.7.2.1) vanish on
all of `C¹_F`, which is more. -/
def CBlind (δ₁ : V →ₗ[ℝ] ℝ) (H : (V →ₗ[ℝ] ℝ) → Prop) : Prop :=
  ∀ (𝒲 : V →ₗ[ℝ] ℝ) (c : ℝ), H (𝒲 + c • δ₁) ↔ H 𝒲

/-- Paper: (1.7.2.1), p. 35. A statement that depends on `𝒲` only through its values at tests
with `φ(1) = 0` is blind to the conductor. -/
theorem cblind_of_eqOn_ker (δ₁ : V →ₗ[ℝ] ℝ) (H : (V →ₗ[ℝ] ℝ) → Prop)
    (hH : ∀ 𝒲 𝒲' : V →ₗ[ℝ] ℝ, (∀ φ, δ₁ φ = 0 → 𝒲 φ = 𝒲' φ) → (H 𝒲 ↔ H 𝒲')) :
    CBlind δ₁ H :=
  fun 𝒲 c ↦ hH _ _ fun φ hφ ↦ by simp [hφ]

/-- A statement that does not mention `𝒲` (about operators, norms or supports) is blind. -/
theorem cblind_const (δ₁ : V →ₗ[ℝ] ℝ) (P : Prop) : CBlind δ₁ fun _ ↦ P :=
  fun _ _ ↦ Iff.rfl

/-- Any conjunction of blind statements is blind. -/
theorem cblind_forall {ι : Sort*} {δ₁ : V →ₗ[ℝ] ℝ} {H : ι → (V →ₗ[ℝ] ℝ) → Prop}
    (hH : ∀ i, CBlind δ₁ (H i)) : CBlind δ₁ fun 𝒲 ↦ ∀ i, H i 𝒲 :=
  fun 𝒲 c ↦ forall_congr' fun i ↦ hH i 𝒲 c

/-- Any disjunction of blind statements is blind. -/
theorem cblind_exists {ι : Sort*} {δ₁ : V →ₗ[ℝ] ℝ} {H : ι → (V →ₗ[ℝ] ℝ) → Prop}
    (hH : ∀ i, CBlind δ₁ (H i)) : CBlind δ₁ fun 𝒲 ↦ ∃ i, H i 𝒲 :=
  fun 𝒲 c ↦ exists_congr fun i ↦ hH i 𝒲 c

/-- The negation of a blind statement is blind. -/
theorem cblind_not {δ₁ : V →ₗ[ℝ] ℝ} {H : (V →ₗ[ℝ] ℝ) → Prop} (hH : CBlind δ₁ H) :
    CBlind δ₁ fun 𝒲 ↦ ¬ H 𝒲 :=
  fun 𝒲 c ↦ not_congr (hH 𝒲 c)

/-- An implication between blind statements is blind. -/
theorem cblind_imp {δ₁ : V →ₗ[ℝ] ℝ} {H H' : (V →ₗ[ℝ] ℝ) → Prop} (hH : CBlind δ₁ H)
    (hH' : CBlind δ₁ H') : CBlind δ₁ fun 𝒲 ↦ H 𝒲 → H' 𝒲 :=
  fun 𝒲 c ↦ imp_congr (hH 𝒲 c) (hH' 𝒲 c)

/-- The data that agree with `𝒲` at every test of `𝒯`: the model class of the identities
"`𝒲'(φ)` equals the prime side of `φ`" for `φ ∈ 𝒯`, read by (R1). -/
def AgreeOn (𝒯 : Set V) (𝒲 𝒲' : V →ₗ[ℝ] ℝ) : Prop := ∀ φ ∈ 𝒯, 𝒲' φ = 𝒲 φ

/-- Paper: (1.7.2.1), p. 35. Identities at tests with `φ(1) = 0`, such as those satisfying
(1.7.2.1), are blind to the conductor, however many of them are taken. -/
theorem agreeOn_cblind {δ₁ : V →ₗ[ℝ] ℝ} {𝒯 : Set V} (h𝒯 : ∀ φ ∈ 𝒯, δ₁ φ = 0)
    (𝒲 : V →ₗ[ℝ] ℝ) : CBlind δ₁ (AgreeOn 𝒯 𝒲) := by
  intro 𝒲' c
  simp only [AgreeOn]
  refine forall₂_congr fun φ hφ ↦ ?_
  simp [h𝒯 φ hφ]

/-- A functional that agrees with `𝒲` on `ker δ₁` and at one test with `δ₁ φ₀ ≠ 0` is `𝒲`. -/
theorem eq_of_eqOn_ker_of_apply {δ₁ 𝒲 𝒲' : V →ₗ[ℝ] ℝ} {φ₀ : V} (h0 : δ₁ φ₀ ≠ 0)
    (hker : ∀ φ, δ₁ φ = 0 → 𝒲' φ = 𝒲 φ) (hφ₀ : 𝒲' φ₀ = 𝒲 φ₀) : 𝒲' = 𝒲 := by
  ext φ
  have hk : δ₁ (φ - (δ₁ φ / δ₁ φ₀) • φ₀) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, sub_self]
  have h1 := hker _ hk
  rw [map_sub, map_sub, map_smul, map_smul, hφ₀] at h1
  exact sub_left_inj.mp h1

/-- The functionals that agree with `𝒲` on `ker δ₁` are exactly the shift line `𝒲 + c δ₁`. So the
conductor shift is the only freedom that the identities at tests with `φ(1) = 0` leave. -/
theorem eq_add_smul_of_eqOn_ker {δ₁ 𝒲 𝒲' : V →ₗ[ℝ] ℝ} {φ₀ : V} (h0 : δ₁ φ₀ ≠ 0)
    (hker : ∀ φ, δ₁ φ = 0 → 𝒲' φ = 𝒲 φ) :
    𝒲' = 𝒲 + ((𝒲' φ₀ - 𝒲 φ₀) / δ₁ φ₀) • δ₁ := by
  apply eq_of_eqOn_ker_of_apply h0
  · intro φ hφ
    rw [LinearMap.add_apply, LinearMap.smul_apply, hφ, smul_zero, add_zero]
    exact hker φ hφ
  · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
    ring

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. On the shift line a blind statement adds
nothing. A step lemma `H ∧ U` works on the line exactly when the supplement `U` alone carries the
conditional step there. The weakest supplement is the conditional step itself, whose content at
`ζ` is positivity at the larger window: case (i).
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem closing_A_used_content (δ₁ : V →ₗ[ℝ] ℝ) {H : (V →ₗ[ℝ] ℝ) → Prop} (hblind : CBlind δ₁ H)
    {𝒲 : V →ₗ[ℝ] ℝ} (hH : H 𝒲) (U P P' : (V →ₗ[ℝ] ℝ) → Prop) :
    (∀ c : ℝ, H (𝒲 + c • δ₁) → U (𝒲 + c • δ₁) → P (𝒲 + c • δ₁) → P' (𝒲 + c • δ₁)) ↔
      (∀ c : ℝ, U (𝒲 + c • δ₁) → P (𝒲 + c • δ₁) → P' (𝒲 + c • δ₁)) :=
  ⟨fun h c hU hP ↦ h c ((hblind 𝒲 c).mpr hH) hU hP, fun h c _ hU hP ↦ h c hU hP⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paper: Theorem 12.4.1.1, p. 514. Since `δ₁ (h ⋆ h̃) = ‖h‖²`, the conductor-shifted datum
`𝒲 + c δ₁` has window form `Q_X + c ‖·‖²` at every window at once.
Reconstruction: The term `φ(1) log(λλ')` of (12.4.1.3) is a multiple of `δ₁`. Calling the
shift a conductor shift is the project's name for it. -/
theorem windowForm_conductor (T : E → V) (δ₁ : V →ₗ[ℝ] ℝ) (hδ : ∀ h, δ₁ (T h) = ‖h‖ ^ 2)
    (𝒲 : V →ₗ[ℝ] ℝ) (c : ℝ) : windowForm T (𝒲 + c • δ₁) = shift (windowForm T 𝒲) c := by
  funext h
  simp [windowForm, shift, hδ]

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Closing (A).** No family of blind
statements, together with positivity at every window `Y ≤ X` (base included), carries the step
`X → X'` across a strict drop: `ζ` is `δ`-coercive at `X`, and a nonzero vector at `X'` has
Rayleigh quotient at most `m < δ`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem closing_A (T : E → V) (δ₁ : V →ₗ[ℝ] ℝ) (hδ : ∀ h, δ₁ (T h) = ‖h‖ ^ 2)
    {W : ℝ → Submodule ℝ E} (hW : Monotone W) {ι : Sort*}
    (H : ι → (V →ₗ[ℝ] ℝ) → Prop) (hblind : ∀ i, CBlind δ₁ (H i))
    {𝒲 : V →ₗ[ℝ] ℝ} (hH : ∀ i, H i 𝒲) {X X' δ m : ℝ}
    (hcoer : Coercive (windowForm T 𝒲) (W X) δ) {v' : E} (hv' : v' ∈ W X') (hv0 : v' ≠ 0)
    (hm : windowForm T 𝒲 v' ≤ m * ‖v'‖ ^ 2) (hgap : m < δ) :
    ¬ ∀ 𝒲' : V →ₗ[ℝ] ℝ, (∀ i, H i 𝒲') → (∀ Y ≤ X, WinPos (windowForm T 𝒲') (W Y)) →
        WinPos (windowForm T 𝒲') (W X') := by
  intro hstep
  obtain ⟨c, hX, hX'⟩ := exists_shift_step_failure hcoer hv' hv0 hm hgap
  have hform := windowForm_conductor T δ₁ hδ 𝒲 c
  have hH' : ∀ i, H i (𝒲 + c • δ₁) := fun i ↦ (hblind i 𝒲 c).mpr (hH i)
  have hall : ∀ Y ≤ X, WinPos (windowForm T (𝒲 + c • δ₁)) (W Y) := by
    rw [hform]
    exact (forall_le_winPos_iff hW X).mpr hX
  have h1 := hstep _ hH' hall
  rw [hform] at h1
  exact hX' h1

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Closing (A) with a base certificate.**
Read on the shift line, a certificate `Q_{X₀} ≥ m₀ ‖·‖²` at the base (Zhu, arXiv:2608.24827,
Thm 1.2) is one-sided in `c`. Let `ζ` be `δ₀`-coercive at the base. The certificate, any blind
statements and positivity at every `Y ≤ X` still carry no step to a window `X'` with a vector of
Rayleigh quotient `m ≤ δ₀ - m₀`, the certificate's slack.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem closing_A_certificate (T : E → V) (δ₁ : V →ₗ[ℝ] ℝ) (hδ : ∀ h, δ₁ (T h) = ‖h‖ ^ 2)
    {W : ℝ → Submodule ℝ E} (hW : Monotone W) {ι : Sort*}
    (H : ι → (V →ₗ[ℝ] ℝ) → Prop) (hblind : ∀ i, CBlind δ₁ (H i))
    {𝒲 : V →ₗ[ℝ] ℝ} (hH : ∀ i, H i 𝒲) {X₀ X X' δ₀ m₀ δ m : ℝ}
    (hbase : Coercive (windowForm T 𝒲) (W X₀) δ₀) (hcoer : Coercive (windowForm T 𝒲) (W X) δ)
    {v' : E} (hv' : v' ∈ W X') (hv0 : v' ≠ 0) (hm : windowForm T 𝒲 v' ≤ m * ‖v'‖ ^ 2)
    (hgap : m < δ) (hslack : m₀ + m ≤ δ₀) :
    ¬ ∀ 𝒲' : V →ₗ[ℝ] ℝ, (∀ i, H i 𝒲') → Coercive (windowForm T 𝒲') (W X₀) m₀ →
        (∀ Y ≤ X, WinPos (windowForm T 𝒲') (W Y)) → WinPos (windowForm T 𝒲') (W X') := by
  intro hstep
  have hform := windowForm_conductor T δ₁ hδ 𝒲 (-m)
  have hH' : ∀ i, H i (𝒲 + (-m) • δ₁) := fun i ↦ (hblind i 𝒲 (-m)).mpr (hH i)
  have hcert : Coercive (windowForm T (𝒲 + (-m) • δ₁)) (W X₀) m₀ := by
    rw [hform, coercive_shift_iff]
    exact hbase.anti (by linarith)
  have hposX : WinPos (windowForm T (𝒲 + (-m) • δ₁)) (W X) := by
    rw [hform]
    exact ⟨δ - m, by linarith, coercive_shift_iff.mpr (hcoer.anti (by linarith))⟩
  obtain ⟨ε, hε, hc⟩ := hstep _ hH' hcert ((forall_le_winPos_iff hW X).mpr hposX)
  have h1 := hc v' hv'
  rw [hform] at h1
  simp only [shift] at h1
  have hpos : 0 < ‖v'‖ ^ 2 := by positivity
  nlinarith [mul_pos hε hpos]

end Distributions

/-! ### The cited dichotomy, and the global form of (A) -/

/-- The classical dichotomy in usable form, with both halves as hypotheses: under RH the bottom
tends to `0` (Zhu, arXiv:2608.24827, Thm 1.3), and under ¬RH some window has negative bottom
(Weil 1952; Yoshida 1992, Prop. 1). Then for every `m > 0` the bottom is eventually below `m`. -/
theorem exists_eventually_lt {lam : ℝ → ℝ} (hanti : Antitone lam)
    (hRH : RiemannHypothesis → Tendsto lam atTop (𝓝 0))
    (hWeil : ¬ RiemannHypothesis → ∃ X, lam X < 0) (X₀ : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ X₁, X₀ < X₁ ∧ ∀ X', X₁ ≤ X' → lam X' < m := by
  by_cases h : RiemannHypothesis
  · have hev : ∀ᶠ Y in atTop, lam Y < m := (hRH h).eventually (gt_mem_nhds hm)
    obtain ⟨Y, hY⟩ := (hev.and (eventually_gt_atTop X₀)).exists
    exact ⟨Y, hY.2, fun X' hX' ↦ lt_of_le_of_lt (hanti hX') hY.1⟩
  · obtain ⟨Y, hY⟩ := hWeil h
    refine ⟨max Y (X₀ + 1), by have := le_max_right Y (X₀ + 1); linarith, fun X' hX' ↦ ?_⟩
    have h1 : lam X' ≤ lam Y := hanti (le_trans (le_max_left _ _) hX')
    linarith

/-- From the cited dichotomy alone: beyond every window with positive bottom there is a strict
drop of the bottom. -/
theorem exists_strict_drop {lam : ℝ → ℝ} (hanti : Antitone lam)
    (hRH : RiemannHypothesis → Tendsto lam atTop (𝓝 0))
    (hWeil : ¬ RiemannHypothesis → ∃ X, lam X < 0) {X : ℝ} (hX : 0 < lam X) :
    ∃ X', X < X' ∧ lam X' < lam X := by
  obtain ⟨X₁, hX₁, hlt⟩ := exists_eventually_lt hanti hRH hWeil X hX
  exact ⟨X₁, hX₁, hlt X₁ le_rfl⟩

/-- From the cited dichotomy alone: on any grid of positive step the bottom gets arbitrarily
small. -/
theorem grid_reaches {lam : ℝ → ℝ} (hanti : Antitone lam)
    (hRH : RiemannHypothesis → Tendsto lam atTop (𝓝 0))
    (hWeil : ¬ RiemannHypothesis → ∃ X, lam X < 0) {X₀ h : ℝ} (hh : 0 < h) :
    ∀ η > 0, ∃ n : ℕ, lam (X₀ + n * h) ≤ η := by
  intro η hη
  obtain ⟨X₁, -, hlt⟩ := exists_eventually_lt hanti hRH hWeil X₀ hη
  obtain ⟨n, hn⟩ := exists_nat_ge ((X₁ - X₀) / h)
  refine ⟨n, (hlt _ ?_).le⟩
  have := (div_le_iff₀ hh).mp hn
  linarith

section Global

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Closing (A), global form.** Let
`lam X` be the bottom of `ζ`'s window form at `X`, and take the cited dichotomy for it as
hypotheses. Then no family of blind statements carries the continuation from a window with
positive bottom to every larger window. No numerical input is used.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem no_blind_continuation (T : E → V) (δ₁ : V →ₗ[ℝ] ℝ) (hδ : ∀ h, δ₁ (T h) = ‖h‖ ^ 2)
    {W : ℝ → Submodule ℝ E} (hW : Monotone W) {ι : Sort*}
    (H : ι → (V →ₗ[ℝ] ℝ) → Prop) (hblind : ∀ i, CBlind δ₁ (H i))
    {𝒲 : V →ₗ[ℝ] ℝ} (hH : ∀ i, H i 𝒲) {lam : ℝ → ℝ}
    (hlam : ∀ X, IsGreatest {δ | Coercive (windowForm T 𝒲) (W X) δ} (lam X))
    (hRH : RiemannHypothesis → Tendsto lam atTop (𝓝 0))
    (hWeil : ¬ RiemannHypothesis → ∃ X, lam X < 0) {X₀ : ℝ} (h0 : 0 < lam X₀) :
    ¬ ∀ 𝒲' : V →ₗ[ℝ] ℝ, (∀ i, H i 𝒲') → WinPos (windowForm T 𝒲') (W X₀) →
        ∀ X', X₀ ≤ X' → WinPos (windowForm T 𝒲') (W X') := by
  intro hstep
  obtain ⟨X₁, hX₁, hdrop⟩ := exists_strict_drop (bottom_antitone hW hlam) hRH hWeil h0
  obtain ⟨m, hm1, hm0⟩ : ∃ m, lam X₁ < m ∧ m < lam X₀ :=
    ⟨(lam X₁ + lam X₀) / 2, by linarith, by linarith⟩
  obtain ⟨v', hv', hlt⟩ : ∃ v ∈ W X₁, windowForm T 𝒲 v < m * ‖v‖ ^ 2 := by
    by_contra hcon
    have hc : Coercive (windowForm T 𝒲) (W X₁) m := fun v hv ↦
      not_lt.mp fun h ↦ hcon ⟨v, hv, h⟩
    linarith [(hlam X₁).2 hc]
  have hcoer : Coercive (windowForm T 𝒲) (W X₀) (lam X₀) := (hlam X₀).1
  have hv0 : v' ≠ 0 := by
    rintro rfl
    have h1 := hcoer 0 (W X₀).zero_mem
    have h2 : ‖(0 : E)‖ ^ 2 = 0 := by simp
    rw [h2, mul_zero] at h1 hlt
    linarith
  refine closing_A T δ₁ hδ hW H hblind hH hcoer hv' hv0 hlt.le hm0 fun 𝒲' hH' hall ↦ ?_
  exact hstep 𝒲' hH' (hall X₀ le_rfl) X₁ hX₁.le

end Global

/-! ### Resolution of the conductor -/

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Resolution.** Read a statement on the
shift line as `H c`, "it holds for `ζ_c`", where `ζ_c` has bottom `lam X + c` at window `X`.
If it cannot exclude any shift of size at most `η` (a certified error `η`), and it carries the
step across a strict drop from a positive window, then `η < λ₁(X')`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2), with `winPos_shift_iff_of_isGreatest`. -/
theorem resolution_lt_fixed {lam : ℝ → ℝ} {X X' η : ℝ} {H : ℝ → Prop}
    (hX : 0 < lam X) (hdrop : lam X' < lam X) (hη : 0 ≤ η) (hH : ∀ c, |c| ≤ η → H c)
    (hstep : ∀ c, H c → 0 < lam X + c → 0 < lam X' + c) : η < lam X' := by
  by_contra hle
  have hle' : lam X' ≤ η := not_lt.mp hle
  by_cases hpos : 0 ≤ lam X'
  · have h := hstep (-lam X') (hH _ (by rw [abs_neg, abs_of_nonneg hpos]; exact hle'))
      (by linarith)
    linarith
  · have h := hstep 0 (hH 0 (by rw [abs_zero]; exact hη)) (by linarith)
    linarith [not_le.mp hpos]

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. A continuation along the grid
`X₀ + n h` carried by one statement that tolerates every shift of size at most `η` is impossible
once the bottom falls to `η` on the grid.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem exact_conductor_fixed {lam : ℝ → ℝ} {X₀ h η : ℝ} {H : ℝ → Prop}
    (hη : 0 ≤ η) (hbase : η < lam X₀) (hreach : ∃ n : ℕ, lam (X₀ + n * h) ≤ η)
    (hH : ∀ c, |c| ≤ η → H c)
    (hstep : ∀ n : ℕ, ∀ c, H c → 0 < lam (X₀ + n * h) + c →
      0 < lam (X₀ + (n + 1 : ℕ) * h) + c) :
    False := by
  classical
  let n := Nat.find hreach
  have hn : lam (X₀ + n * h) ≤ η := Nat.find_spec hreach
  have hn0 : n ≠ 0 := by
    intro h0
    have : lam (X₀ + (0 : ℕ) * h) ≤ η := by
      have := hn; rw [show n = 0 from h0] at this; exact this
    simp at this
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : η < lam (X₀ + m * h) := by
    have := Nat.find_min hreach (show m < n by omega)
    exact not_le.mp this
  have h2 : lam (X₀ + (m + 1 : ℕ) * h) ≤ η := by
    have hn' := hn
    rw [show n = m + 1 from hm] at hn'
    exact hn'
  have hdrop : lam (X₀ + (m + 1 : ℕ) * h) < lam (X₀ + m * h) := by linarith
  have hpos : 0 < lam (X₀ + m * h) := by linarith
  have := resolution_lt_fixed hpos hdrop hη hH (hstep m)
  linarith

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. If the bottom gets arbitrarily small on
the grid, a statement carrying the whole grid continuation from a positive base excludes
conductor shifts of every positive size.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem exact_conductor_limit {lam : ℝ → ℝ} {X₀ h : ℝ} {H : ℝ → Prop}
    (h0 : 0 < lam X₀) (hinf : ∀ η > 0, ∃ n : ℕ, lam (X₀ + n * h) ≤ η)
    (hstep : ∀ n : ℕ, ∀ c, H c → 0 < lam (X₀ + n * h) + c →
      0 < lam (X₀ + (n + 1 : ℕ) * h) + c) :
    ∀ η > 0, ∃ c, |c| ≤ η ∧ ¬ H c := by
  intro η hη
  by_contra hcon
  have hall : ∀ c, |c| ≤ η → H c := fun c hc ↦ by_contra fun hn ↦ hcon ⟨c, hc, hn⟩
  have hη' : 0 < min η (lam X₀ / 2) := lt_min hη (by linarith)
  obtain ⟨n, hn⟩ := hinf _ hη'
  exact exact_conductor_fixed hη'.le (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    ⟨n, hn⟩ (fun c hc ↦ hall c (le_trans hc (min_le_left _ _))) hstep

section Global

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Exact conductor.** Let `lam X` be the
bottom of `ζ`'s window form at `X`, and take the cited dichotomy for it as hypotheses. A statement
`H` that carries every step of a grid continuation from a window with positive bottom fails for
some conductor shift `𝒲 + c δ₁` of every positive size `|c| ≤ η`: it fixes the conductor exactly.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem exact_conductor_global (T : E → V) (δ₁ : V →ₗ[ℝ] ℝ) (hδ : ∀ h, δ₁ (T h) = ‖h‖ ^ 2)
    {W : ℝ → Submodule ℝ E} (hW : Monotone W) (H : (V →ₗ[ℝ] ℝ) → Prop)
    {𝒲 : V →ₗ[ℝ] ℝ} {lam : ℝ → ℝ}
    (hlam : ∀ X, IsGreatest {δ | Coercive (windowForm T 𝒲) (W X) δ} (lam X))
    (hRH : RiemannHypothesis → Tendsto lam atTop (𝓝 0))
    (hWeil : ¬ RiemannHypothesis → ∃ X, lam X < 0) {X₀ h : ℝ} (hh : 0 < h) (h0 : 0 < lam X₀)
    (hstep : ∀ n : ℕ, ∀ 𝒲' : V →ₗ[ℝ] ℝ, H 𝒲' → WinPos (windowForm T 𝒲') (W (X₀ + n * h)) →
      WinPos (windowForm T 𝒲') (W (X₀ + (n + 1 : ℕ) * h))) :
    ∀ η > (0 : ℝ), ∃ c : ℝ, |c| ≤ η ∧ ¬ H (𝒲 + c • δ₁) := by
  have hbridge : ∀ X c, WinPos (windowForm T (𝒲 + c • δ₁)) (W X) ↔ 0 < lam X + c := by
    intro X c
    rw [windowForm_conductor T δ₁ hδ]
    exact winPos_shift_iff_of_isGreatest (hlam X) c
  exact exact_conductor_limit (H := fun c ↦ H (𝒲 + c • δ₁)) h0
    (grid_reaches (bottom_antitone hW hlam) hRH hWeil hh)
    fun n c hc hpos ↦ (hbridge _ c).mp (hstep n _ hc ((hbridge _ c).mpr hpos))

end Global

/-! ## 4. Closing (B): c-sensitive statements -/

section ClosingB

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Closing (B), one window.** Let `v` be
a perturbation that vanishes on the window `X` (`v (h ⋆ h̃) = 0` there) and sees some `ψ` on the
window `X'`. A statement that cannot see `v` at any size carries no step `X → X'`, even with
positivity at every `Y ≤ X`. Such statements read `𝒲` only on lags below the new shell:
statements about windows below `X'`, identities at tests supported on those lags, and any
conjunction of these.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem closing_B_window (T : E → V) {W : ℝ → Submodule ℝ E} (hW : Monotone W) {X X' : ℝ}
    (v : V →ₗ[ℝ] ℝ) (hvX : ∀ h ∈ W X, v (T h) = 0) {ψ : E} (hψ : ψ ∈ W X') (hψ0 : ψ ≠ 0)
    (hvψ : v (T ψ) ≠ 0) (H : (V →ₗ[ℝ] ℝ) → Prop)
    (hH : ∀ (𝒲 : V →ₗ[ℝ] ℝ) (t : ℝ), H (𝒲 + t • v) ↔ H 𝒲)
    {𝒲 : V →ₗ[ℝ] ℝ} (hH𝒲 : H 𝒲) (hpos : WinPos (windowForm T 𝒲) (W X)) :
    ¬ ∀ 𝒲' : V →ₗ[ℝ] ℝ, H 𝒲' → (∀ Y ≤ X, WinPos (windowForm T 𝒲') (W Y)) →
        WinPos (windowForm T 𝒲') (W X') := by
  intro hstep
  set t : ℝ := -(𝒲 (T ψ)) / v (T ψ) with ht
  have hH' : H (𝒲 + t • v) := (hH 𝒲 t).mpr hH𝒲
  have hposX : WinPos (windowForm T (𝒲 + t • v)) (W X) := by
    obtain ⟨δ, hδ, hc⟩ := hpos
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    rw [windowForm_add_smul]
    have h0 : windowForm T v h = 0 := hvX h hh
    rw [h0, mul_zero, add_zero]
    exact hc h hh
  obtain ⟨ε, hε, hc⟩ := hstep _ hH' ((forall_le_winPos_iff hW X).mpr hposX)
  have h1 := hc ψ hψ
  have hzero : windowForm T (𝒲 + t • v) ψ = 0 := by
    rw [windowForm_add_smul]
    simp only [windowForm]
    rw [ht, div_mul_cancel₀ _ hvψ]
    ring
  rw [hzero] at h1
  have hp : 0 < ‖ψ‖ ^ 2 := by positivity
  nlinarith [mul_pos hε hp]

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. Given positivity of `ζ` at `X`, the step
carried by a statement `J` that fixes the bottom at `X'` is equivalent to positivity of `ζ` at
`X'`: nothing is used from window `X`, case (i).
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem pinning_exact_iff {D : Type*} {ζ : D} {J : D → Prop} {lam : D → ℝ → ℝ} {X X' : ℝ}
    (hJζ : J ζ) (hpin : ∀ d, J d → lam d X' = lam ζ X') (hbase : 0 < lam ζ X) :
    (∀ d, J d → 0 < lam d X → 0 < lam d X') ↔ 0 < lam ζ X' := by
  constructor
  · intro hstep; exact hstep ζ hJζ hbase
  · intro h d hd _; rw [hpin d hd]; exact h

/-- Identities that cover `ker δ₁` and one test with `φ(1) ≠ 0` pin `𝒲`. -/
theorem agreeOn_pinned {δ₁ : V →ₗ[ℝ] ℝ} {𝒯 : Set V} (hker : ∀ φ, δ₁ φ = 0 → φ ∈ 𝒯) {φ₀ : V}
    (hφ₀ : φ₀ ∈ 𝒯) (h0 : δ₁ φ₀ ≠ 0) {𝒲 𝒲' : V →ₗ[ℝ] ℝ} : AgreeOn 𝒯 𝒲 𝒲' ↔ 𝒲' = 𝒲 := by
  constructor
  · intro h
    exact eq_of_eqOn_ker_of_apply h0 (fun φ hφ ↦ h φ (hker φ hφ)) (h φ₀ hφ₀)
  · rintro rfl φ _
    rfl

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Closing (B), pinned.** For identities
that pin `𝒲`, a step `P → P'` holds on their model class exactly when `P'` holds for `ζ`. With
`P` positivity at `X` and `P'` positivity at `X'`, its content is positivity of `ζ` at `X'`,
case (i).
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem closing_B_pinned {δ₁ : V →ₗ[ℝ] ℝ} {𝒯 : Set V} (hker : ∀ φ, δ₁ φ = 0 → φ ∈ 𝒯)
    {φ₀ : V} (hφ₀ : φ₀ ∈ 𝒯) (h0 : δ₁ φ₀ ≠ 0) {𝒲 : V →ₗ[ℝ] ℝ} (P P' : (V →ₗ[ℝ] ℝ) → Prop)
    (hP : P 𝒲) : (∀ 𝒲', AgreeOn 𝒯 𝒲 𝒲' → P 𝒲' → P' 𝒲') ↔ P' 𝒲 := by
  constructor
  · intro h
    exact h 𝒲 (fun _ _ ↦ rfl) hP
  · intro h 𝒲' hA _
    rw [(agreeOn_pinned hker hφ₀ h0).mp hA]
    exact h

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Signed residue.** Let `u` vanish on
the test set `𝒯`, be `≥ 0` on the window `X` and negative at one vector of the window `X'`.
Then the identities on `𝒯` carry no step `X → X'`, even with positivity at every `Y ≤ X`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem closing_signed (T : E → V) {W : ℝ → Submodule ℝ E} (hW : Monotone W) {X X' : ℝ}
    {𝒯 : Set V} (u : V →ₗ[ℝ] ℝ) (hu𝒯 : ∀ φ ∈ 𝒯, u φ = 0)
    (huX : ∀ h ∈ W X, 0 ≤ u (T h)) {ψ : E} (hψ : ψ ∈ W X') (huψ : u (T ψ) < 0)
    {𝒲 : V →ₗ[ℝ] ℝ} (hpos : WinPos (windowForm T 𝒲) (W X)) :
    ¬ ∀ 𝒲' : V →ₗ[ℝ] ℝ, AgreeOn 𝒯 𝒲 𝒲' → (∀ Y ≤ X, WinPos (windowForm T 𝒲') (W Y)) →
        WinPos (windowForm T 𝒲') (W X') := by
  intro hstep
  set s : ℝ := (|𝒲 (T ψ)| + 1) / (-u (T ψ)) with hs
  have hs0 : 0 ≤ s := div_nonneg (by positivity) (by linarith)
  have hA : AgreeOn 𝒯 𝒲 (𝒲 + s • u) := by
    intro φ hφ
    simp [hu𝒯 φ hφ]
  have hX : ∀ Y ≤ X, WinPos (windowForm T (𝒲 + s • u)) (W Y) := by
    intro Y hY
    obtain ⟨δ, hδ, hc⟩ := hpos
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    have hhX : h ∈ W X := hW hY hh
    have h1 := hc h hhX
    have h2 := huX h hhX
    simp only [windowForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 ⊢
    nlinarith [mul_nonneg hs0 h2]
  obtain ⟨ε, hε, hc⟩ := hstep _ hA hX
  have h1 := hc ψ hψ
  simp only [windowForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  have hsu : s * u (T ψ) = -(|𝒲 (T ψ)| + 1) := by
    rw [hs, div_mul_eq_mul_div, div_eq_iff (by linarith)]
    ring
  have hle : 𝒲 (T ψ) ≤ |𝒲 (T ψ)| := le_abs_self _
  have hn : 0 ≤ ε * ‖ψ‖ ^ 2 := by positivity
  linarith

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Residue threshold.** Let `u` vanish
on the test set `𝒯` and be bounded on the window `X`, `|u(h ⋆ h̃)| ≤ C ‖h‖²`, and let `ζ` be
`δ`-coercive at `X`. If one vector `ψ` of the window `X'` has `C Q_{X'}(ψ) < δ |u(ψ ⋆ ψ̃)|`,
the identities on `𝒯` carry no step `X → X'`, even with positivity at every `Y ≤ X`. With `ψ`
a near-ground state at `X'`, the identities must fix `𝒲` on that direction to relative accuracy
`λ₁(X')/λ₁(X)`. The case `u = δ₁`, `C = 1` is `closing_A`, and the case `C = 0` is
`closing_B_window`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem residue_threshold (T : E → V) {W : ℝ → Submodule ℝ E} (hW : Monotone W) {X X' : ℝ}
    {𝒯 : Set V} (u : V →ₗ[ℝ] ℝ) (hu𝒯 : ∀ φ ∈ 𝒯, u φ = 0)
    {C δ : ℝ} (hC0 : 0 ≤ C) (hC : ∀ h ∈ W X, |u (T h)| ≤ C * ‖h‖ ^ 2)
    {𝒲 : V →ₗ[ℝ] ℝ} (hδ : 0 < δ) (hcoer : Coercive (windowForm T 𝒲) (W X) δ)
    {ψ : E} (hψ : ψ ∈ W X') (hψ0 : ψ ≠ 0) (hthr : C * 𝒲 (T ψ) < δ * |u (T ψ)|) :
    ¬ ∀ 𝒲' : V →ₗ[ℝ] ℝ, AgreeOn 𝒯 𝒲 𝒲' → (∀ Y ≤ X, WinPos (windowForm T 𝒲') (W Y)) →
        WinPos (windowForm T 𝒲') (W X') := by
  intro hstep
  have hp : 0 < ‖ψ‖ ^ 2 := by positivity
  by_cases hneg : 𝒲 (T ψ) ≤ 0
  · -- `ζ` itself is not positive at `X'`
    obtain ⟨ε, hε, hc⟩ :=
      hstep 𝒲 (fun _ _ ↦ rfl) ((forall_le_winPos_iff hW X).mpr ⟨δ, hδ, hcoer⟩)
    have h1 := hc ψ hψ
    simp only [windowForm] at h1
    have := mul_pos hε hp
    linarith
  · have hpos : 0 < 𝒲 (T ψ) := not_le.mp hneg
    have hu0 : u (T ψ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero, mul_zero] at hthr
      have := mul_nonneg hC0 hpos.le
      linarith
    set t : ℝ := -(𝒲 (T ψ)) / u (T ψ) with ht
    have htu : t * u (T ψ) = -(𝒲 (T ψ)) := by rw [ht, div_mul_cancel₀ _ hu0]
    have habs : |t| * |u (T ψ)| = 𝒲 (T ψ) := by
      rw [← abs_mul, htu, abs_neg, abs_of_pos hpos]
    have htC : |t| * C < δ := by
      have hupos : 0 < |u (T ψ)| := abs_pos.mpr hu0
      have h3 : |t| * C * |u (T ψ)| < δ * |u (T ψ)| := by
        calc |t| * C * |u (T ψ)| = C * (|t| * |u (T ψ)|) := by ring
          _ = C * 𝒲 (T ψ) := by rw [habs]
          _ < δ * |u (T ψ)| := hthr
      nlinarith
    have hA : AgreeOn 𝒯 𝒲 (𝒲 + t • u) := by
      intro φ hφ
      simp [hu𝒯 φ hφ]
    have hposX : WinPos (windowForm T (𝒲 + t • u)) (W X) := by
      refine ⟨δ - |t| * C, by linarith, fun h hh ↦ ?_⟩
      rw [windowForm_add_smul]
      have h1 := hcoer h hh
      have h4 : |t * u (T h)| ≤ |t| * (C * ‖h‖ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC h hh) (abs_nonneg t)
      have h5 := neg_abs_le (t * u (T h))
      have e : (δ - |t| * C) * ‖h‖ ^ 2 = δ * ‖h‖ ^ 2 - |t| * (C * ‖h‖ ^ 2) := by ring
      simp only [windowForm] at h1 ⊢
      rw [e]
      linarith
    obtain ⟨ε, hε, hc⟩ := hstep _ hA ((forall_le_winPos_iff hW X).mpr hposX)
    have h1 := hc ψ hψ
    rw [windowForm_add_smul] at h1
    simp only [windowForm] at h1
    rw [htu] at h1
    have := mul_pos hε hp
    linarith

end ClosingB

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **Closing (B), finite cutoff,
case (ii).** Take the cited dichotomy as hypotheses. RH gives `λ₁ → 0` (Zhu,
arXiv:2608.24827, Thm 1.3), and ¬RH gives some `λ₁ < 0` (Weil 1952, Yoshida 1992, Prop. 1). A
statement with certified error `η > 0`, which cannot exclude any shift of size at most `η`,
carries no step from a positive base to any window beyond some `X₁`.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2), with `winPos_shift_iff_of_isGreatest`. -/
theorem closing_B_cutoff_fixed {lam : ℝ → ℝ} (hanti : Antitone lam)
    (hRH : RiemannHypothesis → Tendsto lam atTop (𝓝 0))
    (hWeil : ¬ RiemannHypothesis → ∃ X, lam X < 0) {X₀ η : ℝ} (h0 : 0 < lam X₀) (hη : 0 < η)
    {H : ℝ → Prop} (hH : ∀ c, |c| ≤ η → H c) :
    ∃ X₁, X₀ < X₁ ∧ ∀ X', X₁ ≤ X' → ¬ ∀ c, H c → 0 < lam X₀ + c → 0 < lam X' + c := by
  obtain ⟨X₁, hX₁, hlt⟩ := exists_eventually_lt hanti hRH hWeil X₀ (lt_min hη h0)
  refine ⟨X₁, hX₁, fun X' hX' hstep ↦ ?_⟩
  have h1 := hlt X' hX'
  have hdrop : lam X' < lam X₀ := lt_of_lt_of_le h1 (min_le_right _ _)
  have h2 := resolution_lt_fixed h0 hdrop hη.le hH hstep
  have h3 : lam X' < η := lt_of_lt_of_le h1 (min_le_left _ _)
  linarith

/-! ## 5. Closing (C): the continuation in the spectral variable, and the limitation -/

/-- Paper: §1.4.5, pp. 29–30. All nontrivial zeros of `ζ` lie in the open strip
`|Re s - ½| < a`. This is the analogue for `ζ` of the right side of
`RiemannMasullo.introTrace_exterior_cancellation_iff_all_zeros_in_window` (Chapter 1, §4). -/
def ZerosInStrip (a : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → |s.re - 1 / 2| < a

/-- Paper: §1.4.5, pp. 29–30, and Theorem 12.5.1.1, pp. 519–520. **Closing (C).** "Since `a > 0`
is arbitrary": zero-free strips of every width are Mathlib's `RiemannHypothesis`. The content
of the continuation in the spectral variable is a classical zero statement, case (iii).
Reconstruction: The manuscript argues for every strip width at once. That the content is RH
itself is the reading (R2) of the passage. -/
theorem forall_zerosInStrip_iff : (∀ a > 0, ZerosInStrip a) ↔ RiemannHypothesis := by
  constructor
  · intro h s hs ht h1
    by_contra hne
    have hpos : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact lt_irrefl _ (h _ hpos s hs ht h1)
  · intro hRH a ha s hs ht h1
    rw [hRH s hs ht h1, sub_self, abs_zero]
    exact ha

/-- Paper: §12.3 and Theorem 12.5.1.1, pp. 514, 519–520. **The limitation.** Suppose the
identities `I` pin the datum (`I d ↔ d = ζ`, rigidity, Hamburger 1921, a hypothesis) and
positivity `P` of `ζ` is RH (Weil 1952, a hypothesis). Then a datum satisfying every identity
and failing positivity exists exactly when RH fails. So the closing is per mechanism.
Reconstruction: An abstract core of the project's analysis of the p. 520 step. The
instantiation is by the readings (R1) and (R2). -/
theorem semantic_obstruction_iff {D : Type*} (I P : D → Prop) (ζ : D)
    (hrigid : ∀ d, I d ↔ d = ζ) (hweil : P ζ ↔ RiemannHypothesis) :
    (∃ d, I d ∧ ¬ P d) ↔ ¬ RiemannHypothesis := by
  rw [← hweil]
  constructor
  · rintro ⟨d, hd, hP⟩
    rwa [(hrigid d).mp hd] at hP
  · exact fun h ↦ ⟨ζ, (hrigid ζ).mpr rfl, h⟩

end RiemannMasullo.WindowClosing
