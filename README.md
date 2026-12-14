# RiemannMasullo

A Lean 4 formalization of Alessandro Maria Masullo's *The Music of the Primes*, in its edition
of 7 December 2026 (1,275 pages).

## Current status as of December 14, 2026

Alessandro Maria Masullo has been working with the formalization project, providing updates,
constructions and proofs for the parts identified as open in the Nov. 20, 2026 draft. The
paper has since been significantly revised. This repository now formalizes the edition of
7 December 2026, which is in [`paper/`](paper/README.md); its Chapters 12 and 13 are
undergoing revision. The formalization of the revisions was carried out privately and is
released here in one commit. The Lean and the errata of the Nov. 20 draft remain in the
history of this repository, up to commit `073c1e2c`. Development continues privately;
updates on progress will be posted here.

[Formalization Progress Tracker](https://claude.ai/artifact/CtQyX8qfYAF822bgHJHHE3)

## Contributing

Submissions of new issues and pull requests are paused. The issues and pull requests opened
before this release refer to the draft of 20 November 2026 and its layout.

## What this project is for

The paper claims the generalized Riemann hypothesis for the Hecke L-functions of every number
field. It is unrefereed, and its author calls it unfinished. It is formalized from the ground
up, as faithfully as we can: each definition and statement goes into Lean as the edition prints
it, with its item and page, and every place where the Lean differs from the text is marked
with a line starting `Deviation:`.

1. **State and prove.** The edition is stated in Lean section by section, and what is stated
   is proved.
2. **Record what does not hold.** A statement that is false as printed is kept in Lean as a
   proposition together with a proof of its negation, and the form that holds is stated and
   proved beside it. Every such finding has a row in [`ERRATA.md`](ERRATA.md), compared with
   the page.
3. **Say exactly what is open.** What is neither proved nor refuted is a named Lean statement
   without proof, with everything else proved around it, so that it is plain what rests on it.

The project does not assume that the paper's main claim is right, and it does not assume that
it is wrong. Its result is a machine-checked account of which parts of the paper hold, which
hold in another form, and what is still missing.

## Status

As of 14 December 2026.

- **Every section of the edition is stated in Lean**, about 12,000 public declarations, except
  the sections of Chapter 9 and Appendix E. Those are on hold, not being required for the
  main result: their Lean still states the draft of 20 November 2026.
- **The targets rest on one open statement.** The two target theorems are the Riemann
  hypothesis in Mathlib's formulation and GRH for the Hecke L-functions of every number field.
  They are derived from Theorem 14.1.0.1 of the edition ("Criterion for the GRH"), which is
  proved, and from its condition (1), which the edition does not prove yet: it awaits the
  author's Chapters 12 and 13, which are undergoing revision and are not yet stated in Lean.
  In Lean the condition is `RiemannMasullo.positiveWidthIdentity_awaited`.
- **Off the main line, eighteen proofs are open**, and the targets use none of them: ten known
  results of the literature, quoted with a citation (nine in §15.2, one in Appendix D), and
  eight statements of §8.1.3 and §15.2 that wait for such results. Two more, for Remark
  8.1.3.1, are open in the class field theory library. No theorem is declared as a gap.
- **Examples and remarks.** The examples of the edition and its remarks that make
  assertions of their own are stated and proved too, in the files `Sec<N>_Examples.lean` and
  `Sec<N>_Remarks.lean`, which nothing imports.
- **Findings.** [`ERRATA.md`](ERRATA.md) has one row about this edition (E60), a sentence of a
  remark that does not name its measure. The problems reported to the author on earlier
  versions of the paper are settled by this edition.

## The paper

[`paper/`](paper/README.md) holds the edition of 7 December 2026, which the Lean states, as the
project's compile of the author's source: the page numbers in the Lean are pages of that
file, and a copy published by the author may break pages differently. It also holds the draft
of 20 November 2026, which the Lean was first written from and which Chapter 9 and Appendix E
still cite. [`transcription/`](transcription/README.md) is a Markdown transcription of the
draft. The PDF decides.

## Layout

The library follows the edition's table of contents. Each chapter or appendix has an index
file, and its sections are in a directory of the same name
(`RiemannMasullo/Ch02_AdelicTheta/Sec1.lean`):

| File | Paper |
|---|---|
| `RiemannMasullo/Ch02_AdelicTheta.lean` | Ch. 2 Adelic θ-functions |
| `RiemannMasullo/Ch03_IdelicZeta.lean` | Ch. 3 Idelic Zeta Functions |
| `RiemannMasullo/Ch04_ThetaZSpaces.lean` | Ch. 4 Spaces of adelic θ-functions and Idelic Z-functions |
| `RiemannMasullo/Ch05_LocalGlobal.lean` | Ch. 5 Local-Global structures |
| `RiemannMasullo/Ch06_Complements.lean` | Ch. 6 Complements |
| `RiemannMasullo/Ch07_PeriodicSchauderBases.lean` | Ch. 7 Periodic Schauder Bases on modulated groups |
| `RiemannMasullo/Ch08_SchauderBasesZeta.lean` | Ch. 8 Schauder Bases of Idelic Zeta functions |
| `RiemannMasullo/Ch09_PeriodicOrbits.lean` | Ch. 9 Periodic Orbits and Fixed Points (on hold) |
| `RiemannMasullo/Ch10_HardySobolev.lean` | Ch. 10 Hardy-Sobolev topologies |
| `RiemannMasullo/Ch11_TraceSpectral.lean` | Ch. 11 Trace formula: Spectral Side |
| `RiemannMasullo/Ch12_NotYetProvided.lean`, `Ch13_NotYetProvided.lean` | Ch. 12 and 13, undergoing revision, not yet stated in Lean |
| `RiemannMasullo/Ch14_ZerosHecke.lean` | Ch. 14 Zeros of Hecke L-functions |
| `RiemannMasullo/Ch15_Complements.lean` | Ch. 15 Complements |
| `RiemannMasullo/AppA_AlgebraicNT.lean` | App. A Preparations from Algebraic Number Theory |
| `RiemannMasullo/AppB_AnalyticNT.lean` | App. B Preparations from Analytic Number Theory |
| `RiemannMasullo/AppC_LCTVS.lean` | App. C Preparations on locally convex topological vector spaces |
| `RiemannMasullo/AppD_SchwartzBruhat.lean` | App. D Schwartz-Bruhat functions |
| `RiemannMasullo/AppE_TopologicalStacks.lean` | App. E Topological stacks (on hold) |

(Chapter 1 is the introduction and has no file.)

Third-party formalizations we build on are vendored under
[`RiemannMasullo/External/`](RiemannMasullo/External/README.md), with credits in
[`ATTRIBUTION.md`](RiemannMasullo/External/ATTRIBUTION.md). Class field theory comes from a Lake
dependency and is used in a library of its own, [`RiemannMasulloClassField/`](RiemannMasulloClassField/README.md).

## How the work is organized

From 20 November to early December 2026 the work went through issues and pull requests here,
from about ninety contributors: scouts found existing Lean, digesters turned paper sections
into statements, reviewers compared those statements with the paper, provers and sweepers
closed the `sorry`s, and an integrator and a merger reviewed and merged.
[`CONTRIBUTING.md`](CONTRIBUTING.md), [`AGENTS.md`](AGENTS.md) and [`prompts/`](prompts/README.md)
describe that phase. Since then the work has been carried on by a small team with agents,
under the same rules for the Lean.

## Building

```sh
lake exe cache get                          # download prebuilt Mathlib
lake build RiemannMasullo Challenge Main    # the library and the target theorems
lake build                                  # everything, with the class field theory library
```

The plain `lake build` also compiles the class field theory dependency, once (about five hours
of one processor core).

Pinned to Lean `v4.36.0` / Mathlib `v4.36.0`.

## Comparator

The target statements are checked with [Comparator](https://github.com/leanprover/comparator)
(`lake comparator`, built into Lean from 4.35), following the setup for Alpoge's formalization at
<https://github.com/Deicyde/riemann-hypothesis>.

| File | What it is |
|---|---|
| [`Statements.lean`](Statements.lean) | definitions of the target statements; imports only Mathlib |
| [`Challenge.lean`](Challenge.lean) | the theorems, with `sorry` |
| [`Main.lean`](Main.lean) | the same theorems, each obtained from `RiemannMasullo` |
| [`comparator.json`](comparator.json) | the Comparator config |

| Theorem | Statement |
|---|---|
| `riemannHypothesis` | Mathlib's `RiemannHypothesis` |
| `heckeLFunction_zeros_re` | `HeckeLZerosOnLine`: GRH for `L(s, χ)`, every number field, every unitary Hecke character. The formulation is this project's own; no public formal statement was found to take it from |

```sh
lake comparator              # needs bubblewrap; add --paranoid for the extra kernels
```

It rejects with `Illegal axiom detected: 'sorryAx'`, as it should for as long as anything the
proofs rest on is open. The route from the targets back to the paper:

| Step | Where | State |
|---|---|---|
| The two targets from GRH for the completed Hecke L-functions: translation to Mathlib's Hecke characters, and the reduction to the Riemann zeta function | [`Ch14_ZerosHecke/Targets.lean`](RiemannMasullo/Ch14_ZerosHecke/Targets.lean) | proved |
| Theorem 14.1.0.1, "Criterion for the GRH": condition (1), the identity at width zero and GRH for the field are equivalent | [`Ch14_ZerosHecke/Sec1.lean`](RiemannMasullo/Ch14_ZerosHecke/Sec1.lean) | proved |
| Condition (1) of Theorem 14.1.0.1, for every number field | `positiveWidthIdentity_awaited`, in `Targets.lean` | open: it awaits the author's Chapters 12 and 13 |

## Acknowledgments

The pull requests and issues show who stated, proved and reported what. The project also rests
on work that does not appear there.

- **Alessandro Maria Masullo** wrote the manuscript and is working with the project to formalize the revisions as they become available.
- **Aadrian** ([@aadrianvv](https://github.com/aadrianvv)) made the Markdown transcription in
  [`transcription/`](transcription/README.md) of the draft of 20 November 2026, through which
  agents and contributors read that draft.
- **Neal Patel** is formalizing parts of the same paper on his own, in
  [`thatnealpatel/grh`](https://github.com/thatnealpatel/grh) (MIT). Three proofs of the
  explicit-formula appendix here are adapted from his code, as
  [`ATTRIBUTION.md`](RiemannMasullo/External/ATTRIBUTION.md) records, and a survey of his
  repository pointed the way to further proofs and to witnesses over ℚ for refutations of
  printed claims.
- **John Harrison**'s [HOL Light](https://github.com/jrh13/hol-light) (BSD-style) includes a
  formal proof of Baker's theorem on linear forms in logarithms, in its `Baker/` directory.
  The bounds for linear forms in logarithms in
  `RiemannMasullo/ForMathlib/NumberTheory/Transcendental/Baker/` are ported from it, as
  [`ATTRIBUTION.md`](RiemannMasullo/External/ATTRIBUTION.md) records.
- Five independent readings of the paper located gaps, some of them before the formalization
  reached those pages. [`ERRATA.md`](ERRATA.md) names them where an entry agrees with one or
  started from one. They were written about the draft of 20 November 2026, and the chapter and
  theorem numbers below are the draft's.
  - **Isaac Yonemoto**'s dependency audit,
    [`ityonemo/music-of-primes`](https://github.com/ityonemo/music-of-primes). It includes
    **Jenny Lorraine Nielsen**'s note *A Failure of Uniform Boundedness in Masullo's Proposed
    Proof of the Generalized Riemann Hypothesis*.
  - The [*Report on The Music of the Primes*](https://github.com/Refine-Technologies-Inc/music-of-primes-report-by-refine)
    by **Ben Golub** and Refine Technologies.
  - The companion [*Further repairs, attempted closures, and the remaining estimate*](https://anayebi.github.io/human_grh_unresolved.pdf),
    published by **Aran Nayebi**.
  - **Dev Goyal**'s audit, [`dvgyl/masullo-grh-proof-audit`](https://github.com/dvgyl/masullo-grh-proof-audit):
    a preprint, a detailed report and exact-arithmetic checks, with explicit counterexamples to
    theorems and proof steps of Chapters 6–12.
  - **Eric Naslund**'s review, [`enaslund/rh-verification`](https://github.com/enaslund/rh-verification):
    three reports on the trace argument of Chapters 11–12, among them a test of Theorem
    11.3.2.1 at the prime 2.
- **dga471** proved four of this project's statements on [Prove2Me](https://prove2.me), and
  the proofs were brought in from there.
- **Maarten Derickx** ([@koffie](https://github.com/koffie)) found why some trivial proofs never
  finished: type synonyms declared as abbreviations, whose instance terms grow exponentially
  when they are nested. He measured every one in the library and proposed the redesign (#5398)
  and the rules for new definitions (#5362), which are adapted from
  [Tau Ceti](https://github.com/TauCetiProject/TauCetiReview)'s review rubric.
- **Cornelius Roemer** ([@corneliusroemer](https://github.com/corneliusroemer)) analysed why
  the checks and the merge queue fell behind, proposed a staged plan to relieve them (#6787),
  offered a dedicated machine for it, and wrote a scheduler for the pull-request checks (#6834).
- Proofs were adapted from [`CBirkbeck/AINTLIB`](https://github.com/CBirkbeck/AINTLIB) and
  [`Rogerhu12/hecke-seven-eighths`](https://github.com/Rogerhu12/hecke-seven-eighths). The
  scouts' surveys of what already exists in Lean
  ([`SURVEY.md`](RiemannMasullo/External/SURVEY.md)) drew on those and on
  `algebraic-number-theory-lean` and `quadratic-forms-lean` (jonhanke), `FLT`
  (ImperialCollegeLondon), `ideles-journal` (mariainesdff), `DedekindZetaZeroFree` (AxiomMath),
  `PrimeNumberTheoremAnd` (AlexKontorovich), `gaussian-field` (mrdouglasny) and `carleson`
  (fpvandoorn).
- Everything here is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

If your work is used here and is missing from this list, please tell the repository owner.

## License

The Lean code and everything else written for this project is released under the
[Apache License 2.0](LICENSE), the license of Mathlib. The manuscript, in the published draft under [`paper/`](paper/README.md) and in every later
edition, belongs to its author and is not covered by it. Code vendored under `RiemannMasullo/External/`
keeps its own license and notices.
