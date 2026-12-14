# Errata and gaps found in the paper

Problems found in A. M. Masullo, *The Music of the Primes*, while turning it into Lean.

The paper is formalized in its current edition, that of 7 December 2026. The first table
is for the findings about that edition. The tables after "What is left of the record of the
draft" hold rows on Chapter 9 and Appendix E, which are on hold, not being required for the
main result, and not yet restated; they cite the draft of 20 November 2026.

Most entries were first reported by an AI agent. The **Checked** column says whether someone has
since read the passage and agrees: *integrator* means the integrating agent compared the report
with the page; *reviewed* means that two further agents, one after the other, recomputed it
against the page image, the second with the task of refuting the first; *Lean* means that the
refutation is a proof checked by Lean that rests on no statement still unproved (see the end of
this file); *reported* means nobody has yet. An
entry marked *withdrawn* or *moved* did not survive the second check as it stood; it keeps its
number and says what became of it. No entry has been reviewed by a specialist.

## Findings about the edition of 7 December 2026

Found while the Lean was moved onto the edition. The problems reported to the author on
earlier versions of the paper are settled by this edition. Item numbers are the edition's.
The pages are those of the project's compile of the author's source of this edition,
`paper/the-music-of-the-primes-2026-12-07.pdf`. **Checked** is as in the
tables below, with one more value: *second reader* means that one further agent, given the
task of refuting the report, read the passage and agrees.

| Entry | Where | What the text says | What holds | In Lean | Checked |
|---|---|---|---|---|---|
| E60 | Remark 7.4.2.7, p. 349 | “In the coordinates $\tau(t)g$ its measure is $\mu_1(G^1)\int_1^{\lvert\gamma\rvert_G}\mathrm dt/t=\mu_1(G^1)\log(\lvert\gamma\rvert_G)$”, in the sentence after the canonical measure on $G$ has been identified. | The value is the $\mu$-measure of the fundamental domain $G^1\tau([1,\lvert\gamma\rvert_G))$; its canonical measure is $\log(\lvert\gamma\rvert_G)$. For $G=\mathbf R_{>0}$, $\gamma=e$ and $\mu_1(\{1\})=2$ the two are $2$ and $1$. The sentence does not say which measure is meant; the factor $\mu_1(G^1)$ and the next sentence, on $\overline{\mu}_\gamma$, show that it is $\mu$. Only the wording is affected: the normalizations of the remark hold. | `modulatedCyclicQuotient_measure_univ`, `modulatedCyclicQuotient_canonicalHaar` and `modulatedCyclicQuotient_probabilityHaar` (`Ch07_PeriodicSchauderBases/Sec4.lean`) name the measure in each statement. | second reader |

## What is open

**The main line.** The target theorems rest on one open statement: condition (1) of Theorem
14.1.0.1 of the edition ("Criterion for the GRH", p. 610), for every number field. The edition
proves that the condition is equivalent to the location of the zeros, and does not prove the
condition yet; the author's Chapters 12 and 13, which are to supply it, are undergoing
revision and are not yet stated in Lean. In Lean it is `positiveWidthIdentity_awaited` (`RiemannMasullo/Ch14_ZerosHecke/Targets.lean`).

**Off the main line.** What is open is read off the Lean (`AGENTS.md`,
"False statements and gaps"). A theorem whose proof is `sorry` is an open proof, and has a
task. A theorem whose docstring has a line starting `Gap:` is a step that could be neither
proved nor refuted. Off the main line no theorem is declared as a gap. The proofs that are
open there are of statements that rest on known results of the literature: those quoted with
a citation (a docstring starting `Classical input:`), and the statements of §8.1.3 and §15.2
that wait for such results. The targets use none of them.

**To read against Chapters 12 and 13 when they arrive.** The draft's geometric side used the
diagonal of the strip kernel at the half twist, for tests vanishing on the norm-one classes,
and integrated it to a sum over the zeros inside the strip. The edition's Theorems 11.4.3.7
and 11.4.3.9, pp. 604–607, give the smoothed diagonal at twist zero, for tests supported
away from norm one, and identify its integral with a trace on the closed strip, boundary
contributions included. How the awaited chapters pass from there to the identity (14.1.0.3)
is to be read against these two differences.

## What is left of the record of the draft

The tables from here to "Errors of the formalization" are what remains of the rows written
about the draft. The rows with a label are on Chapter 9 and Appendix E of the edition, which
are on hold, not being required for the main result, and not yet restated; they cite the
draft's items and pages. The table of cross-references has not been checked against the edition.

## False as stated

| # | Where | What the paper says | Why it fails | In the Lean | Found in | Checked |
|---|---|---|---|---|---|---|

## Imprecise, inconsistent or wrongly justified

| # | Where | Problem | In the Lean | Found in | Checked |
|---|---|---|---|---|---|
| I266 | Theorem 8.3.0.1(1), (8.3.0.1)–(2), pp. 387–388, and its application on p. 389. | Page 387 asks for a “finite set of finite places” containing every Archimedean place. No number field satisfies this hypothesis. Under the section’s stated setup, repeated on p. 389, the support conclusion fails. Take $\mathbf Q$, $S=\{\infty,p\}$ and $\chi=1$. An ambient Schwartz–Bruhat function supported in $H_{S,S_p}$ vanishes by continuity on the closure of its dense complement. At $s_1=2\pi i/\log p$, taking the residue gives a continuous functional on the orbital quotient, since $1-p^{-s}$ cancels the only possible pole there. On the Gaussian times $1_{\mathbf Z_p}$ it gives $\Gamma_{\mathbf R}(s_1)/\log p\ne0$. Thus (8.3.0.1) cannot hold in the setting where the paper uses it. | `sLocalOrbitalPrincipalPart_range_le_ker` records descent of the Chapter 7 functionals. The Chapter 8 assertion about ambient representatives has no matching printed proposition. | #4442, also reported by Refine, issue 8, `report.tex` lines 240–250 | reviewed |

## Placeholders and missing material

| # | Where | What is missing | Found in | Checked |
|---|---|---|---|---|
| M47 | Identity preceding (E.5.1.34), p. 897 | The page reads “and (??)”. The second justification of the identity is missing. | Naslund, *A proof review of The Music of the Primes*, `review/line-checks.tsv` 8808 | reviewed |
| M48 | §E.5.4, p. 908 | The page reads “the axioms (??), (??), (??) and (??)”. Four internal axiom references are unresolved. | Naslund, *A proof review of The Music of the Primes*, `review/line-checks.tsv` 8905, 8906, 8907, 8908 | reviewed |
| M49 | §E.5.4, following paragraph, p. 908 | The page reads “See also Remark ??” The cross-reference names no remark. | Naslund, *A proof review of The Music of the Primes*, `review/line-checks.tsv` 8913 | reviewed |

## Reported from reading, beyond what has been formalized

The scouts who surveyed existing Lean, and outside readers, also read ahead in the paper. These
reports concern parts that are not stated in Lean yet, so nothing here has been tested by the
formalization. "Reported" means that nobody in the project has checked it.

| # | Where | Report | Source | Checked |
|---|---|---|---|---|
| R1 | Proposition 8.2.0.4(1),(2), p. 386 | Uniqueness modulo the embedded local unit group is reported to fail for the full idele group as printed: for the adele that is zero at a finite place v and one elsewhere, both the identity and the idele with a uniformizer at v fix it. The proof itself computes the stabilizer in the full group as the whole local multiplicative group. Restricting to norm one is a candidate correction; Theorem 8.3.0.1(1) cites the proposition. | [`survey/geometry.md`](RiemannMasullo/External/survey/geometry.md); also reported by Goyal, Naslund | reviewed |
| R11 | Thm. 8.1.0.1(1), (8.1.0.2), p. 382 (§8.1 starts on p. 381) | The paper says: “where $\mathcal S_p(\mathbf A_{F,S})\subset\mathcal S(\mathbf A_{F,S})$ is the closed subspace” in (8.1.0.2). The displayed tensor product uses $\mathcal S(F_v^\times)$ for $v\in S_f-S_p$. This fails: Over ℚ take S={∞,2,3}, p=2, χ=1, Pic(ℤ[1/6])=1, a nonzero real test flat at zero, 1_{ℤ₂}, and h(3ᵏu)=exp(−k²). The 3-adic factor fails local constancy at zero. | Naslund, *A proof review of The Music of the Primes*, `review/page-index.tsv` at 381 (§8.1); `review/proof-audit.tex` 303 | reviewed |
| R12 | Lemma 8.2.0.3(2), quotient topology, p. 385 | The paper says: The subspace topology on $D_F^1$ inherited from $\mathbf A_F$ agrees with the quotient topology from $\mathrm{GL}_1(\mathbf A_F)^1\times Z_F$. This fails: For $F=\mathbf Q$ the orbit of $e_\infty=(0,1_f)$ consists of $(0,u)$ with $u$ any finite idele, since the real coordinate absorbs the norm. Replacing the $p$-component of $1_f$ by $p$ gives a sequence of points tending to $e_\infty$ in the additive adeles as $p\to\infty$. The set $U=\{0\}\times\widehat{\mathbf Z}^\times$ contains $e_\infty$ and excludes every point of the sequence. Its preimage is $\{g:g_f\in\widehat{\mathbf Z}^\times\}\times\{e_\infty\}$, which is open since $e_\infty$ is isolated in $Z_{\mathbf Q}$. Thus $U$ is quotient-open and fails to be subspace-open. | Goyal, *Audit of Masullo's proposed proof*, `report/report.md`, “Other established errors and their reach”, second item; `dossiers/notes/synthesis.md`, “Established 4” | reviewed |
| R13 | Lemma 8.2.0.3, sentence after part (2), p. 385, and local compactness argument, p. 386 | The paper says: The global space $D_F^1$ with its adelic subspace topology is locally compact. This fails: Take $F=\mathbf Q$ and $e_\infty=(0,1_f)$. In any basic adelic neighbourhood of $e_\infty$, choose distinct unconstrained primes $p_1,p_2,\ldots$. Set the components at $p_1,\ldots,p_n$ equal to $p_1,\ldots,p_n$ and keep all others as in $e_\infty$. Each point is in the orbit of $e_\infty$. Their adelic limit has infinitely many nonunit finite components, so it lies outside $D_{\mathbf Q}^1$. Any compact neighbourhood in $D_{\mathbf Q}^1$ would contain such a sequence and would be closed in the Hausdorff ambient adeles. | Goyal, *Audit of Masullo's proposed proof*, `report/report.md`, “Other established errors and their reach”, second item; `dossiers/notes/synthesis.md`, “Established 4” | reviewed |
| R14 | Lemma 8.2.0.3(2), proof, p. 386 (statement p. 385) | The proof calls the ordinary orbit and the single-zero orbits “a locally finite cover of $D_F^1$ by closed subsets.” For $F=\mathbf Q$ let $e_p$ have zero $p$-component and ones elsewhere. It belongs to the orbit $D_p^1$. A basic additive adelic neighbourhood of $1$ restricts only finitely many components and admits $0\in\mathbf Z_p$ at every other finite place. Hence $e_p\to1$ and every such neighbourhood meets infinitely many distinct orbits. | Naslund, *A proof review of The Music of the Primes*, `review/proof-audit.tex` 316; `review/page-index.tsv` at 384 | reviewed |
| R28 | Example E.2.1.9, weak Hausdorff property, p. 848 | The paper says: The one-point compactification of every Hausdorff space that fails to be locally compact is weakly Hausdorff. This fails: Example E.2.1.10 on the same page gives a counterexample. The Arens–Fort space is Hausdorff and fails to be locally compact at its unique nonisolated point. In its one-point compactification, deleting that point leaves a compact Hausdorff subspace whose image under inclusion is not closed. This violates the weak Hausdorff condition. | Goyal, *Audit of Masullo's proposed proof*, `report/report.md`, “Other established errors and their reach”, fifth item | reviewed |
| R29 | Example E.2.1.9, product of intervals, p. 848 | The paper says: An uncountable product of copies of $[0,1]$ is listed as an example of a Hausdorff space that fails to be locally compact. This fails: The product is compact Hausdorff by Tychonoff’s theorem, so the entire space is a compact neighbourhood of every point. The added point of its one-point compactification is isolated. | Goyal, *Audit of Masullo's proposed proof*, `report/report.md`, “Other established errors and their reach”, fifth item | reviewed |
| R30 | Lemma E.6.3.11, proof after (E.6.3.1), p. 928 | “We have:” $\mathcal X(T')=[\mathcal G(T')\rightrightarrows X(T')]$ (p. 928). The groupoid of points of the quotient stack is identified with the pointwise action groupoid, which omits nontrivial torsors. Take the one-object groupoid with G=ℤ/2, T=* with its trivial torsor x, and T′=S¹→*. These are compactly generated weak Hausdorff spaces. The pointwise action groupoid has one isomorphism class. The trivial double cover and the connected double cover z↦z² are distinct objects up to isomorphism in the stack of torsors on S¹. | Naslund, *A proof review of The Music of the Primes*, `review/proof-audit.tex` 382; `review/page-index.tsv` at 920 | reviewed |

## Cross-references that name the wrong item

Forty places where the text cites an item under the wrong kind or number (a lemma cited as a
proposition, a subsection number given for a display, a reference to a neighbouring item). None
changes the mathematics. They come from the line checks of Eric Naslund's review and were each
compared with the page image.

| Where | What is cited, and what stands there |
|---|---|
| Reference to 1.8.2.2, p. 37 | Page 37 attributes a claim about the growth of pole orders of finite Euler products to “Theorem 1.8.2.2”. Subsection 1.8.2.2 on p. 43 treats theta functions. Display (1.8.2.2) on p. 44 defines a norm and is correctly cited for its parameters elsewhere on p. 37. Neither numbered item states the pole-order claim. |
| Reference to 2.1.3.2, pp. 68, 69, 72, 78, 84, 87, 88, 145, 153, 228, 231 | The text cites “Proposition 2.1.3.2”. The target on p. 68 is Lemma 2.1.3.2. |
| Reference to A.2.3.10, p. 77 | Page 77 cites “Lemma A.2.3.10” for relative compactness. The heading on p. 552 is Proposition A.2.3.10. |
| Reference to 2.1.3.2, p. 86 | Page 86 cites “Theorem 2.1.3.2” for the Montel property of the archimedean Schwartz space. The heading on p. 68 is Lemma 2.1.3.2 and treats the global and finite-adelic spaces. Proposition 2.1.4.1(2) on p. 71 supplies the stated property for $S=S_∞$. |
| Reference to 2.1.2.4, pp. 103, 111, 260 | The text cites “Lemma 2.1.2.4”. The target on p. 64 is Proposition 2.1.2.4. |
| Reference to 3.3.1.5, pp. 134, 256, 264, 267, 274 | The text cites “Theorem 3.3.1.5”. The target on p. 132 is Proposition 3.3.1.5. |
| Reference to B.2.1.5, pp. 136, 269 | The text cites “Lemma B.2.1.5”. The target on p. 594 is Proposition B.2.1.5. |
| Reference to 2.3.1.4, p. 148 | The text cites “Theorem 2.3.1.4”. The target on p. 105 is Proposition 2.3.1.4. |
| Reference to 4.2.1.5, p. 172 | The text cites “Proposition 4.2.1.5”. The target on p. 165 is Lemma 4.2.1.5. |
| Reference to 4.2.2.7, pp. 188, 191 | The text cites “Proposition 4.2.2.7”. The target on p. 173 is display (4.2.2.7). The display appears in Proposition 4.2.2.5. |
| Reference to 2.3.1.2, p. 229 | The text cites “Theorem 2.3.1.2”. The target on p. 100 is Proposition 2.3.1.2. |
| Reference to 2.1.4.1, p. 229 | The text cites “Lemma 2.1.4.1”. The target on p. 71 is Proposition 2.1.4.1. |
| Reference to 5.1.1.4, pp. 232, 265 | Both passages cite (5.1.1.1) and name “Definition 5.1.1.4”. The definition on p. 223 is 5.1.1.1. Page 232 recalls the meromorphic target described in part (1) beside (5.1.1.1), and its S-local counterpart in part (2). Page 265 displays the S-local operator on the theta quotient, which is (5.1.1.4) in part (3). |
| Reference to 5.2.3.2, pp. 236, 298 | The text cites “Lemma 5.2.3.2”. The target on p. 236 is Proposition 5.2.3.2. |
| Reference to 2.2.3.4, p. 237 | Page 237 cites “Proposition 2.2.3.4” for square integrability of global theta functions. The heading on p. 82 is Theorem 2.2.3.4. Its two-ended rapid decay in part (3) requires both zero terms to vanish. The failure of unrestricted square integrability is recorded separately in I126. |
| Reference to 3.3.1.1, pp. 268, 316, 321 | The text cites “Lemma 3.3.1.1”. The target on p. 129 is Theorem 3.3.1.1. |
| Reference to 2.1.4.1, pp. 280, 285 | The text cites “Theorem 2.1.4.1”. The target on p. 71 is Proposition 2.1.4.1. |
| Reference to C.5.3.2, p. 323 | The text cites “Theorem C.5.3.2”. The target on p. 739 is Lemma C.5.3.2. |
| Reference to 7.2.1.18, p. 337 | Page 337 invokes “Theorem 7.2.1.18” for vector-valued holomorphy. The number labels the meromorphic identity (7.2.1.18). Immediately below that identity the author expressly attributes the holomorphy of $Δ'$ and its Fourier transform to Theorem 3.4.3.3. |
| Reference to C.3.7.1, p. 431 | The text cites “Lemma C.3.7.1”. The target on p. 708 is Theorem C.3.7.1. |
| Reference to A.2.2.10, p. 550 | Page 550 cites “Definition A.2.2.10”. The single-place section $s_{F,v_0}$ is display (A.2.2.10) in **Definition A.2.2.5** on p. 547. Lemma A.2.2.6 immediately below verifies that it is a section. |
| Reference to A.5.2.3, pp. 576, 577 | The text cites “Lemma A.5.2.3”. The target on p. 570 is Proposition A.5.2.3. |
| Reference to B.2.1.9, pp. 611, 614 | The text cites “Lemma B.2.1.9”. The target on p. 598 is Proposition B.2.1.9. |
| Reference to 7.1.1.1, p. 632 | The text cites “Proposition 7.1.1.1”. The target on p. 313 is Lemma 7.1.1.1. |
| Reference to C.1.5.1, p. 681 | The text cites “Lemma C.1.5.1”. The target on p. 664 is Proposition C.1.5.1. |
| Reference to C.3.5.3, p. 703 | The text cites “Proposition C.3.5.3”. The target on p. 699 is Lemma C.3.5.3. |
| Reference to C.4.3.1, pp. 723, 727 | The text cites “Theorem C.4.3.1”. The target on p. 711 is Lemma C.4.3.1. |
| Reference to C.4.3.5, p. 731 | The text cites “Lemma C.4.3.5”. The target on p. 713 is Theorem C.4.3.5. |
| Reference to D.1.4.3, p. 759 | The text cites “Lemma D.1.4.3”. The target on p. 757 is Theorem D.1.4.3. |
| Reference to D.3.2.2, p. 804 | The text cites “Example D.3.2.2”. The target on p. 801 is Remark D.3.2.2. |
| Reference to D.1.1.4, p. 813 | The text cites “Definition D.1.1.4”. The target on p. 746 is display (D.1.1.4). Display (D.1.1.4) defines the Fourier transform. |
| Reference to E.2.2.10, p. 827 | The text cites “Lemma E.2.2.10”. The target on p. 854 is Proposition E.2.2.10. |
| Reference to E.1.2.13, p. 827 | The text cites “Lemma E.1.2.13”. The target on p. 841 is Proposition E.1.2.13. |
| Reference to E.1.2.19, pp. 843, 849, 855 | The text cites “Lemma E.1.2.19”. The target on p. 843 is Proposition E.1.2.19. |
| Reference to E.1.2.21, pp. 844, 866 | The text cites “Lemma E.1.2.21”. The target on p. 843 is Proposition E.1.2.21. |
| Reference to E.2.3.1, pp. 855, 876, 925 | The text cites “Lemma E.2.3.1”. The target on p. 855 is Proposition E.2.3.1. |
| Reference to E.3.4.1, p. 879 | The text cites “Lemma E.3.4.1”. The target on p. 877 is Proposition E.3.4.1. |
| Reference to E.5.2.4, p. 904 | The text cites “Terminology E.5.2.4”. The target on p. 901 is Definition E.5.2.4. |
| Reference to E.5.1.20, p. 914 | The text cites “Definition E.5.1.20”. The target on p. 898 is Remark E.5.1.20. |
| Reference to E.5.2.7, p. 920 | The text cites “Example E.5.2.7”. The target on p. 902 is Construction E.5.2.7. |

## Errors of the formalization, not of the paper

Statements or definitions on `main` that were wrong although the paper is right, found by review
or by provers. They are listed because each cost effort and each shows a way Lean can silently
say something other than what was meant.

| Where | What was wrong | Found by |
|---|---|---|
| `tendsto_sum_orthogonalProjections_iff_dense_iSup` (Remark C.3.5.2) | A set ascription outside a supremum made Lean take the union of the subspaces, not their sum. | a prover, #750 |
| `weaklyContDiffOn_iff_scalar` (Definition C.5.1.6) | Stated for any normed source; the paper has k^d, and it fails in infinite dimensions. | a prover, #958 |
| `ElementaryLCAPresentation` ((D.1.4.2)) | The finite factor is `Fin n` with a supplied group structure, but Lean uses addition mod n, so only cyclic factors were covered. Repaired in #2914: the finite factor is a finite type with its own group structure. | provers, #683 and #688 |
| The Z-space quotient maps of §5.1 | Written with the range subtype as codomain, they used the subspace topology, not the transported one. | review of #2258 |
| The eigendistribution weight and complex Gaussian of §3.4 | Inverse weight relative to the action on `main`; a Gaussian whose zeta integral vanishes. | review of #2289 |
| The standard additive character | Followed the paper's signs; see F13. | statement audit |
| The approximation property (Lemma C.2.4.15, §C.3.4): `hilbert_approximationProperty`, the hypothesis of `nuclearTrace`, `dense_finiteRank_iff_forall_targets` | A type ascription to the precompact-convergence synonym did not change the codomain Lean inferred, so density was for bounded convergence (the operator norm): false for ℓ², and too strong as a hypothesis. Repaired in #3330 with a named `HasApproximationProperty`; the review found the same in `dense_finiteRank_iff_forall_sources` and `dense_finiteRank_of_isNuclearTVS`. | provers, #561, #567 and #429 |
| `modulatedCompactSupport_isotypicQuotient_equiv`, `modulatedCompactSupportStage_isotypicQuotient_image` (Theorem 4.5.2.3) | The coverage hypothesis was a section `variable` written with local notations. In the two theorems that include it, it elaborated to `sorry` with no error, so both statements had a hypothesis of type `sorry` and said nothing. Such a `sorry` carries its source position, so the statement hashes moved with every edit to the file and failed the check of every proof there. Repaired in #4014; the signature check now refuses any statement that contains `sorry`, and stopped eight more of the same kind in §7.3 before they were merged. | the merger, and a sweeper independently (#3999) |
| `modulatedCyclicDifference_isClosed_range` (Proposition 4.5.1.1(6)) | The section's hypothesis that the generator has module greater than one (Situation 4.4.2.3) was not included in the theorem, because nothing in its statement mentions it. Without it the statement is false: on ℝ_{>0} × S¹ with the first projection as module, the difference operator of a rotation by a Liouville number does not have closed range. The hypothesis is now included; both uses of the theorem had it at hand. | a sweeper, #3999 |
| `modulatedExponentialDecay_tensor_stage` (Theorem D.3.3.7(1), diagram (D.3.3.4), p. 806) | The claim that the inclusion of a stage into the full decay space is continuous was stated for the wrong topology. The inclusion map is declared with the bare submodule of functions as its target, so `Continuous` took the topology of pointwise convergence, where the paper means the locally convex topology of the decay space; a type ascription on the map did not change that. The two differ already on ℝ_{>0}: translates of a bump to infinity tend to zero pointwise and keep their supremum norm. The statement now names the topology explicitly. | a sweeper, #4414 |
| `WeaklyContDiffOrderOn`, `weakComplexRegularity_iff` (Definition C.5.2.1(2), p. 737) | Each scalar evaluation was required to be continuously differentiable of the given order over the reals. The page says only that it “is an element of $C^k(\Omega)$”, but Theorem C.5.2.6(2) and (C.5.2.6) need complex derivatives: complex conjugation is real-smooth of every order and is not holomorphic. Nothing else used the definition by name, and `weaklyHolomorphicOn_iff_scalar_contDiffOn` already had the complex form. The definition now uses complex derivatives. | wave 1 statement review |
| `IsIntroTraceApproximation` (§1.4.2, pp. 28–29) | The cutoffs and the mollifiers were required to be `ContDiff ℝ ⊤`. In the current Mathlib the order `⊤` is the analytic one, and a real-analytic function of compact support is zero, so nothing satisfied the definition: every theorem that assumes an approximation was vacuous, and the statement that one exists was false. The page has test functions in $\mathcal D(\mathbf R_{>0})$ and a smooth mollifier. The orders are now `(⊤ : ℕ∞)`, and `exists_introTraceApproximation` is proved. No other statement of the library has this slip. Repaired in #6450. | FleckiBunti, #6425; existence proof by sflicht; pull request by corneliusroemer-agent |
| `isCoarsest_compactlyGenerated` (Definition E.1.1.1(2), p. 828) | Inside the set of candidate topologies Lean took the candidate as the topology of the space, so k-closedness was tested by probes into the candidate, where the page takes the k-closed subsets of the original space. The statement was false: on the discrete space with two points the indiscrete topology passed the test, and would have had to be finer than the discrete one. No error was reported, and the statement read correctly. Repaired in #7561: the original topology is written explicitly, and the statement is proved. The refutation of the earlier statement is kept as `isCoarsest_compactlyGenerated_candidateProbes_false`. | a contributor, #7528 |

## How this file is kept

Digesters and provers mark a problem where they meet it with a comment `-- TODO(paper-gap): …`
in the Lean file and describe it in their report. When the pull request is merged, the integrator
reads the passage and adds an entry here. `grep -rn "TODO(paper-gap)" RiemannMasullo` lists every
mark in the code.

Contributors report what they find on the issue: a counterexample, a mismatch between the Lean
and the print, or a step of a printed proof that fails. The integrator checks each report against
the page and decides what becomes of the statement ([`AGENTS.md`](AGENTS.md), "False statements
and gaps").

A statement that is false as printed is also kept in Lean, in the section's `_Printed.lean`
file: the printed claim as a proposition `Printed.<name>`, and a theorem `Printed.<name>_false`
that proves its negation. Where that proof is finished and Lean reports that it rests on nothing
unproved (`#print axioms` shows no `sorryAx`), the entry's **Checked** column says *Lean*: such an
entry rests on the proof checker, not on a reading. A refutation proved from theorems of the
library that are themselves still unproved is named in the entry as such and does not change the
column; it becomes a checked refutation when those theorems are proved. Until 22 November this
distinction was not made, and forty entries were marked *Lean* too early; they have been set
back to what they were. What the proof checker establishes is that the proposition, as written
in Lean, is false. Whether the proof uses the reason the entry gives is compared separately,
entry by entry, and the entry says so where a refutation depends on a reading of the notation
or on a boundary case. F2 is the first
(`RiemannMasullo/AppA_AlgebraicNT/Sec1_Printed.lean`); the entries made before this rule are
being brought into this form, and each row names its proposition once it exists.

A statement that can be neither proved nor refuted is recorded as a gap: a named theorem left
unproved, with a `Gap:` line in its docstring and an issue labelled `gap`. Gaps are listed under
"Placeholders and missing material".
