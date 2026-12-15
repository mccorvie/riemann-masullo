# Global wide-metric return for two physical cutoffs

The [wide return theorem](WideReturn.md) bounds the rational principal global spectral observation of a sharply truncated, polar-corrected arithmetic sum with the spatial and reflected cutoffs in place. It works for every fixed compact smooth observing test, all nontrivial zeta zeros with full multiplicity, and arbitrary prime sets up to the same bound. The [contour construction](ContourLift.md) gives the interpolation operators used to recover the original metric.

## Reproduce the component checks

From the repository root, with its Lean toolchain and Mathlib dependencies installed, run

```sh
lake env lean research/global-wide-return/ObservedReturn.lean
uv run --offline --no-project --python 3.12 research/global-wide-return/check_contour.py
```

[ObservedReturn.lean](ObservedReturn.lean) checks the logarithmic loss, the square-root aperture gain, the combined height estimate, its finite sum, and the compression identity for an invariant kernel. The continuum trace-ideal estimate and Mellin interpolation have written proofs.

[check_contour.py](check_contour.py) independently compares the lift with a residue at the first zeta zero, verifies the analytic divided-difference kernel and checks its cancellation on divisible input. A double zero and a neighboring simple zero are tested against Hermite interpolation. A nonnormal Jordan model checks the full signed trace, including off-diagonal contributions. These are finite numerical checks at low heights.

Argonaut Insula numerical replay `19c741e3dc59486eb22e50c338827c5e` exited zero under uv-managed CPython 3.12.16. The first-zero residue and contour agreed to $7.55\times10^{-14}$, the repeated-zero calculation to $1.88\times10^{-14}$, and the nonnormal trace to $1.14\times10^{-15}$. The divided-difference integral on input divisible by the zero factor was within $3.02\times10^{-14}$ of zero.

Argonaut Insula Lean replay `386a849998534d688c8a9e4ac0cb217e` exited zero on Lean 4.36.0. Each of the five declarations reported only `propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`.
