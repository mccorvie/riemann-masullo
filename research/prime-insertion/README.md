# Prime-by-prime comparison of the reflected local trace

Partial mathematical contribution to Masullo §12.3 (p. 514) and §12.4 (pp. 515–519), in the normalized rational principal radial type. The spatial and frequency radius laws are frozen while primes are inserted. The real-place phase and all previously inserted prime phases are retained. [Upstream comparison problem](https://github.com/mccorvie/riemann-masullo/issues/7353)

**[Prime insertion at a reflected boundary](PrimeInsertion.md)** derives the two-dimensional block on each log-shift fiber and the signed prime-power distribution. It proves an exponentially small cumulative finite-aperture error at log aperture of order $\sqrt Y$ for the order-zero polar-free trace, including the moving polar row. Its final corollary keeps the sharp translated arithmetic sum and continuum correction together in the flat trace.

**[The intrinsic polar-free trace at positive polynomial order](WeightedProjection.md)** proves an effective comparison with the flat trace while the prime set varies. For a fixed test, order $s$ and $m=\lceil s/2\rceil+3$, taking log aperture $T=(1+Y)^{2m+3}$ bounds the accumulated metric error by $O_{s,k}(Y^{-2})$. The proof uses the actual local band membership and inclusion at the two orders in the pinned candidate construction, and tracks their roles separately. The global exponential-metric return and the signed comparison with both global polar terms remain open.

## Reproduce the checks

The continuum operator estimates are written proofs. [PrimeBoundary.lean](PrimeBoundary.lean) checks six component identities: the geometric tail autocorrelation, its normalization and cancellation, the diagonal displacement, the prime-power coefficient at positive lag, and the trace against a two-dimensional observation. With the repository's pinned Lean 4.36.0 and Mathlib, run from its root:

```sh
lake lean research/prime-insertion/PrimeBoundary.lean
```

From this directory run the two independent numerical checks. The first uses the standard library. The second uses NumPy 2.3.5.

```sh
uv run --no-project prime_boundary_check.py
uv run --no-project --with numpy==2.3.5 weighted_projection_check.py
```

Argonaut Insula replay `3eabd6f335a44aea8cc79de0de929843` exited zero. All six Lean declarations used only `propext`, `Classical.choice` and `Quot.sound`.

| Check | Observation in the isolated replay |
|---|---|
| Exact single-prime block | 1,296 fiber entries matched using rational arithmetic after scaling. |
| Prime-power response | For the compact spline test the exact support excludes primes 5 and 11. Primes 2 and 3 contribute approximately −0.458507 and −0.00000760242. An independent Fourier integral agreed within $1.94\times10^{-11}$. |
| Both physical masks and the real-place phase | On a finite frequency interval the two signed trace calculations agreed within $8.1\times10^{-16}$. Inserting 5 after 2 and 3 gave a nonzero response at the deliberately small aperture; quadrature refinement changed that value by $7.11\times10^{-4}$ or less. This checks the finite-interval identity. |
| Moving positive-order polar-free projection | Across nine finite periodic cases at orders 0, 1 and 3, an independent Gram projection and the projected row/column formula agreed within $6.22\times10^{-15}$. The metric defect was nonzero at positive order. |

The finite models check signs, factor ordering and projection transport. The estimates as the aperture and prime set grow are the content of the two proofs. Upstream references were reviewed at main `ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594` and the [PR #7884 candidate](https://github.com/mccorvie/riemann-masullo/pull/7884) at `64d9855b821c6fe12ee1f357aeaca040637effbd`.
