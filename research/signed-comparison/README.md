# Signed comparison in the rational principal component

Masullo §12.3 and Theorem 12.5.1.1 ask for a signed trace comparison after changing the spectral strip. These notes track the two traces on a single translated compact probe and compute an arithmetic term that survives the physical cutoffs. [Upstream §12.3](https://github.com/mccorvie/riemann-masullo/issues/7353) · [Exterior zeros](https://github.com/mccorvie/riemann-masullo/issues/5571)

| Result | Scope |
|---|---|
| [Geometric order of the projection](PhysicalReturn.md) | The full projected correction $PZ$ tends to zero in trace norm in the original wide metric, for both physical radius laws. This controls bounded left observations in their actual operator order. |
| [Normalized signed traces](SignedComparison.md) | The spatial and reflected radii, archimedean cosine kernel, two polar moments and finite-prime increments are evaluated on the same radial profile. The original flat polar-free trace recovers minus the all-zero wide trace. The completed trace leaves an explicit sum over primes above the sieve endpoint. |
| [Reflected first power](FirstPower.md) | Two applications of the prime number theorem give the sign and size of the first-power term. |
| [Full complementary-prime tail](BuchstabTail.md) | If $y=\lambda\log Y$ with $0<\lambda<1$, the leading coefficient comes from an absolutely convergent sum of derivatives of Buchstab's function over **all** prime powers. Every nonzero compact primitive has a finite first surviving upper moment. Its order determines the power of $\log Y$ in the leading term. |
| [Sign of every derivative](BuchstabPeriod.md) | A positive Stieltjes measure represents the periodized derivative. Its successive derivatives have strictly alternating signs on the entire interval $(0,1)$. |
| [Moving the sieve endpoint](AdaptiveEndpoint.md) | When the primitive has nonzero upper moment, the tail grows on every admissible single-endpoint path as the translation tends to infinity, including paths approaching either limiting ratio. |
| [Gamma-averaged tail](GammaTail.md) | On compact Gamma-averaged tests of increasing support the same term can grow. This distinguishes the arithmetic completion from the narrow spectral loss for the original test. |
| [Recovering the original zero rows](TranslationRecovery.md) | At fixed $Y$, the bilateral transform of the full translation orbit recovers each original zero value, including at multiple zeros. The inversion uses unmeasured translations and can amplify errors without bound as $Y$ grows. |
| [Recovery on the measured window](WindowRecovery.md) | Measurements at finitely many translations in any fixed interval $[0,L]$ recover successive Mellin values as $Y$ grows. Any inverse recovering a fixed zero row for every compact probe amplifies errors faster than every power of $\log Y$ in the normalized physical-window supremum norm. |
| [Seven calibrated endpoints](CalibratedEndpoints.md) | On the original diagonal Gamma averaging window a signed combination of completed local tails has summable absolute error $O(1/[b(\log b)^2])$. The seven completed observations live at different primorials. |
| [Cost of taking absolute values](UnsignedSize.md) | The two flat unsigned norms grow at the same logarithmic rate on the primorial family. |

The limiting coprime column carries a zeta factor. It vanishes on every spectral zero row, including all multiplicities. The original detector has nonzero values on those rows. The bounded-window filter recovers each original row in iterated limits. A bound for the growing translated detector still requires quantitative control as the output height and translation increase. The [first-prime moment criterion](https://github.com/mccorvie/riemann-masullo/pull/7931) specifies one sufficient lower bound on the original detector. Establishing that bound at unbounded Laplace parameters remains open.

## Reproduction

Run the checks in this directory with Python 3. The finite polar-row replay uses only the standard library. The other numerical checks here use NumPy and SciPy.

```sh
python check_seam.py
python check_signed_local.py
python check_first_power.py
python check_buchstab.py
python check_window_recovery.py
```

The direct polar-row test uses two laws and includes an incomplete sieve with nonzero residual. The real-place check compares the two-dimensional cosine integral with its sine-integral evaluation on both log half-lines. The first-power test compares the original coprime integer sum with an independently enumerated prime-pair sum. The Buchstab check integrates its delay equation by the method of steps at two resolutions and bounds the omitted series analytically. For $\lambda=1/2$ it gives $-0.402405773231$ for the coefficient $\sum_{m\ge1}\omega'(m+\lambda)$. The sign for every fixed $0<\lambda<1$ follows from the proof.

The analytic results are written proofs. The standalone Lean file checks the primorial shell exclusion, its finite weighted sum, and the scalar balancing step for mollification. Its final commands print their transitive axioms. [CutoffReturn.lean](CutoffReturn.lean)

## Common reflected prime sets

Moving the earlier calibrated weights to a common prime set incurs an explicit signed cost. Recalibrating the six derivatives on that common set instead represents the original all-zero trace, to summable absolute error, using only reflected exponents at least any prescribed fixed integer. The arithmetic sieves grow with the index. A second construction uses one arithmetic sieve and a sharp reflected prime threshold to cancel the signed Gamma average exactly, with a summable translation cost on the original prime test. [Cost of transporting the original weights](CommonModulus.md) · [Common-level calibration and the high-power criterion](CommonLevelCalibration.md) · [Exact signed cancellation at a sharp cutoff](SharpSeamCalibration.md)

At a single arithmetic modulus a different calibration measures the original first-prime row itself as the increment between two finite reflected cutoffs. Its signed average through index $X$ differs from the ordinary-prime criterion by $O_H(1/X)$. [Two-stage prime recovery](TwoStagePrimeRecovery.md)

A finite Möbius sum recovers the same all-zero trace from deeper negative translations at the original calibrated endpoints. Every reflected exponent up to $c\log b$ disappears exactly. The transfer uses a longer observation interval and signed coefficients. [Finite Möbius transfer](FiniteMobiusTransfer.md)

Upstream now supplies actual page-520 data satisfying the shell and local steps and proves that the remaining comparison for those data is equivalent to exterior cancellation. The two-stage estimate here addresses a rational test family where the sign of a concrete finite observation can be investigated independently. [Actual-data equivalence, PR #7934](https://github.com/mccorvie/riemann-masullo/pull/7934)
