# Recovering critical-line orders from first powers alone

For the first-prime-ideal average defined in the [fixed-character criterion](HeckePrimeIdeals.md), the floor of an explicitly normalized residue gives the multiplicity at every critical-line site. The residue before taking its floor can include an extra half. Take $\chi(n)=\chi_{-4}(n)n^{i\tau}$ over $\mathbb Q$, with real $\tau\ne0$. At $s=1/2+i\tau$, its $L$-value is the positive alternating series $1-3^{-1/2}+5^{-1/2}-\cdots$. The half-order comes from the pole of $L(s,\chi^2)$ at $1+2i\tau$. A constant correction cannot remove a pole at this nonzero frequency. The earlier extraction eliminates this term by measuring the square row explicitly. [HeckePrimeIdeals.md](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/HeckePrimeIdeals.md#L45)

**Exact residue formula.** For the note’s first-prime average $M_\chi$, set
$$
Z_\chi(z)=-\int_0^\infty M_\chi(e^t)e^{-zt}\,dt,\qquad
k(z)=\frac{e^{-(B+1)z}h(z)}{1+z},
$$
where $h$ is the seed transform. The integral initially converges for $\Re z>1/2$ and continues meromorphically to $\Re z>-1/2$. For every real $\gamma$, put $U_\gamma=\operatorname{Res}_{z=i\gamma}Z_\chi(z)/k(i\gamma)$. Here a residue at a regular point means zero. The seed gives $k(i\gamma)\ne0$. Then
$$
\Re U_\gamma+\Im U_\gamma
=\operatorname{ord}_{s=1/2+i\gamma}L(s,\chi)
+\tfrac12\,\mathbf1_{\{L(s,\chi^2)\text{ has a pole at }1+2i\gamma\}}.
$$
Thus taking the floor recovers every critical-line order from the exact first-prime residues, including at $\gamma=0$. [CharacterMoments.md](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/CharacterMoments.md#L120)

**Proof.** Write $q=N\mathfrak p$ and $Q_\chi(s)=\sum_{\mathfrak p}\alpha_{\mathfrak p}(\log q)q^{-s}$ for $\Re s>1$. The compact Gamma sampling estimate replaces $M_\chi(X)$ by $X^{-1}\int_0^X P(\log u-B-1)\,du$ with error $O((1+\log X)/\sqrt X)$. It applies because the translated prime row $P$ and its first two derivatives are $O(e^{y/2})$ by the prime-ideal Chebyshev bound. The error therefore has holomorphic Laplace transform on $\Re z>-1/2$. Fubini on $\Re z>1/2$ gives, modulo that holomorphic error,
$$
Z_\chi(z)=-\frac{k(z)}2\big[(1+i)Q_\chi(1/2+z)+(1-i)Q_{\bar\chi}(1/2+z)\big].
$$
The full seed lies inside the one-sided integration range since $\log q+B+1-B>0$. [PrimeEstimate.md](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/PrimeEstimate.md#L18)

Let $L_j$ denote $L(s,\chi^j)$ with the primes ramified for $\chi$ omitted throughout. Möbius inversion gives $-Q_\chi(s)=\sum_{j\ge1}\mu(j)(L_j'/L_j)(js)$. This continues meromorphically to $\Re s>0$, since the large-$j$ Euler series decay geometrically on every $\Re s\ge\delta>0$. At $s=1/2+i\gamma$, the $j=1$ residue is the true order and all $j\ge3$ terms are regular. For $j=2$, unconditional Hecke nonvanishing on $\Re s=1$ leaves only a possible simple pole of $L_2$. Its logarithmic derivative has residue $-1$, the argument $2s$ divides this by two, and $\mu(2)=-1$ gives **$+1/2$**. The omitted Euler factors have zeros only on $\Re s=0$. Adding the real and imaginary parts of the normalized residue selects the $\chi$ contribution, proving the formula. [Hecke nonvanishing](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/RiemannMasullo/AppB_AnalyticNT/Sec6.lean#L1811)

The example and the formula concern the meromorphic continuation of the exact first-prime observation. Applying the floor to an approximation at an unknown distance from an integer would need additional error information. The one-sided arithmetic estimate needed for the exterior-zero theorem remains open.
