# Recovering the exterior zero abscissa from sparse compact prime observations

Fix $0<A<B<\log 2$ and $\eta>0$. There is a real, smooth test $H$ supported inside $(A,B)$ and a deterministic list of translates for which either sign of the finite prime observations recovers
$\Theta=\sup_{\zeta(\rho)=0,\ 0<\Re\rho<1}(\Re\rho-1/2)$. Through prime cutoff $X$, the list uses $O_\eta((\log X)^2(\log\log X)^{1+2\eta})$ translates. This counts distinct tests. Each test still requires a weighted sum over the primes in its support.

## Construction and statement

Put $a_j=d/[j(\log(j+2))^{1+\eta}]$ for $j\ge1$. Choose $d>0$ and $t_0>A$ such that $t_0+\sum a_j<B$. Let $b$ be the density of $t_0+\sum U_j$ with independent $U_j$ uniform on $[0,a_j]$. Use the transform $\widehat f(z)=\int e^{zt}f(t)\,dt$ and set
$$
 H=(\partial_t^2-1/4)\partial_t(e^t b),\qquad
 P(y)=\sum_{e^{y+A}<p<e^{y+B}}(\log p)p^{-1/2}H(\log p-y).
$$
At integer $n\ge2$, take the $m_n=\lceil n(\log(n+2))^{1+2\eta}\rceil$ Gauss–Legendre nodes $x_{nj}$ and weights $q_{nj}$ on $[0,1]$. Define $u_+=\max(u,0)$ and $u_-=\max(-u,0)$. With $D_n^\pm=\sum_j q_{nj} P(n+x_{nj})_\pm$, the two conclusions are
$$
 \limsup_{n\to\infty}\frac{\log(1+D_n^+)}n
 =\limsup_{n\to\infty}\frac{\log(1+D_n^-)}n=\Theta.                 \tag{1}
$$
In particular, rational RH is equivalent to $D_n^-\ll_\epsilon e^{\epsilon n}$ for every $\epsilon>0$. A bound on the negative part averaged with these weights suffices. Under RH every observation is bounded. For each complete block with $n+1+B\le\log X$ only primes through $X$ occur. Summing the indicated orders $m_n$ gives the stated count. Maxima of the sampled positive and negative parts have the same exponents, by (1) and the pointwise upper bound below.

For this same compact test an unconditional estimate is available. For every $0<c<1/55.241$ and sufficiently large $y$,
$$
 |P(y)|\ll_{c,H}\exp\!\left(\frac y2-
 \frac{c y}{(\log y)^{2/3}(\log\log y)^{1/3}}\right).           \tag{2}
$$
This bound also applies with $y=\log X$ to the economical finite Gamma average $A_H(X)$ using this choice of $H$. The independent subexponential estimate in (1) remains open.

## A compact detector with quantified decay

The transform of $b$ is $e^{t_0z}\prod_{j\ge1}(e^{a_jz}-1)/(a_j z)$, with removable values at zero. The product converges normally on compact sets since $\sum a_j<\infty$. Every box factor has its zeros on the imaginary axis. An absolutely convergent product of nonzero factors is nonzero here since the deviations from one are summable. For $0\le\Re z\le2$ each factor is at most $e^{2a_j}\min(1,2/(a_j|z|))$ in modulus. For $T=|\Im z|$ large and sufficiently small fixed $c_0>0$, all indices $j\le c_0 T/(\log T)^{1+\eta}$ satisfy $a_jT\ge4$. Thus Fourier inversion gives a smooth compact density, and, uniformly for $|\Re z|\le1/2$,
$$
 h(z)=\widehat H(z)=-z(z^2-1/4)\widehat b(1+z),\qquad
 |h(z)|\le C\exp[-c_1T/(\log(2+T))^{1+\eta}].                  \tag{3}
$$
Polynomial factors are absorbed by decreasing $c_1$. The three polar and zero-frequency moments vanish. Every centered nontrivial zero $w=\rho-1/2$ is nonreal by positivity of the alternating eta series on $(0,1)$, so $h(w)\ne0$. Compact-support Fourier decay approaching the exponential threshold has a classical precedent. [Ingham, *A Note on Fourier Transforms*](https://doi.org/10.1112/jlms/s1-9.1.29)

Write $c_w=m_w h(w)$ at distinct sites, with multiplicity $m_w$. The $O(T\log(2+T))$ zero count and a dyadic summation in (3) imply for each fixed integer $k\ge0$
$$
 \sum_{|\Im w|>T}|c_w|(1+|w|)^k
 \ll_{H,k}\exp[-c_2T/(\log(2+T))^{1+\eta}]
$$
for large $T$ and some $c_2>0$. The all-zero explicit formula on positive translates gives
$P(y)=-S(y)+R(y)$, $S(y)=\sum_w c_we^{wy}$, with $R(y)=o(1)$ bounded for $y\ge0$. Indeed the polar terms vanish, the real-place and powers $k\ge3$ tend to zero absolutely, and the square term tends by the ordinary prime number theorem to $\tfrac12\int H=0$. In particular $|P(y)|\ll_H e^{\Theta y}$. The compact Gamma sampling proof gives
$A_H(X)=-\sum_w c_w e^{-(B+1)w}X^w/(1+w)+o(1)$ and only uses the support and moment properties just verified. [Explicit formula and prime-power bounds](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/prime-moments/GammaMoments.md) · [Economical diagonal average, final section](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/prime-moments/DiagonalMoments.md)

For (2) take $T=y(\log(2+y))^{1+2\eta}$. The tail majorant times $e^{y/2}$ tends to zero. Up to $T$ the explicit Vinogradov–Korobov region gives $\Re w\le 1/2-1/[55.241(\log T)^{2/3}(\log\log T)^{1/3}]$ for sufficiently large $T$, including any finite initial set by enlarging the threshold. Since $\log T\sim\log y$, absolute summation proves (2). The multipliers $e^{-(B+1)w}/(1+w)$ are uniformly bounded on the strip, proving the average estimate as well. [Mossinghoff, Trudgian and Yang, Theorem 1.1](https://doi.org/10.1007/s40993-023-00498-y)

## Why weighted sampling preserves the poles

For $\Re s>\Theta$, integrate $e^{-st}S(t)$ from $2$ to infinity and compare it with the sampled transform
$$
 L(s)=\sum_{n\ge2}\sum_j q_{nj}e^{-s(n+x_{nj})}S(n+x_{nj}).
$$
Their difference is entire. To prove this, fix $|s|\le C$ and define the block error by subtracting the integral over $[n,n+1]$. It is an entire function of $s$ since $q_{nj}$ is a finite rule and $S$ is bounded on that interval. For $m=m_n$ and $|\Im w|\le m/8$, expand $e^{(w-s)x}$ through degree $2m-1$. For all sufficiently large $m$ one has $|w-s|\le m/4$, and the uniform remainder on $[0,1]$ is at most $e^{m/4}(m/4)^{2m}/(2m)!\ll e^{-c_3m}$. The rule is exact on these polynomials, has positive weights and integrates one exactly. For the remaining $w$, the sum of the absolute integral and quadrature factors on $[0,1]$ is at most $2e^{1/2+C}$. Thus the error on this block is bounded by
$$
 C_{H,C}e^{(\Theta+C)n}
 \big\{e^{-c_3m_n}+\exp[-c_4m_n/(\log(2+m_n))^{1+\eta}]\big\}.
$$
Since $m_n/(\log(2+m_n))^{1+\eta}\gg n(\log n)^\eta$, the errors converge absolutely and locally uniformly in $s$. Integration term by term in the initial half-plane now gives the continuation
$$
 L(s)=E(s)+\sum_w\frac{c_w e^{-2(s-w)}}{s-w},
$$
with $E$ entire. The series is locally normally convergent off the discrete divisor and has nonzero residue $c_w$ at every site. In particular it is regular at every real $s$. This comparison avoids any separation hypothesis on the imaginary parts of zeros. [Gauss quadrature weights and exactness](https://dlmf.nist.gov/3.5#v)

For each sign form the positive discrete measure with mass $q_{nj} S(n+x_{nj})_\pm$ at $n+x_{nj}$ and write $L_\pm$ for its Laplace transform. Their difference initially equals $L$. Suppose $\Theta>0$ and the positive block-mass exponent is smaller. Choose $\sigma>0$ strictly between that exponent and $\Theta$. Then $L_+$ converges absolutely on $\Re s>\sigma$. The expression $L_+-L$ continues $L_-$ meromorphically there and is regular at every real point in that half-plane. The Laplace transform of a positive measure with finite abscissa of convergence is singular at its real abscissa: the Taylor series at a nearby real point to the right has nonnegative terms when evaluated at a real decrement, and monotone convergence across the abscissa would contradict its definition. Consequently $L_-$ also converges on $\Re s>\sigma$ (an abscissa of $-\infty$ is harmless). The difference would be holomorphic there despite a pole at some $w$ with $\Re w>\sigma$. Interchange the two signs for the same conclusion about the negative block masses. Both upper bounds follow from $|S(t)|\ll e^{\Theta t}$. If $\Theta=0$ boundedness settles both statements directly. Finally, $u\mapsto u_\pm$ is 1-Lipschitz and the weights sum to one, so replacing $S$ by $P=-S+O(1)$ interchanges signs and changes block masses by $O(1)$. This proves (1).

The [finite numerical check](check_sparse_observation.py) tests the quadrature comparison against exact integrals of complex modes, including a real conjugate pair that vanishes at every integer. Its spectrum is prescribed and finite.
