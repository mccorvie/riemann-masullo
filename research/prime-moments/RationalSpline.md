# An unaveraged prime detector with rational spline weights

One fixed spline gives a signed observation at each integer $n\ge2$ using ordinary primes through $n$. Put
$$
 A_n=\frac1{\sqrt n}\sum_{p\le n}(\log p)K(p/n),\qquad
 \Theta=\sup_\rho(\Re\rho-1/2),\qquad v_\pm=\max(0,\pm v),
$$
where $\rho$ ranges over the nontrivial rational zeta zeros. Every weight $K(p/n)$ is rational, and
$$
 \limsup_{n\to\infty}\frac{\log(1+(A_n)_-)}{\log n}
 =\limsup_{n\to\infty}\frac{\log(1+(A_n)_+)}{\log n}=\Theta.       \tag{1}
$$
Consequently rational RH is equivalent to $A_n\ge-C_\epsilon n^\epsilon$ for every $\epsilon>0$ and all sufficiently large integers $n$. Under RH the observations are bounded. An independent proof of this lower bound remains open.

## Construction and support

Set $a=33/32$, $D=u\,d/du$, $Sf(u)=f(u/a)$ and
$$
 F(u)=\frac{u(u-1)_+^{14}}{14!},\qquad Q(s)=s^2(s-1/2)(s-1)^2,\qquad
 G(u)=\left[\prod_{j=1}^{15}(I-a^j S)F\right](a^{15}u),\qquad K=Q(-D)G.
$$
The knots are $a^{-15},a^{-14},\ldots,1$. Above the last knot the difference product kills each monomial $u^j$, $1\le j\le15$, through its $j$th factor. Below the first knot every translate vanishes. The truncated power $F$ is $C^{13}$, so $K$ is $C^8$, vanishes at both endpoints, and has rational polynomial pieces.

Direct integration for $\Re s<-15$ gives the transform of $F$ as $(-1)^{15}/\prod_{j=1}^{15}(s+j)$. Dilation and integration by parts, followed by continuation, give the entire function
$$
 M(s)=\int_0^\infty K(u)u^{s-1}du
      =Q(s)a^{-15s}\prod_{j=1}^{15}\frac{a^{s+j}-1}{s+j}.           \tag{2}
$$
Each quotient has a removable value at $-j$ and is nonzero on $0\le\Re s\le1$. In this strip the only zeros of $M$ are the double zeros at $0,1$ and the simple zero at $1/2$. In particular $M(\rho)\ne0$ at every nontrivial zero, since $\zeta(s)\ne0$ for real $0<s<1$ by the alternating eta series.

The log profile $f_n(t)=n^{-1/2}e^{t/2}K(e^t/n)$ has centered transform $n^z M(z+1/2)$. Its support is $[\log(n/a^{15}),\log n]$, strictly above zero even for $n=2$, since $a^{16}<e^{1/2}<2$. Both polar moments vanish doubly. Its compact primitive for $\partial_t^2-1/4$ therefore also has both polar moments zero. [Polar conventions and compact primitive](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/signed-comparison/SignedComparison.md)

## Signed height truncation

Define the finite prime-power correction and real-place integral
$$
 R_n=n^{-1/2}\sum_{\substack{j\ge2\\p^j\le n}}(\log p)K(p^j/n),
 \qquad W_n=n^{-1/2}\int_{a^{-15}}^1\frac{K(u)}{u(1-(nu)^{-2})}\,du .
$$
For every integer $n\ge2$ and real $T\ge2$,
$$
 \boxed{\left| A_n+R_n+W_n+
   \sum_{|\Im\rho|\le T}m_\rho\,n^{\rho-1/2}M(\rho)\right|
     \le 12\cdot3^{15}\sqrt n\,T^{-8}.}                             \tag{3}
$$
The sum is over distinct zero sites with their multiplicities. The positive-support explicit formula gives $A_n+R_n+W_n=-\sum_\rho m_\rho n^{\rho-1/2}M(\rho)$. In the real-place integral substitute $u=e^t/n$ into the density $e^{-t/2}/(1-e^{-2t})$. At every prime sample $p^{-j/2}f_n(j\log p)=n^{-1/2}K(p^j/n)$. Smooth compact mollification extends the formula to this spline. For each fixed $n$, the mollified profiles remain supported above zero, their transforms gain a uniformly bounded factor on the zero strip, and the zero sum is absolutely convergent by the following estimate. [Signed explicit formula, equation (8)](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/signed-comparison/SignedComparison.md)

The real-place term has a definite sign for this detector. Since $na^{-15}>1$, its geometric expansion and $M(0)=0$ give
$$
 W_n=n^{-1/2}\sum_{j\ge1}n^{-2j}M(-2j)<0,\qquad W_n=O_K(n^{-5/2}).
$$
Every real box quotient in (2) is positive, including its removable value $\log a$, while $Q(-2j)<0$. The size estimate follows by subtracting the constant from the integrand and using its uniformly bounded denominator for $n\ge2$.

Write $\rho=\beta+i\gamma$. For $|\gamma|\ge1$, the factors in (2) give $|a^{\rho+j}-1|<3$, $|\rho+j|\ge|\gamma|$, and $|Q(\rho)|\le 2^{5/2}|\gamma|^5$. Thus $|M(\rho)|\le2^{5/2}3^{15}|\gamma|^{-10}$. The paired Hadamard product of the even function $z\mapsto\xi(1/2+z)$ gives
$$
 \sum_\rho \frac{m_\rho}{4+\gamma^2}
 \le\sum_\rho m_\rho\Re\frac1{2-\rho}
 =\frac{\xi'(2)}{\xi(2)}
 =\frac32-\frac{\log\pi+\gamma_E}{2}+\frac{\zeta'(2)}{\zeta(2)}<1 .
$$
The first inequality follows from $1<2-\beta<2$. For the last use $\log\pi>1$, $\gamma_E>0$, and $\zeta'(2)<0$. For $|\gamma|>T\ge2$, one has $|\gamma|^{-10}\le 2T^{-8}/(4+\gamma^2)$. Multiplication by $|n^{\rho-1/2}|\le\sqrt n$ and $2^{7/2}<12$ give (3) without a verified-zero table. [Completed zeta](https://dlmf.nist.gov/25.4)

## The one-sided exponent

Extend the definitions of $A_n,R_n$ to real $x\ge1$. For $\Re z>1/2$, substitution $u=p^j/x$ and absolute convergence of the Euler series give
$$
 \int_1^\infty(A_x+R_x)x^{-z-1}dx
   =M(s)\frac{-\zeta'(s)}{\zeta(s)},\qquad s=z+1/2 .
$$
The upper limit $p^j$ after substitution contains the full support of $K$. Chebyshev's bound gives $R_x=O_K(1)$: squares cost $O_K(1)$ and higher powers cost $O_K(x^{-1/6}\log x)$. Thus the Mellin transform of $R_x$ is holomorphic on $\Re z>0$. The transform of $A_x$ has residue $-m_\rho M(\rho)$ at every site $z=\rho-1/2$ in that half-plane. Its apparent pole at $s=1$ is removed by (2). It is analytic at every real $z>0$.

Differentiating the compact prime weight and applying Chebyshev gives $A'_x=O_K(x^{-1/2})$. The endpoint derivatives vanish, so this holds across primes and spline knots. If either one-sided exponent along integers were below $\Theta>0$, choose $0<\sigma<\Theta$ strictly above that exponent. Integer interpolation gives a nonnegative function $Cx^\sigma+A_x$ or $Cx^\sigma-A_x$ on $x\ge1$. Its Mellin transform is regular at each real $z>\sigma$, so Landau's real-singularity argument gives convergence throughout $\Re z>\sigma$. This contradicts a nonzero residue in that half-plane. Finally the absolutely convergent zero sum, bounded $R_n$ and $W_n=O_K(n^{-1/2})$ give $A_n=O_K(n^\Theta)$, proving (1) for both signs, including $\Theta=0$. [One-sided Landau argument](DiagonalMoments.md)

The same test also satisfies the [prescribed-window conclusion](WindowOscillation.md). If $a_*=\Re\rho-1/2>0$ for any zero, every sufficiently large $X$ has integers of each sign between $\lfloor Xe^{-L}\rfloor$ and $\lfloor Xe^L\rfloor$, $L=\tfrac12\log(1+\log X)$, with $|A_n|\ge c_{\rho,K}n^{a_*}$. The proof there applies to the absolutely summable coefficients $m_\rho M(\rho)$ and the bounded real-place and prime-power corrections. The derivative bound above transfers the real cutoff to its integer part with an $O_K(n^{-1/2})$ error.

The [reproducible check](check_rational_spline.py) verifies knot matching and the three vanished moments by exact arithmetic, and tests the real-place sign and the signed Mellin residue at a zeta zero with high precision.
