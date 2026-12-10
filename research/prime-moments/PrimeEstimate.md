# The prime kernel of the diagonal average

Write $h(z)=\int e^{zv}H(v)\,dv$, where $0\ne H\in C_c^\infty((A,B))$ is real, $0<A<B<\log 2$, and $h(-1/2)=h(0)=h(1/2)=0$. Let $A(X)$ be either compact Gamma average of [DiagonalMoments.md](DiagonalMoments.md). Put $C=0$ for the original cutoff and $C=B+1$ for the cutoff using only primes through the index. For the second cutoff start at the fixed sufficiently large $b_0$ of that construction. The results below give the size of each sign separately, an unconditional lower bound for the pinned detector, and the precise information lost by a short-interval approximation.

## The individual prime weights

Let $W_X(p)=X^{-1}\sum_{b\le X}F_b(\log p)$ use exactly the Gamma profile and physical cutoff of the selected family. Thus $A(X)=\sum_p(\log p)p^{-1/2}W_X(p)$. Define
$$
 K(v)=e^v\int_v^\infty e^{-u}H(u)\,du .
$$
The replacement holds in weighted total variation, uniformly for real $X\ge 3$:
$$
 \sum_p\frac{\log p}{\sqrt p}
 \left|W_X(p)-K(\log(p/X)+C)\right|
 \ll_H \frac{1+\log X}{\sqrt X}.                                      \tag{1}
$$

To prove (1), choose arbitrary real $|a_p|\le1$ and put $P_a(y)=\sum_p a_p(\log p)p^{-1/2}H(\log p-y)$. Chebyshev's estimate gives $|P_a^{(j)}(y)|\ll_{H,j}e^{y/2}$ for $j=0,1,2$ on $y\ge0$, uniformly in $a$. The terms have $e^{y+A}\le p\le e^{y+B}$. With $t_b=\log b-C$, the shape-$N_b$, rate-$b$ Gamma variable $Y$ has mean $t_b+O(1/b)$ and variance $O((1+t_b)/b)$. Taylor expansion at $t_b$ has quadratic remainder bounded by
$$
 C_H(Y-t_b)^2(e^{Y/2}+e^{t_b/2}).
$$
Multiplication by $e^{Y/2}$ changes the rate to $b-1/2$ with prefactor $O_H(\sqrt b)$. The tilted variance is $O((1+t_b)/b)$ and the tilted mean differs from $t_b$ by $O((1+t_b)/b)$. The expectation therefore differs from $P_a(t_b)$ by $O_H((1+\log b)/\sqrt b)$. The Gamma tail estimates in the diagonal construction apply to the common majorant $C_H e^{y/2}$. They cost $O_H((4e^{-3})^{N_b})$ for the original cutoff and $O_H(b^{-3/2})$ for the shorter cutoff.

The sum of $P_a(\log b-C)$ divided by $X$ differs from $X^{-1}\int_0^X P_a(\log u-C)\,du$ by $O_H(X^{-1/2})$. Its derivative as a function of $u$ is $O_H(u^{-1/2})$ for large $u$, and the finite initial interval costs $O_H(1/X)$. Integrating each prime separately gives $K(\log(p/X)+C)$. The preceding error estimates are independent of $a$. Taking each $a_p$ to be the sign of the difference of the two weights proves (1). The argument also works for a locally finite positive log-weighted counting measure on integers with cumulative mass $O(x)$.

The transform and the separate sign masses are
$$
 \int_{\mathbb R}e^{zv}K(v)\,dv=\frac{h(z)}{1+z}
      \quad(\Re z>-1),\qquad
 \sum_p\frac{\log p}{\sqrt p}\,(W_X(p))_\pm
   =c_{H,C}\sqrt X+o_H(\sqrt X),                                    \tag{2}
$$
where
$$
 c_{H,C}=\frac{e^{-C/2}}2\int_{\mathbb R}e^{v/2}|K(v)|\,dv>0,
 \qquad s_\pm=\max(0,\pm s).
$$
The transform follows by Fubini. The kernel vanishes for $v\ge B$ and equals $e^v h(-1)$ for $v\le A$. Scaling the prime number theorem on compact multiplicative intervals gives the sign masses for $K$ with coefficients $e^{-C/2}\int e^{v/2}K_\pm(v)\,dv$. The range $p\le rX$ has size $O_H(r^{3/2}\sqrt X)$ by Chebyshev, so one can let $r\downarrow0$. The positive and negative coefficients agree by $h(1/2)=0$. From $K'=K-H$ the kernel is nonzero. The positive-part and negative-part maps are 1-Lipschitz, so (1) gives (2) for the actual compact weights. [Prime number theorem](https://dlmf.nist.gov/27.12)

In fact $K$ has at least three sign changes. If it had $j\le2$, choose transition points $t_1,\ldots,t_j$. With the appropriate overall sign, $e^{-v/2}\prod_{i=1}^j(e^{v/2}-e^{t_i/2})K(v)$ would be nonnegative and positive on an interval. Its integral is zero by the three transform values at $-1/2,0,1/2$. More generally the same argument applies to any nonzero continuous kernel integrable against all three exponentials and annihilating these moments. In particular any fixed nonzero compactly supported positive measure of translates preserves the three vanished moments and the obstruction. Its convolution with $K$ is nonzero since the transform of the measure is positive on the real axis. Formula (2) quantifies the loss when only the negative prime weights are retained in a lower estimate.

There is also a direct formula in terms of the ordinary prime counting discrepancy $E(u)=\vartheta(u)-u$. With $v=\log(u/X)+C$, the continuum contribution vanishes by $h(1/2)=0$, and Stieltjes integration by parts in (1) gives
$$
 A(X)=\int_0^{e^{B-C}X} E(u)u^{-3/2}\big[H(v)-K(v)/2\big]\,du
       +O_H((1+\log X)/\sqrt X).
$$
The boundary terms vanish because $K$ has compact support on the right and is $O_H(u/X)$ at zero. On $u\le\sqrt X$ the integral is $O_H(X^{-1/4})$ by Chebyshev. On the remaining range the standard Vinogradov–Korobov prime number theorem remainder gives
$|A(X)|\ll_H\sqrt X\exp[-c_H(\log X)^{3/5}(\log\log X)^{-1/5}]$.
The next estimate also uses the stronger vertical decay of the particular detector. [Prime number theorem error, equation 27.12.6](https://dlmf.nist.gov/27.12.E6)

## A bound for the pinned dyadic-box detector

For the particular $H$ built from box lengths $\ell 2^{-j}$ in [GammaMoments.md](GammaMoments.md), there is $c_H>0$ such that
$$
 |A(X)|\ll_H \sqrt X\exp\!\left\{-c_H
       \frac{(\log X)^{3/4}}{(\log\log X)^{1/4}}\right\}
       \qquad (X\ \text{sufficiently large}).                         \tag{3}
$$
This estimate uses the unconditional zeta zero-free region. The exponent of $X$ on its right still tends to $1/2$.

Indeed, uniformly for $|\Re z|\le1/2$, the tilted transform of the $j$th box has modulus at most
$$
 e^{3\ell 2^{-j}/2}\min\!\left(1,\frac{2^{j+1}}{\ell|1+z|}\right).
$$
For $|\Im z|=T$ large, retain the first $\lfloor(\log T)/(2\log 2)\rfloor$ factors. Their product is $O_H(\exp(-c(\log T)^2))$, including the product of the remaining exponential prefactors. Translation and the polynomial $-z(z^2-1/4)$ preserve this bound with a smaller $c$. The same estimate holds for $h((z-1/2)/2)$. Counting multiplicities, $N(T)\ll T\log(2+T)$ shows that the tail sum of either coefficient above height $T$ is $O_H(\exp(-c'(\log T)^2))$, by summing on dyadic height intervals.

Write $w=\rho-1/2$, $t=\log X$. The diagonal formula gives
$A(X)=-\sum_w m_w e^{-Cw}h(w)e^{wt}/(1+w)+o_H(1)$.
Up to height $T$, the Vinogradov–Korobov region saves a factor
$\exp\{-c t/[(\log T)^{2/3}(\log\log T)^{1/3}]\}$ relative to $e^{t/2}$. The finitely many low zeros have a fixed positive distance from $\Re\rho=1$. Above height $T$ the coefficient tail supplies $\exp(-c'(\log T)^2)$. Taking $\log T=t^{3/8}(\log t)^{-1/8}$ proves (3). [Mossinghoff, Trudgian and Yang, Theorem 1.1](https://doi.org/10.1007/s40993-023-00498-y) · [Riemann–von Mangoldt count](https://dlmf.nist.gov/25.10)

## How fast the square term can decay

For $P_{k,H}(y)=\sum_p(\log p)p^{-k/2}H(k\log p-y)$, let $G(v)=e^{-v/2}H(2v)$. Direct substitution gives
$$
 e^{y/4}P_{2,H}(y)=P_{1,G}(y/2),\qquad
 \widehat G(z)=\tfrac12 h((z-1/2)/2).
$$
Both polar moments of $G$ vanish. Its own square term is bounded by Chebyshev, and its real-place and higher-power terms are bounded as in the original explicit formula. Consequently
$$
 e^{y/4}P_{2,H}(y)=-\tfrac12\sum_w m_w h((w-1/2)/2)e^{wy/2}+O_H(1). \tag{4}
$$
The height split used in (3) gives the unconditional
$$
 P_{2,H}(y)\ll_H
 \exp\!\left\{-c_H\,y^{3/4}(\log y)^{-1/4}\right\}
 \quad (y\ \text{sufficiently large}).
$$
For the pinned seed $h((w-1/2)/2)\ne0$ at every nontrivial zero. The tilted box product has no zeros in this strip, and its polynomial factor vanishes only at the three real moments. The one-sided Landau argument of the diagonal theorem applies to (4), with sites $w/2$. For either sign,
$$
 \limsup_{y\to\infty}
 \frac{\log(1+(e^{y/4}P_{2,H}(y))_\pm)}{y}=\frac{\Theta}{2},
 \qquad \Theta=\sup_w\Re w.                                         \tag{5}
$$
In detail the Laplace transform of the zero sum has normally convergent partial fractions away from the discrete sites, with nonzero residue at each site and no real pole. A one-sided exponent smaller than $\Theta/2$, when $\Theta>0$, would make a nonnegative majorant minus the sum have Laplace abscissa below one of these poles by Landau's theorem. The bounded error in (4) preserves every positive growth exponent. At $\Theta=0$ the absolute summability in (4) gives (5) immediately. Thus the one-sided square-row estimate $P_{2,H}(y)\ge-C_\epsilon e^{(-1/4+\epsilon)y}$ for every $\epsilon>0$ is already equivalent to rational RH.

## Positive integer measures with accurate short intervals

For each $0<\sigma<1/2$ there is a set $E$ of distinct integers, with the ordinary weights $\log n$, whose counting function $\vartheta_E(x)=\sum_{n\in E,\ n\le x}\log n$ obeys all the interval estimates
$$
 \vartheta_E(x+d)-\vartheta_E(x)
   =d+O\!\left(d x^{\sigma-1/2}+\log(x+d)\right)
       \quad(x\ge x_0,\ d>0).                                      \tag{6}
$$
Its actual compact diagonal observations, with $E$ in place of the primes in both cutoffs, satisfy
$$
 A_E(X)=\eta\Re\!\left[
    \frac{e^{-Cw}h(w)}{1+w}X^w\right]
       +O_H((1+\log X)/\sqrt X),
 \quad w=\sigma+i\tau,\quad 0<\eta\le\tfrac12 .                     \tag{7}
$$
Choose $\tau>0$ with $h(w)\ne0$. For the pinned seed every $\tau>0$ works. In particular the limsup and liminf of $X^{-\sigma}A_E(X)$, also on integer $X$, are the positive and negative moduli of the coefficient in (7).

Here is a construction. Set $\delta=1/2-\sigma$, and for an integer $x_0$ large enough define
$$
 M(x)=\int_{x_0}^x\frac{1+\eta u^{-\delta}\cos(\tau\log u)}{\log u}\,du .
$$
Put $n\in E$ exactly when $\lfloor M(n)\rfloor-\lfloor M(n-1)\rfloor=1$, for integers $n>x_0$. The increments are positive and less than one, so the counting function of $E$ equals $M(x)+O(1)$ for every real $x\ge x_0$. Partial summation over any interval gives its $\log n$-weighted mass as the integral of $1+\eta u^{-\delta}\cos(\tau\log u)$ plus $O(\log(x+d))$. This proves (6).

Apply partial summation to the smooth weight $u^{-1/2}H(\log u-y)$. Its derivative has $L^1(du)$ norm $O_H(e^{-y/2})$, and on the support $\log u=O_H(1+y)$. For large $y$,
$$
 P_{1,H,E}(y)=e^{y/2}h(1/2)+\eta\Re(e^{wy}h(w))
                     +O_H((1+y)e^{-y/2}).
$$
The first term vanishes. The measure obeys the Chebyshev hypothesis of (1), so averaging this identity at $y=\log u-C$ gives (7) with the stated absolute error, including both physical Gamma cutoffs. Integers nearest the maximizing or minimizing real $X$ have relative error $O(1/X)$, which preserves the limiting phases. The same partial summation, now on $u\asymp e^{y/2}$, gives
$$
 P_{2,H,E}(y)=\tfrac{\eta}{2}\Re\!\left[
 e^{(-\delta+i\tau)y/2}h((-\delta+i\tau)/2)\right]
     +O_H((1+y)e^{-y/2}).
$$
Its continuous main term $\tfrac12 h(0)$ vanishes. The higher-power bound $O_H((1+y)^2e^{-y/6})$ from the compact-support counting argument applies to this integer set as well.

Thus (6), positive unit counting weights, and a square correction tending to zero coexist with a prescribed power-size negative excursion. The model concerns the logical strength of these estimates for integer measures. The independent lower estimate for the ordinary primes still requires additional arithmetic information.

## Perturbing weights on the ordinary primes

The effect of the oscillating density can also be isolated on the ordinary prime support. Fix $0<\sigma<1/2$, $\delta=1/2-\sigma$ and $0<\eta\le1/2$. Choose $\tau>0$ smaller than the least positive ordinate of a nontrivial zero and put $w=\sigma+i\tau$. For the pinned detector, $h(w)\ne0$. Replace each $\log p$ by the positive weight $\log p\,(1+\eta p^{-\delta}\cos(\tau\log p))$, writing $A_*(X)$ for the resulting average. On every interval $(x,x+d]$ the total variation of this perturbation is at most $\eta x^{-\delta}(\vartheta(x+d)-\vartheta(x))$. Nevertheless, for either sign,
$$
 \limsup_{X\to\infty}\frac{\log(1+(A_*(X))_\pm)}{\log X}
       =\max(\Theta,\sigma).                                          \tag{8}
$$

Indeed scale the ordinary prime number theorem on the fixed multiplicative support of $H(\log p-y)$. The perturbation of the translated row is
$\eta\Re(e^{wy}h(w))+o_H(e^{\sigma y})$. Its actual compact average, by the comparison in (1), is
$$
 A_*(X)-A(X)=\eta\Re\!\left[
       \frac{e^{-Cw}h(w)}{1+w}X^w\right]+o_H(X^\sigma).
$$
When $\Theta>\sigma$, the original excursions of both signs dominate this difference. When $\Theta<\sigma$, the displayed nonzero sinusoid dominates $A(X)=O_H(X^\Theta)$. If $\Theta=\sigma$, divide by $X^\sigma$ and put $t=\log X$. Dominated convergence discards the original terms strictly to the left of $\Re w=\sigma$. The remaining series and the new sinusoid form an absolutely convergent trigonometric series with mean zero. Its mean square is the sum of the squared moduli of the Fourier coefficients, and the new coefficient at $\tau$ is nonzero since $\tau$ is below the first zero ordinate. A bounded real function with these means exceeds a fixed positive number and falls below its negative on unbounded sequences, by $f^2\le\|f\|_\infty |f|$ and $2f_\pm=|f|\pm f$. This proves (8), also along integer $X$ by the exact interpolation of the compact averages.

The [finite check](check_prime_estimate.py) uses a four-bump smooth profile with the same three vanished moments. At $X=2{,}000{,}000$ the two effective-kernel prime masses divided by $\sqrt X$ were $0.03597897$ and $0.03633257$, compared with $c_{H,C}=0.03620558$. Kernel inversion and the square-to-first-row identity agreed within $4.7\cdot10^{-15}$ and $2.8\cdot10^{-16}$. At two selected integer cutoffs the rounded effective-kernel sums were $0.54982669$ and $-0.60412369$, compared with $0.54979065$ and $-0.60412752$ from the leading term of (7). These computations check finite effective kernels and prime rows. The passage to the literal compact Gamma average is supplied by (1).
