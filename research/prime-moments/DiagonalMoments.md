# A single sequence of compact signed prime averages

One sequence of arithmetic averages recovers the supremum of the centered real parts of the nontrivial zeta zeros. Its negative excursions alone suffice. The first version uses the compact probes of [PR #7931](https://github.com/mccorvie/riemann-masullo/pull/7931) at the parameter pairs $(N_b,b)$ with $N_b$ nearest to $b\log b$. A shorter translate interval gives the same result using only primes $p\le b$ in the $b$th observation. An independent lower estimate for these signed averages remains open.

## The arithmetic sequence

Take the fixed real $H\in C_c^\infty((A,B))$ of the [pinned Gamma moment construction](https://github.com/phi9t/riemann-masullo/blob/ad47f74209fefe8c67c2407b8abd6f3f5047d078/research/prime-moments/GammaMoments.md), with $0<A<B<\log2$. Its bilateral transform $h(z)=\int e^{zt}H(t)\,dt$ vanishes at $0,\pm1/2$ and is nonzero at every nontrivial centered zero $w=\rho-1/2$. Write $m_w$ for the multiplicity and $\Theta=\sup_w\Re w$. By conjugation and functional-equation symmetry $0\le\Theta\le1/2$.

For each integer $b\ge2$ let $N_b=\lfloor b\log b+1/2\rfloor$. With $N=N_b$ put
$$
 F_{N,b}(t)=\int_0^{12N/b}\frac{b^Ny^{N-1}e^{-by}}{(N-1)!}\,H(t-y)\,dy,
 \qquad \Pi_b=\sum_{p\le\exp(B+12N/b)}
                  \frac{\log p}{\sqrt p}\,F_{N,b}(\log p).
$$
For real $X\ge2$ set $A(X)=X^{-1}\sum_{2\le b\le X}\Pi_b$, with the sum over integers. Each $F_{N,b}$ is one compact smooth profile and has the same three zero moments. All prime bounds in $A(X)$ are at most $e^{B+3}X^{12}$. For $v_\pm=\max(0,\pm v)$ the result is
$$
 \boxed{\qquad
 \limsup_{X\to\infty}\frac{\log(1+A(X)_-)}{\log X}
 =\limsup_{X\to\infty}\frac{\log(1+A(X)_+)}{\log X}
 =\Theta .
 \qquad}                                                          \tag{1}
$$
The same limits hold along integer $X$. In particular, rational zeta RH is equivalent to $A(X)\ge-C_\epsilon X^\epsilon$ for every $\epsilon>0$ and every sufficiently large integer $X$. Under RH the averages are bounded. A uniform lower bound would therefore also be equivalent.

## Sampling on the diagonal

For $c_w=m_w h(w)$ let $S(y)=\sum_w c_w e^{wy}$. Rapid vertical decay and the classical $O(T\log(2+T))$ zero count give $\sum_w|c_w|(1+|w|)^j<\infty$ for each fixed $j$. Thus $S$ is real on the real axis and $|S^{(j)}(y)|\le C_{H,j}e^{y/2}$ for $y\ge0$. On the original positive-support translates, the all-zero explicit formula reads
$$
 P_1(y):=\sum_p(\log p)p^{-1/2}H(\log p-y)=-S(y)+R(y),
 \qquad R(y)=o_H(1),\qquad |R(y)|\le C_H .
$$
The real-place term tends to zero. The square contribution tends to $\tfrac12\int H=0$ by the prime number theorem, and the higher powers tend to zero absolutely. The polar contributions vanish exactly. Chebyshev's bound also gives $|P_1(y)|\le C_H e^{y/2}$. These statements keep the signs and the normalization of equations (2)–(5) in the pinned moment theorem.

Let $Y$ have Gamma distribution with shape $N_b$ and rate $b$. Write $t=\log b$, so $\mathbb EY=t+O(1/b)$ and $\operatorname{Var}(Y)=O((1+t)/b)$. Taylor's theorem and the displayed derivative bound give
$$
 |S(Y)-S(t)-(Y-t)S'(t)|\le C_H(Y-t)^2(e^{Y/2}+e^{t/2}).
$$
Multiplication of the Gamma density by $e^{y/2}$ changes its rate to $d=b-1/2$ with factor $(b/d)^{N_b}=O(\sqrt b)$. The tilted mean is $t+O((1+t)/b)$ and the tilted variance is $O((1+t)/b)$. Consequently
$$
  \mathbb ES(Y)=S(t)+O_H\big((1+t)/\sqrt b\big).
$$
The bounded $R(Y)$ tends to zero in mean as $Y\to\infty$ in probability. The compact truncation at $12N_b/b$ changes the expected first-prime row by $O_H((4e^{-3})^{N_b})$, by the exponential tail bound of PR #7931 applied to $|P_1(y)|\le C_He^{y/2}$. This proves $\Pi_b=-S(\log b)+o_H(1)$.

For $|\Re w|\le1/2$ the elementary integral comparison gives, uniformly in $w$ and real $X\ge2$,
$$
 \frac1X\sum_{2\le b\le X}b^w
       =\frac{X^w}{1+w}+O\big((1+|w|)X^{-1/2}\big).
$$
Indeed the derivative of $x^w$ has integral in absolute value at most $2|w|\sqrt X$ on $[1,X]$, and the incomplete last unit interval costs at most $\sqrt X$. The lower endpoint term is bounded since $\Re(1+w)\ge1/2$. Absolute summability with one power of $|w|$ and the Cesàro average of $o(1)$ now give
$$
 A(X)=-F(\log X)+o_H(1),\qquad
 F(t)=\sum_w d_we^{wt},\qquad d_w=\frac{m_wh(w)}{1+w}.          \tag{2}
$$
There is also an exact interpolation of the arithmetic side: on $m\le X<m+1$, $A(X)=(m/X)A(m)$. Alternatively, $|F'(t)|\le C_H e^{t/2}$ controls interpolation on the logarithmic mesh by $O(X^{-1/2})$.

## One-sided growth without a rightmost zero

The coefficients $d_w$ are nonzero and conjugate symmetric. The continuous counterpart of (2) has the upper bound $|F(t)|\le C_He^{\Theta t}$ and zero normalized mean:
$$
 \lim_{T\to\infty}T^{-1}\int_0^T e^{-\Theta t}F(t)\,dt=0.
$$
To see the mean, apply the elementary exponential integral to each nonreal $w$ and use $\sum|d_w|<\infty$. When $\Theta$ is unattained this mean still vanishes, and it supplies no lower bound by itself.

For $\Theta>0$, suppose the positive-part exponent of $F$ were less than $\Theta$. Choose $\sigma$ strictly between them, with $0<\sigma<\Theta$. For a sufficiently large $C$ the locally integrable function $G(t)=C e^{\sigma t}-F(t)$ is nonnegative on $[0,\infty)$. Its one-sided Laplace transform agrees initially for $\Re s>\Theta$ with
$$
  \frac C{s-\sigma}-\sum_w\frac{d_w}{s-w}.                     \tag{3}
$$
The sum continues meromorphically to the plane by local normal convergence off the discrete divisor. Each distinct site is a simple pole with nonzero residue, even at a multiple zero of zeta. Multiplicity is already in $d_w$. Each $w$ is nonreal, since the alternating eta series is positive for real uncentered $0<s<1$. Thus (3) is analytic at every real point of $(\sigma,\infty)$.

For completeness, a nonnegative Laplace integral with finite abscissa of convergence $a$ must be singular at the real point $a$. If it extended analytically to a disk about $a$, choose $s_1=a+\eta$ in that disk with Taylor radius greater than $2\eta$. At a real decrement $2\eta$, all terms in the expansion are nonnegative, since $(-1)^jG_{\mathrm{Lap}}^{(j)}(s_1)=\int_0^\infty t^jG(t)e^{-s_1t}dt$. Monotone convergence would then give a finite integral at $a-\eta$, a contradiction. This is the Laplace form of Landau's oscillation theorem. [Lay, Theorem 3](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/arXiv.Lay.pdf#page=4)

The abscissa for $G$ is at most $\Theta$. It cannot exceed $\sigma$, since (3) is analytic at every real point greater than $\sigma$ and agrees there by continuation wherever the Laplace integral converges. An abscissa of $-\infty$ gives the same implication. The integral would therefore be holomorphic throughout $\Re s>\sigma$, contradicting the pole in (3) at any zero with $\Re w>\sigma$. Such a zero exists by the definition of $\Theta$. Applying the argument also to $-F$ gives both one-sided exponents. If $\Theta=0$, boundedness proves (1) directly. Finally (2) interchanges the positive and negative parts, and its $o(1)$ error does not change either exponent.

## A compact version using primes through the index

Put $t_b=\log b-B-1$. Starting at any sufficiently large fixed $b_0$, use instead $N_b=\lfloor b t_b\rfloor$ and the physical cutoff
$$
 L_b=\frac{N_b}{b}\left(1+\frac{3}{\sqrt b}\right).
$$
Keep the same Gamma density and $H$ in the definition of $\Pi_b$. For large $b$, $B+L_b\le\log b$, so this finite observation uses only $p\le b$ and the average through $X$ only $p\le X$. The tests still have compact positive support and all three moments vanish.

The Taylor computation with $t=t_b$ is unchanged. To justify the shorter cutoff, under the tilted rate $d=b-1/2$ put $1+u=dL_b/N_b$. For all large $b$, $5/(2\sqrt b)\le u\le1/2$. The Gamma Chernoff bound and $u-\log(1+u)\ge u^2/(2(1+u))$ give
$$
 \Pr_d(Y>L_b)\le
       \exp[-N_b(u-\log(1+u))]\le e^{-2N_b/b}=O_B(b^{-2}).
$$
The prefactor in $\mathbb E_b[e^{Y/2}\mathbf1_{Y>L_b}]$ is $(b/d)^{N_b}=O_B(\sqrt b)$. Thus Chebyshev's bound on the prime row gives a compact-truncation error $O_H(b^{-3/2})$. Now $\Pi_b=-S(\log b-B-1)+o_H(1)$. Equation (2) gains only the nonvanishing factor $e^{-(B+1)w}$ in each $d_w$, and deleting the finitely many initial indices costs $O_H(1/X)$. Conjugate symmetry, summability, and the nonreal poles in (3) persist. This proves (1) for the shorter family with exactly the same $\Theta$. Neither version supplies the independent one-sided prime bound required to conclude rational RH.
