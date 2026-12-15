# The complementary-prime tail on the compact Gamma tests

The full auxiliary complementary-prime sum has a negative leading term on the specific polar-free detector used to recover the rational exterior abscissa. The sign persists after integrating over every compact log-translation window in that criterion. Its normalized size is governed by a value of Buchstab's function derivative series at a ratio selected by the Gamma density. [Fixed-ratio tail theorem](BuchstabTail.md) · [Gamma moments, PR #7931](https://github.com/mccorvie/riemann-masullo/pull/7931) · [Pinned moment theorem and test](https://github.com/phi9t/riemann-masullo/blob/ad47f74209fefe8c67c2407b8abd6f3f5047d078/research/prime-moments/GammaMoments.md)

## The test and the limit

Fix $0<A<B<\log 2$. Let $g_{\mathrm{box}}$ be the translated smooth probability density constructed by convolving the dyadic boxes in the moment theorem, with compact support in $(A,B)$. Use the bilateral Laplace transform $\widehat f(z)=\int e^{zt}f(t)\,dt$. Put
$$
 g=\partial(e^tg_{\mathrm{box}}(t)),\qquad
 H=(\partial^2-1/4)g,\qquad H_y(t)=H(t-y).
$$
Thus $\widehat H(z)=-z(z^2-1/4)\widehat g_{\mathrm{box}}(1+z)$ and $\widehat H(0)=\widehat H(\pm1/2)=0$. The transform of the probability density is strictly positive at every real argument, so $\widehat H(x)>0$ for $0<x<1/2$. The tilted box product is also nonzero throughout the closed centered critical strip. The primitive in the fixed-ratio tail theorem has the signed upper moment
$$
 \widehat g(1/2)=-\tfrac12\widehat g_{\mathrm{box}}(3/2)<0.
$$

Fix an integer $b\ge1$ and let $N\to\infty$. Set
$$
 Y_N=\lceil e^{12N+B+1}\rceil,\quad \ell_N=\log Y_N,\quad
 L_{N,b}=12N/b,\quad d=b-\tfrac12,\quad c_b=(12d)^{-1}.
$$
For $Y=Y_N$ and $Q=\prod_{p\le Y}p$, let $\mathcal E_Y(y)$ be the full complementary-prime sum on the coprime theta completion of $H_y$ in [the signed comparison](SignedComparison.md). Its average on the physical compact test is
$$
 \overline{\mathcal E}_{N,b}
    =\int_0^{L_{N,b}}\frac{b^N y^{N-1}e^{-by}}{(N-1)!}
                                \mathcal E_{Y_N}(y)\,dy .
$$
At each fixed $N$ this equals the complementary-prime sum formed after averaging the radial probe itself. Indeed the completion and the Gamma integral commute at every fixed spatial sample by the finite translate range and local finiteness of the theta sum. For the outer sum, the theta column at fixed $Q$ is the translate of one smooth column with faster than exponential decay toward negative log norm. Its weighted seminorms are bounded over the compact translate interval for this $N$. Absolute convergence of the outer prime-power sum therefore permits averaging it. Uniform estimates in $N$ will follow from the retained side of the formula.

For $\mathscr B(u)=\sum_{m\ge1}\omega'(m+u)$, with $\omega$ Buchstab's function, the signed limit is
$$
 \boxed{\quad
 \frac{\overline{\mathcal E}_{N,b}}
      {(Y_N/\ell_N^2)(b/d)^N}
    \ \longrightarrow\
    \tfrac12\widehat g_{\mathrm{box}}(3/2)\,\mathscr B(c_b)<0 .
 \quad}                                                          \tag{1}
$$
The scale in (1) includes the Gamma normalization and the upper bound for the sieve primes. The finite sharp-completion local trace has the opposite leading coefficient on the common aperture path.

## Uniform control over the translates

To justify taking the Gamma average, write $\ell=\log Y$, $j=g'-g/2$ and $K(v)=e^{v/2}j(v)$. Then $\int K=-\widehat g(1/2)$. For $u\ge0$ define
$$
 Z_Y(u)=\frac1Y\sum_{p\le Y}(\log p)\sum_{m\ge1}
       \int K(v)\,\omega'_{\mathrm{reg}}\bigl(u+(m\log p+v)/\ell\bigr)\,dv .
$$
Here $\omega'_{\mathrm{reg}}$ is the derivative away from the jump at 1 and the derivative break points. Their values at individual points do not change these integrals. The sifted-sum estimate in equation (2) of the [fixed-ratio proof](BuchstabTail.md), with the retained-to-complementary sign included, gives for $0\le y\le\ell-B-1$
$$
 \left|\frac{\ell^2\mathcal E_Y(y)}{Ye^{y/2}}-Z_Y(y/\ell)\right|
 \le C_H\left(\ell e^{-y}+\ell^{-1}+\ell^2/Y\right).             \tag{2}
$$
In detail, the atom contributes zero on the negative prime samples because $K'(-y-m\log p)=0$. The jump can see only $p^m\le e^{\ell-y-A}$. Chebyshev's bound for the sum of $\log p$ counts it at cost $O_H(\ell e^{-y})$ after normalization. The estimate $|\omega'_{\mathrm{reg}}(s)|\le C e^{-s}$ for $s\ge0$ follows from the factorial bounds in the fixed-ratio proof. Since
$$
 \sum_{m\ge1}e^{-m\log p/\ell}
       =(p^{1/\ell}-1)^{-1}\le\ell/\log p,
$$
the normalized sum of the $\ell^{-3}e^{-(y+m\log p)/\ell}$ errors is $O_H(\ell^{-1})$ using $\pi(Y)\ll Y/\ell$. All positive samples are those of $H_y$ and cost $O_H(e^{y/2})$. Subtracting $e^{t/2}$ on the negative side before summing the theta translates accounts for the full induced upper moment. It leaves $O_H(e^{-y/2}+e^{5y/2}Y^{-2})$ at the real place. Since $y\le\ell-B-1$, these last two contributions cost $O_H(\ell^2/Y)$ after normalization. This establishes (2) without an absolute-value exchange through the unsummed theta column.

The same geometric sum and $\pi(Y)\ll Y/\ell$ give $|Z_Y(u)|\le C_H$ for every $u\ge0$. On each compact $I\subset(0,1)$,
$$
 \sup_{u\in I}\left|Z_Y(u)-\left(\int K\right)\mathscr B(u)\right|
       \longrightarrow0 .                                         \tag{3}
$$
Indeed $p\le\sqrt Y$ costs $O_H(\ell\pi(\sqrt Y)/Y)$ uniformly. For larger $p$, the integrals in the $m$th summand are bounded by $C_H e^{-m/2}$. Fix $0<r<1$. For $\sqrt Y<p\le rY$ the normalized total is $O_H(r)$ by Chebyshev. On $rY<p\le Y$ and for each fixed $m$, the argument of $\omega'_{\mathrm{reg}}$ converges uniformly to $m+u$ for $u\in I$ and $v\in\operatorname{supp}K$. These compact limiting arguments avoid the integers, so uniform continuity applies. The ordinary prime number theorem gives normalized prime weight tending to $1-r$. Sum the integrable $m$-majorant and then let $r\downarrow0$. This proves (3), also giving continuity of $\mathscr B$ on $(0,1)$.

## Gamma averaging and the sign

Multiplication of the rate-$b$ Gamma density by $e^{y/2}$ equals $(b/d)^N$ times the rate-$d$ Gamma density with the same shape $N$. Under the latter probability, let $X_N$ denote the log translation. Its mean and variance are $N/d$ and $N/d^2$. Therefore $X_N/\ell_N\to c_b$ in probability. Also $\Pr(X_N>L_{N,b})\to0$, since $dL_{N,b}/N=12d/b\ge6$. The full translate range $0\le y\le L_{N,b}$ obeys $y\le\ell_N-B-1$.

The expected contribution of the jump error in (2), even before truncating, is bounded by
$$
 C_H\ell_N\,\mathbb E e^{-X_N}
       =C_H\ell_N\left(\frac d{d+1}\right)^N\longrightarrow0 .
$$
The remaining two errors tend uniformly to zero. Now choose a compact subinterval of $(0,1)$ containing $c_b$ in its interior. On this interval use (3) and continuity of $\mathscr B$. Outside it the global bound $|Z_{Y_N}|\le C_H$ and concentration control the expectation, including the missing Gamma tail. Thus the normalized expectation tends to $(\int K)\mathscr B(c_b)$, proving (1). The order of limits keeps $b$ fixed throughout this calculation.

Here $0<c_b\le1/6$. The $m=1$ term of $\mathscr B(c_b)$ is $-(1+c_b)^{-2}\le-36/49$. The factorial bounds for $\omega'$ give $\sum_{m\ge2}|\omega'(m+c_b)|\le(e-2)/2$. Thus the constant in (1) is strictly negative for the displayed detector with its fixed sign.

Finally set $T=\log M=(1+Y_N)^3$, and average the sharp, continuum-corrected columns at this single $Y_N,M,T$. The signed comparison gives their actual flat polar-free local trace as $-\overline{\mathcal E}_{N,b}+O(e^{-c\sqrt{Y_N}/\ell_N})$. The compact averaging density has total mass at most one, so its uniform translate error keeps the same bound. The positive leading trace and negative complementary sum concern these **completed** columns. The ordinary-prime criterion uses the **original** compact probe $F_{N,b}=\int H_y\,d\mathrm{Gamma}_{N,b}(y)$ on the truncated interval, and asks for the narrow-trace-plus-local scalar on that probe. The completion multiplies the Mellin transform by the coprime zeta factor and annihilates every nontrivial zero. Thus (1) rules out absorbing the completed complementary-prime sum into a negligible error on this actual averaging family. The estimate needed for the original narrow loss remains open.
