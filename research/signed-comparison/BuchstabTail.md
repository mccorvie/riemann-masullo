# Signed asymptotic of the full complementary-prime tail

Fix $0<a<b$, $g\in C_c^\infty((a,b))$, $k=g''-g/4$ and $k_y(t)=k(t-y)$. Put $\ell=\log Y$, $Q=\prod_{p\le Y}p$ and $y=\lambda\ell$ for any fixed $0<\lambda<1$. Let $h_Q$ be the limiting coprime theta column of $k_y$ and $G_M$ its sharp continuum-corrected finite version. The [signed comparison](SignedComparison.md) expresses the flat polar-free local trace as the negative of
$$
 \mathcal E_Y(y)=\sum_{p>Y}(\log p)\sum_{m\ge1}p^{-m/2}h_Q(-m\log p)
$$
up to an exponentially small aperture error. This note evaluates the **full** sum, including all prime powers and the signed cancellation inside each theta sample.

Let $\omega$ denote Buchstab's function, zero on $u<1$, with $u\omega(u)=1+\int_0^{u-1}\omega(v)dv$ for $u\ge1$. Write $H_g(z)=\int e^{zt}g(t)dt$. Then
$$
 \boxed{\displaystyle
 \lim_{Y\to\infty}\frac{(\log Y)^2}{Y e^{y/2}}\,\mathcal E_Y(y)
 =-H_g(1/2)\,\mathscr B(\lambda),\qquad
 \mathscr B(\lambda)=\sum_{m\ge1}\omega'(m+\lambda)<0.}                 \tag{1}
$$
The corresponding normalized intrinsic flat trace of $G_M$ tends to $H_g(1/2)\mathscr B(\lambda)$ on the path of [the local comparison](SignedComparison.md). The sign in (1) makes the complementary distribution eventually positive whenever $g\ge0$ is nonzero. For $Y=e^{2y}$ its growth is a positive constant times $e^{5y/2}/y^2$. Thus treating the whole complementary-prime sum as a decaying Abel error fails on this path. For a nonzero upper primitive moment, the [adaptive-endpoint theorem](AdaptiveEndpoint.md) also treats ratios tending to zero or one on an arbitrary admissible single-endpoint path. The theorem evaluates the auxiliary arithmetic completion. The narrower global spectral trace still requires its own comparison.

## A smooth estimate for sifted integers

Put $j=g'-g/2$, $F(v)=e^{v/2}j(v)$ and
$$
 J_\ell(A)=\sum_{(n,Q)=1}\frac{F'(\log n-A)}{n}.
$$
Then $F'(v)=e^{v/2}k(v)$ and $h_Q(t)=e^{(y-t)/2}J_\ell(y-t)$. Denote by $\omega'_{\mathrm{reg}}$ the ordinary derivative away from the finitely many break points in each bounded interval. Assigning values at the break points does not change the integrals below. Uniformly for every $A\ge0$ and large $Y$,
$$
 J_\ell(A)=F'(-A)-\ell^{-1}F(\ell-A)
 -\ell^{-2}\int F(v)\omega'_{\mathrm{reg}}\big((A+v)/\ell\big)dv
 +O_F(\ell^{-3}e^{-A/\ell}).                                          \tag{2}
$$
The second term is the jump at $u=1$. Retaining the regular derivative gives the leading term in (1). [Classical Buchstab decomposition and rough-number estimates](https://pure.mpg.de/rest/items/item_3579850_1/component/file_3579852/content)

To prove (2), let $\mu=\sum_{(n,Q)=1}n^{-1}\delta_{\log n}$. Its locally finite convolution exponential is
$$
 \mu=\exp_*\nu,\qquad \nu=\sum_{p>Y,\,j\ge1}(j p^j)^{-1}\delta_{j\log p}.
$$
This is the Euler product of the reciprocal-weighted prime-power measures. Define $\nu_c(dv)=1_{v>\ell}dv/v$. For every $K>0$ the cumulative distribution discrepancy obeys $\sup_{v\ge0}|(\nu-\nu_c)([0,v])|=O_K(\ell^{-K})$. Terms $j\ge2$ cost $O(1/Y)$. Partial summation of the prime number theorem with de la Vallée Poussin remainder compares the remaining prime harmonic sum with $\int_Y^{e^v}dx/(x\log x)$ uniformly up to infinity. [Prime number theorem remainder, Appendix A](https://jep.centre-mersenne.org/item/10.5802/jep.317.pdf#page=36)

Fix a sufficiently large absolute $D$. For $A\le D\ell\log\ell$, truncate $\nu,\nu_c$ to $[0,B]$ with $B=D\ell\log\ell+b+1$. This leaves the two convolution exponentials on the support of $F'(\cdot-A)$ unchanged. Their difference is $(\nu-\nu_c)*\int_0^1\exp_*(t\nu+(1-t)\nu_c)dt$ for the truncated measures. The total mass in the integral factor is $O_D(\log\ell)$, since $\nu_c[0,B]=\log(B/\ell)$ and the cumulative discrepancy is small. Integrating by parts against any translate of $F'$ costs at most $\|F''\|_1$ times the uniform cumulative discrepancy. Taking $K>D+5$ makes the replacement error $O_F(\ell^{-3}e^{-A/\ell})$ on this range.

The continuous exponential is exactly $\exp_*\nu_c=\delta_0+\ell^{-1}\omega(v/\ell)dv$. Indeed multiplying the convolution exponential by its coordinate gives $v\exp_*\nu_c=(v\nu_c)*\exp_*\nu_c$ as measures. The atom and the resulting recursion give Buchstab's equation above. Integrating $F'(v-A)$ against this density by parts gives the displayed jump and the regular derivative term in (2).

For the remaining range, let $N_Q(x)=\#\{n\le x:(n,Q)=1\}$ and $d_Q=\prod_{p\le Y}(1-1/p)$. Finite Möbius inversion and $|\lfloor u\rfloor-u|\le\min(1,u)$ give
$$
 |N_Q(x)-d_Q x|\le x^\sigma\prod_{p\le Y}(1+p^{-\sigma}),\qquad 0\le\sigma\le1.
$$
At $\sigma=1-2/\ell$ the product is $O(\ell^{C})$, by the prime harmonic sum estimate. The contribution of $d_Q dx$ to $J_\ell(A)$ is zero because $\int F'=0$. Partial summation on $x\asymp_F e^A$ with weight $x^{-1}F'(\log x-A)$ therefore gives $J_\ell(A)=O_F(\ell^C e^{-2A/\ell})$. The regular derivative of $\omega$ decays faster than every fixed exponential, as proved below. For $A>D\ell\log\ell$ the jump and atom are absent, and both this estimate and the regular derivative integral are $O_F(\ell^{-3}e^{-A/\ell})$ after enlarging $D$. This proves (2) for every $A$.

## Summing the retained prime powers

Write $C^-(Y,y)=\sum_{p\le Y}(\log p)\sum_{m\ge1}p^{-m/2}h_Q(-m\log p)$. Each weighted sample is exactly $e^{y/2}J_\ell(y+m\log p)$. In (2) the atom vanishes. The sum of the jump terms before the common factor $e^{y/2}$ is $O_g(Y^{1-\lambda}/\ell)$. Indeed these prime powers satisfy $m\log p=(1-\lambda)\ell+O_g(1)$, and the sum of $\log p$ over all of them is at most the Chebyshev function $\psi(C_gY^{1-\lambda})=O_g(Y^{1-\lambda})$. The total of the errors in (2) is $O_g(Y e^{y/2}/\ell^3)$. For $p>\sqrt Y$ the sum of $e^{-m\log p/\ell}$ is bounded. For smaller bases it is at most $\ell/\log p$, and $\ell\pi(\sqrt Y)=O(\sqrt Y)$. These bounds include all exponents $m$ without interchanging absolute values through the defining theta sum.

For each $0<r<1$, uniformly over $rY\le p\le Y$ and bounded $v$, and for each fixed $m$, one has $(y+m\log p+v)/\ell\to\lambda+m$. This stays off all integer break points. The regular derivative is bounded there by a summable sequence $O(e^{-m/2})$ for all large $Y$ and all $m$ on $p>\sqrt Y$. The same estimate summed over $p\le\sqrt Y$ costs $O(\ell\pi(\sqrt Y))$, using instead $O(e^{-m\log p/\ell})$. The prime number theorem gives $\sum_{rY<p\le Y}\log p=(1-r+o(1))Y$ and Chebyshev bounds the omitted portion $\sqrt Y<p\le rY$ by $O(rY)$. First passing to the limit and then taking $r\downarrow0$ gives
$$
 \frac{\ell^2 C^-(Y,y)}{Y e^{y/2}}\ \longrightarrow\ -\left(\int F\right)\sum_{m\ge1}\omega'(m+\lambda)
 =H_g(1/2)\mathscr B(\lambda).
$$
Here $\int F=-H_g(1/2)$ by integration by parts. The $m=1$ term agrees with the independent [two-prime computation](FirstPower.md), since $\omega'(1+\lambda)=-(1+\lambda)^{-2}$.

The full retained positive samples are those of $k_y$ and cost $O_g(e^{y/2})$ by partial summation of $\psi(x)\ll x$. Equation (11) of [the signed comparison](SignedComparison.md) bounds $W(h_Q)-P_+(h_Q)-W(k_y)$ by $O_g(e^{5y/2}Y^{-2})$, and $W(k_y)=O_g(e^{-y/2})$. These terms vanish after the normalization in (1). Equations (8) and (10) there now give (1), including the opposite signs of the retained trace and the complementary-prime sum. This last step uses the full all-zero identity on the completed theta test, where each nontrivial zero is annihilated.

## The sign of the Buchstab coefficient

On $(1,2)$, $\omega'(u)=-u^{-2}$. On $(2,3)$ it is $[(u-1)^{-1}-\log(u-1)]/u^2$, of absolute value at most $1/4$. Put $M_j=\sup_{j<u<j+1}|\omega'(u)|$. For $j\ge3$, Buchstab's identity yields $u\omega'(u)=\omega(u-1)-\omega(u)=-\int_{u-1}^u\omega'(v)dv$. Thus $M_j\le j^{-1}\max(M_{j-1},M_j)$, and hence $M_j\le M_{j-1}/j$. In particular $M_j\le1/(2j!)$ for $j\ge2$. This also proves the decay used in (2).

If $0<\lambda\le1/2$, the first summand of $\mathscr B$ is at most $-4/9$, and the total absolute contribution of all later summands is at most $(e-2)/2<0.36$. For $1/2\le\lambda<1$, the first is at most $-1/4$, the second is at most $8/75$, and the tail from $m=3$ onward has absolute value at most $(2e-5)/4<0.11$. Both estimates are strictly negative. This proves the sign uniformly across fixed ratios and completes the proof.

## Higher polar moments

For any nonzero $g\in C_c^\infty((a,b))$, let $r$ be the exact order of vanishing of its entire Mellin transform $H_g$ at $1/2$, with $r=0$ if its value is nonzero. The order is finite by analytic uniqueness and Fourier injectivity. For every fixed $0<\lambda<1$ and $y=\lambda\log Y$,
$$
 \boxed{\displaystyle
 \lim_{Y\to\infty}\frac{(\log Y)^{r+2}}{Ye^{y/2}}\,\mathcal E_Y(y)
 =-\frac{H_g^{(r)}(1/2)}{r!}\,\mathscr B^{(r)}(\lambda).}               \tag{3}
$$
The convergence holds locally uniformly in $\lambda$. The [Stieltjes representation of the periodized coefficient](BuchstabPeriod.md) gives $(-1)^{r+1}\mathscr B^{(r)}(\lambda)>0$. Thus every nonzero compact two-pole detector $k=(\partial^2-1/4)g$ in this family has a nonzero leading coefficient on each of these paths. Higher vanishing order at the upper polar site gains powers of $\log Y$.

To prove (3), increase the constants $D,K$ in the proof of (2). For every fixed $r$ this improves its remainder to $O_{F,r}(\ell^{-r-3}e^{-A/\ell})$ on the entire half-line. The atom is absent and the jump contributes $O_g(e^{y/2}Y^{1-\lambda}/\ell)$ as before. The tests satisfy
$$
 \int v^nF(v)dv=-H_g^{(n)}(1/2)-nH_g^{(n-1)}(1/2),
$$
with the last term omitted for $n=0$. The first nonzero moment is consequently the $r$th and equals $-H_g^{(r)}(1/2)$.

Restrict the regular derivative sum to $p>Y/\ell^{r+4}$ and $m\le C_r\log\ell$. On the complementary bases its absolute value before multiplication by $e^{y/2}/\ell^2$ is bounded by $O(\ell\pi(Y/\ell^{r+4}))=O(Y/\ell^{r+4})$, using $|\omega'_{\mathrm{reg}}((y+m\log p+v)/\ell)|\ll_F e^{-m\log p/\ell}$. For the remaining bases the tail from $m>C_r\log\ell$ is $O(Y\ell^{-r-2})$ by exponential decay if $C_r$ is large. Both contributions disappear under the normalization of (3).

On the restricted set the arguments of $\omega'$ throughout the support of $v$ differ from $m+\lambda$ by $O_r((\log\ell)^2/\ell)$. Thus they stay on the same smooth branch on every compact set of $\lambda$ in $(0,1)$. Taylor expansion in $v/\ell$ through order $r$ gives its first surviving term $-H_g^{(r)}(1/2)\omega^{(r+1)}(\lambda+m\log p/\ell)/(r!\ell^r)$. For every fixed $j\ge1$, differentiating the delay equation gives $u\omega^{(j+1)}(u)=\omega^{(j)}(u-1)-(j+1)\omega^{(j)}(u)$ on these branches. Induction from the factorial bound for $\omega'$ gives exponentially summable bounds in $m$ for each derivative used in Taylor's formula. The Taylor remainder is $O_{g,r}(\ell^{-r-1}e^{-m/2})$, locally uniformly in $\lambda$. Replacing the derivative argument by $m+\lambda$ inside the normalized prime average now costs $o(1)$ by the same bounds, and the derivative series may be differentiated termwise on compact subintervals. The prime number theorem and the smaller archimedean and positive-prime terms then give (3).

For an independent normalization check, the $m=1$ contribution uses $\omega^{(r+1)}(1+\lambda)=(-1)^{r+1}(r+1)!/(1+\lambda)^{r+2}$. This is the coefficient obtained by expanding the denominator of the [explicit two-prime integral](FirstPower.md) to the first nonvanishing moment of $g$.

## Exact reflection at each sieve endpoint

The same complementary-prime distribution has an exact expression using the reflected probe and the remaining coprime integers. Write $K_y=H_{k_y}$, $s=1/2+z$ and $Z_Q(s)=\zeta(s)\prod_{p\mid Q}(1-p^{-s})$. On $z=i\xi$, the local operator $U_{S_Y}^*$ has multiplier
$$
 m_Q(z)=\pi^{-z}\frac{\Gamma(1/4+z/2)}{\Gamma(1/4-z/2)}
        \prod_{p\mid Q}\frac{1-p^{-1/2+z}}{1-p^{-1/2-z}},
$$
and $U_{S_Y}$ has the reciprocal multiplier $m_Q(-z)$. At each fixed $Y$ one has
$$
 \boxed{\displaystyle \mathcal E_Y(y)=\sum_{\substack{n\ge1\\(n,Q)=1}}
   \frac{\log n}{\sqrt n}\,(U_{S_Y}k_y)(-\log n).}                    \tag{4}
$$
There are no spatial or arithmetic cutoff parameters $T,M$ in (4). The coprimality condition and the reflected test both depend on $Q$.

Indeed take the upward contour $\Re s=-c$, $c>0$. The prime sums defining $-Z_Q'(1-s)/Z_Q(1-s)$ now converge absolutely, since $\Re(1-s)=1+c$. Inverting $H_{h_Q}(z)=K_y(z)Z_Q(s)$ at $-m\log p$ gives
$$
 \mathcal E_Y(y)=-\int_{\Re s=-c}K_y(z)Z_Q(s)
         \frac{Z_Q'(1-s)}{Z_Q(1-s)}\frac{ds}{2\pi i}.
$$
The functional equation gives $Z_Q(s)=m_Q(-z)Z_Q(1-s)$. Expanding $-Z_Q'(1-s)=\sum_{(n,Q)=1}(\log n)n^{s-1}$ proves (4) by inverse Mellin transformation. For fixed $Q,c$, the Mellin factors on this line have polynomial growth in height and $K_y$ decreases rapidly. Both Dirichlet sums can therefore be interchanged with the contour integrals absolutely. The multiplier $m_Q(-z)$ is holomorphic on $\Re z\le0$. Its finite denominators are bounded away from zero there, its gamma numerator has no poles there and its reciprocal gamma factor is entire. On every fixed closed vertical strip to the left, Stirling gives polynomial height growth. Moving the inversion contour from the flat axis to $\Re z=-1/2-c$ consequently computes the actual $(U_{S_Y}k_y)(-\log n)$ and bounds it by $O_{Q,c,k_y}(n^{-1/2-c})$. The series in (4) thus converges absolutely.
