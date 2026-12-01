# The signed cost of transporting seven sieve levels to one reflected band

In the rational principal component, the seven calibrated sharp completions admit an exact finite Euler transport in the arithmetic modulus. Transporting their local traces to a common reflected prime set produces a signed prime-band term. On the compact diagonal Gamma tests its leading coefficient is strictly nonzero at **every** common cutoff between the original endpoints, including either extreme. For the pinned detector this transport term is positive. The result identifies a contribution that must be retained in a comparison with the original narrow quotient.

## Common-level trace and signed defect

Use the real detector $H=(\partial^2-1/4)g$ supported in $(A,B)\subset(0,\log 2)$ from [the endpoint calibration](CalibratedEndpoints.md), with $m=\int e^{v/2}g(v)\,dv<0$. Write $H_y(t)=H(t-y)$, $L=\log b$, $N=\lfloor b(L-B-1)\rfloor$, $t=N/b$, $h=t/\sqrt b$, and $d\Gamma$ for the Gamma probability law of shape $N$ and rate $b$. The seven endpoints and their calibrated weights satisfy
$$
 Y_j=b^{c_j},\quad c_0=3/2<c_1<\cdots<c_6<2,\quad
 a_j=O_H(Y_0/Y_j)\ (j>0),\qquad \sum_j a_j=1.
$$
Take the same physical radii and $T=\log M=(1+b^2)^3$ at every level. Let $Q_j=\prod_{p\le Y_j}p$, let $G_j(y)$ be the finite continuum-corrected column with modulus $Q_j$ and input $H_y$, and let $h_j(y)$ be the limiting column. For $S_X=\{p:p\le X\}$, write $t_X(f)$ for the actual flat polar-free local trace at these radii and reflected phase $S_X$. Put $\ell_j=\log Y_j$ and $G_a(y)=\sum_j a_jG_j(y)$.

**Theorem.** Uniformly in $Y_0\le X\le Y_6$ and $t-6h\le y\le t+3h$,
$$
 \frac{\ell_0^2}{X e^{y/2}}\,t_X(G_a(y))
 = m D\!\left(\frac{\log X}{\ell_0}\right)+o_H(1),\qquad
 D(r)=\sum_{n\ge1}\omega'(2/3+nr).                              \tag{1}
$$
Here $\omega$ is Buchstab's function. On $1\le r\le c_6/c_0$,
$$
 D(r)\le -\left(\frac14-\frac{27}{320}-\frac{e-5/2}{2}\right)<-0.056.
                                                                    \tag{2}
$$
Derivatives in this series at integers $\ge3$ have equal one-sided values. The integral of $t_X(G_a(y))$ on $[0,t+3h]$ against $d\Gamma$ satisfies (1) with the factor $e^{y/2}$ replaced by $e^{t/2}$. The integral of its absolute value satisfies the corresponding limit with $|mD(r)|$.

For the signed defect define
$$
 \Delta_X(y)=\sum_{j=0}^6a_j
  \left(\sum_{p\le X}-\sum_{p\le Y_j}\right)\mathcal P_p(h_j(y)),\qquad
 \mathcal P_p(f)=(\log p)\sum_{n\ge1}p^{-n/2}[f(n\log p)+f(-n\log p)].       \tag{3}
$$
Then $\Delta_X$ has **the same pointwise and Gamma-averaged asymptotics** as $t_X(G_a)$. In fact, on the entire compact averaging interval,
$$
 t_X(G_a(y))-\sum_j a_j t_{Y_j}(G_j(y))
      =\Delta_X(y)+O_H(\exp[-c\sqrt{Y_6}/\log Y_6]).              \tag{4}
$$
At $X=Y_6$ the sums in (3) use only the bands $Y_j<p\le Y_6$ and all powers of those bases. Thus their combined contribution has order $Y_6\sqrt b/(\log b)^2$. Even at $X=Y_0$ its order is $Y_0\sqrt b/(\log b)^2$. The calibration bound $O_H(1/[b(\log b)^2])$ applies to the second term on the left of (4).

## Finite transport in the arithmetic modulus

Let $\tau_u f(v)=f(v+u)$, $d_Q=\prod_{p\mid Q}(1-1/p)$ and $j_y=(\partial-1/2)g_y$. For $R$ squarefree and coprime to $Q$ write
$$
 E_R=\prod_{p\mid R}(I-p^{-1/2}\tau_{\log p}).
$$
The limiting columns satisfy $h_{QR}=E_R h_Q$. For the sharp columns the exact identity, with right-closed endpoint, is
$$
 G_{M,QR}(y)=\sum_{d\mid R}\mu(d)d^{-1/2}\tau_{\log d}G_{M/d,Q}(y).
                                                                    \tag{5}
$$
Indeed the coefficient at an integer $n\le M$ coprime to $Q$ is $n^{-1/2}\sum_{d\mid(n,R)}\mu(d)$. Each translated continuum return is a multiple of $j_y(\cdot+\log M)$, since its original shift is $\log(M/d)$. Its total coefficient is $-d_Q\sqrt M\sum_{d\mid R}\mu(d)/d=-d_{QR}\sqrt M$. All rescaled cutoffs exceed one on the stated path for large $b$, by $\log Q_6=O(Y_6)$. Equation (5) expresses every $G_j$ using the same arithmetic modulus $Q_0$ and also transports any $Q_j$ up to $Q_6$. It keeps the position and coefficient of the finite return.

One can equally put **all input columns at the maximal arithmetic modulus** $Q_*=Q_6$. For $R=Q_*/Q_j$ let $\mathcal D_R$ be the positive integers whose prime factors divide $R$, including $1$. The finite inverse is
$$
 \begin{split}
 G_{M,Q_j}(y)={}&\sum_{\substack{d\in\mathcal D_R\\d\le M}}
 d^{-1/2}\tau_{\log d}G_{M/d,Q_*}(y)\\
 &-\sqrt M\left(d_{Q_j}-d_{Q_*}\!\sum_{\substack{d\in\mathcal D_R\\d\le M}}\frac1d\right)
                 j_y(\cdot+\log M).                                  \tag{5a}
 \end{split}
$$
The unique factorization $n=du$ with $d\in\mathcal D_R$ and $(u,Q_*)=1$ proves the finite sum. The displayed return adds its exact missing coefficient. The expression in parentheses is $d_{Q_*}\sum_{d\in\mathcal D_R,\,d>M}d^{-1}$ by the finite Euler product. Formula (5a) is a finite identity even when the upper cutoff is an integer.

There is an exact arithmetic comparison at the common reflected level. Set $W(f)=\int W_\infty(v)f(v)\,dv$, $P_+(f)=\int e^{v/2}f(v)\,dv$, and $\mathcal T_X(f)=W(f)+\sum_{p\le X}\mathcal P_p(f)-P_+(f)$. All columns have $P_-=0$ and the required gap at the origin. Linearity gives
$$
 \mathcal T_X\!\left(\sum_j a_jh_j(y)\right)
       -\sum_j a_j\mathcal T_{Y_j}(h_j(y))=\Delta_X(y)              \tag{6}
$$
exactly. Every positive sample in the differences of (3) vanishes since each prime in the difference exceeds $Y_0>e^{y+B}$. The sum over bases is finite and the full exponent series converges for each base. To obtain (4) with the finite physical masks, apply the [sharp moving-probe prime-insertion formula](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-insertion/PrimeInsertion.md) with the arithmetic modulus $Q_j$ fixed while the reflected set changes from $S_{Y_j}$ to $S_X$. Reverse the sign when $X<Y_j$. In all seven applications the upper bound on prime factors and reflected primes can be taken to be $Y_6$, and $0\le y\le\log Y_6$. The common aperture meets its hypotheses. Summing the seven errors uses $\sum_j|a_j|=O_H(1)$. The [signed comparison, (8) and (10)](SignedComparison.md) at $Y_j$ gives $t_{Y_j}(G_j)=\mathcal T_{Y_j}(h_j)+O_H(\exp[-c\sqrt{Y_0}/\log Y_0])$. Combining (4) and (6) compares $t_X(G_a)$ with $\mathcal T_X(\sum a_jh_j)$ to this latter accuracy.

## Sampling the common reflected prime set

Write $C^-_j(X,y)=\sum_{p\le X}(\log p)\sum_{n\ge1}p^{-n/2}h_j(y)(-n\log p)$ and $F(v)=e^{v/2}(g'(v)-g(v)/2)$, so $\int F=-m$. The [smooth sifted-integer estimate, (2)](BuchstabTail.md) evaluates the individual weighted sample as $e^{y/2}J_{\ell_j}(y+n\log p)$. Its atom vanishes. The jump term is bounded after summing by $O_H(Y_j e^{-y}/\ell_j)$ before the factor $e^{y/2}$, using $p^n\le Y_j e^{-y-A}$ and Chebyshev's bound for $\psi$. Its regular term is
$$
 -\ell_j^{-2}\sum_{p\le X}(\log p)\sum_{n\ge1}
  \int F(v)\,\omega'_{\mathrm{reg}}\!\left(\frac{y+n\log p+v}{\ell_j}\right)dv. 
                                                                    \tag{7}
$$
The error before $e^{y/2}$ is $O_H(X/\ell_j^3)$, uniformly in the displayed parameter ranges, and also for $0\le y\le t+3h$. Indeed
$$
 \sum_{p\le X}(\log p)\sum_{n\ge1}e^{-n\log p/\ell_j}
       \le \ell_j\pi(X)\ll X
$$
since $\log X\asymp\ell_j$. The bound $|\omega'_{\mathrm{reg}}(u)|\ll e^{-u}$ on $u\ge0$ gives the same prime majorant in (7). In particular
$$
 e^{-y/2}|C^-_j(X,y)|\ll_H X/\ell_j^2+Y_j e^{-y}/\ell_j.          \tag{8}
$$
On the central interval $e^y\asymp_B b$ and $Y_j\le b^{c_6}$, so the jump is $o(X/\ell_0^2)$ uniformly. Every $j>0$ has $a_j=o(1)$ and hence disappears at the scale of (1). Also $a_0\to1$.

Consider $j=0$. For any sequence of admissible pairs pass to a subsequence with $\log X/\ell_0\to r\in[1,c_6/c_0]$. We have $y/\ell_0\to2/3$. The bases $p\le\sqrt X$ cost $O(\ell_0\pi(\sqrt X))=o(X)$ in the unscaled prime sum in (7). On the remaining bases there is an integrable majorant $C_H e^{-n/2}$, since $\log X\ge\ell_0$. For fixed $0<d<1$ and $n$, the argument of the derivative on $dX<p\le X$ tends uniformly to $2/3+nr$. For $n=1$ it lies in $(1,2)$ in the limit. For $n\ge2$ the limit is at least $8/3$. The identity $u\omega'(u)=\omega(u-1)-\omega(u)$ gives continuity of $\omega'$ at every integer $\ge3$. Thus all these limits are continuous sites. The prime number theorem gives $\sum_{dX<p\le X}\log p=(1-d+o(1))X$, and the portion $\sqrt X<p\le dX$ costs $O_H(dX)$. Dominated convergence in $n$ and $d\downarrow0$ give the limit $mD(r)$ for $\ell_0^2e^{-y/2}C_0^-(X,y)/X$. The same summable bound gives continuity of $D$ on this compact interval, proving the asserted uniformity.

The positive samples coincide with those of $H_y$ at every level and total $O_H(e^{y/2})$. The [archimedean and polar identity, (11)](SignedComparison.md) gives $W(h_j)-P_+(h_j)=O_H(e^{-y/2}+e^{5y/2}Y_j^{-2})$. All these terms are $o_H(X e^{y/2}/\ell_0^2)$ on the central interval. Together with (6) and (7) this proves (1).

For (2), the first summand is $-(2/3+r)^{-2}\le-1/4$. For the second put $u=2/3+2r\ge8/3$. On $8/3\le u<3$ its value is $((u-1)^{-1}-\log(u-1))/u^2\le27/320$. On $u\ge3$ its absolute value is at most $1/(2\cdot3!)$. For $n\ge3$, the factorial bounds in [the Buchstab estimate](BuchstabTail.md) give $|\omega'(2/3+nr)|\le1/(2n!)$. Their sum is at most $(e-5/2)/2$. This proves the uniform sign, with $mD(r)>0$ for the pinned detector.

For the Gamma assertions, the central interval has probability $1-o(1)$, since $\operatorname{Var}(\Gamma)=t/b$ and $h^2=t^2/b$. On it $e^{y/2}/e^{t/2}=1+o(1)$. The lower tail below $t-6h$ has probability $O_B(b^{-18})$ by the calibration's Chernoff estimate. Equations (6), (8) and the positive and archimedean bounds give $|t_X(G_a)|\ll_H (1+Y_6)e^{t/2}$ on that lower range. Its normalized integral therefore tends to zero. The calibration gives both $|\sum a_jt_{Y_j}(G_j)|\ll_H 1/(bL^2)$ on the central interval and this bound for its absolute integral over $[0,t+3h]$. Inserting these bounds in (4) proves all the statements about $\Delta_X$.

Equation (5) identifies the arithmetic columns at a common modulus, and (3) gives the signed price of changing their reflected observations. Each limiting column still contains the global zeta factor in its Mellin transform. Obtaining the trace on the single original detector in a narrower strip requires a further estimate. The growth in (1) rules out discarding (3) as a small error in that estimate.

The [finite replay](check_common_modulus.py) compares integer coefficients and exact rational continuum returns for twelve sharp cutoffs in both transport directions. It also evaluates $D(r)$ by the method of steps. At $r=1,7/6,133/100$ it gives $-0.346042898054,-0.318873234147,-0.253859636818$, respectively, with an analytic series-tail bound $2.54\times10^{-14}$ after fifteen terms. The middle site includes the integer crossing of the second summand. The uniform sign bound in (2) is analytic.
