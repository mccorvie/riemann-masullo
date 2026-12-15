# Seven calibrated sieve endpoints on the diagonal Gamma probes

The rational detector in the [compact diagonal criterion](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/prime-moments/DiagonalMoments.md) admits a signed combination of seven completed complementary-prime tails with an absolutely summable error. The absolute value is taken **inside** the Gamma average. The seven weights are constant over each averaging window and come from finite polar-free local traces at one further translate.

Write $H=(\partial^2-1/4)g$ for the fixed real detector with support in $(A,B)\subset(0,\log 2)$. Its primitive has upper moment $m=H_g(1/2)=\int e^{v/2}g(v)\,dv<0$. For the pinned detector this is $-\widehat g_{\mathrm{box}}(3/2)/2$. Use the full complementary-prime distribution $\mathcal E_Y(y)$ on the sharp coprime completion of $H(\cdot-y)$, with the signs of the [Gamma tail theorem](GammaTail.md).

For every sufficiently large integer $b$, put
$$
 L=\log b,\qquad N=\lfloor b(L-B-1)\rfloor,\qquad t=N/b,\qquad
 h=t/\sqrt b,\qquad d\Gamma_{N,b}(y)=\frac{b^N y^{N-1}e^{-by}}{(N-1)!}\,dy .
$$
There are seven real sieve endpoints $Y_0=b^{3/2}<Y_1<\cdots<Y_6<b^2$ and real weights $a_j=a_j(b)$ satisfying
$$
 \sum_{j=0}^6a_j=1,\qquad \sum_{j=0}^6|a_j|=1+o(1),\qquad
 \sum_{j=0}^6 |a_j|Y_j\ll_H Y_0
$$
such that
$$
 \boxed{\quad
 \int_0^{t+3h}\left|\sum_{j=0}^6 a_j\mathcal E_{Y_j}(y)\right|
                       d\Gamma_{N,b}(y)
          \ll_H \frac{1}{b(\log b)^2} .
 \quad}                                                              \tag{1}
$$
The constants can depend on the fixed detector and the six fixed ratios chosen below. The same bound holds for the weighted combination of the negatives of the actual finite sharp-completion polar-free traces on this averaging window. The sum over $b$ of the right-hand side converges.

## Fixed derivative probes and choice of sieve levels

Define $F_Y(y)=e^{-y/2}\mathcal E_Y(y)$ and $H_r=(-\partial-1/2)^rH$, $0\le r\le6$. Translation differentiation acts on $H(\cdot-y)$ as $-\partial$. Applying the product rule to the exponential therefore gives the exact identity
$$
 e^{y/2}F_Y^{(r)}(y)=\mathcal E_Y^{H_r}(y).
$$
At each fixed $Y$, differentiation is justified by the rapid negative tails of the coprime theta column and its derivatives, uniformly on compact translation intervals, followed by absolute convergence of the outer prime-power sum. The primitive $g_r=(-\partial-1/2)^r g$ has transform $(z-1/2)^rH_g(z)$, whose first nonzero derivative at $1/2$ is $r!m$. The [higher-moment tail theorem, (3)](BuchstabTail.md) gives
$$
 \frac{(\log Y)^{r+2}}{Y} F_Y^{(r)}(y)
        =-m\,\mathscr B^{(r)}(y/\log Y)+o_H(1),\qquad
 \mathscr B(x)=\sum_{k\ge1}\omega'(k+x),                              \tag{2}
$$
uniformly on compact subintervals of $0<y/\log Y<1$. In particular the uncombined tail has negative leading sign there for the specified detector.

Choose six distinct $x_j\in(1/2,2/3)$ so that the matrix
$$
 \left[x_j^{r+2}\mathscr B^{(r)}(x_j)\right]_{0\le r<6,\ 1\le j\le6}
                                                                         \tag{3}
$$
is invertible. To prove existence, the one-sided bounds for fixed derivatives of $\omega'$ on successive unit intervals are exponentially summable, by its differentiated delay equation and the factorial bound for $\omega'$. Hence $\mathscr B^{(r)}(0+)$ is finite. From the [positive Stieltjes measure](BuchstabPeriod.md),
$$
 (-1)^{r+1}\mathscr B^{(r)}(x)=\int_{(0,\infty)}v^r e^{-xv}\,d\nu(v)
$$
for a positive measure with positive mass on $(0,\infty)$. Monotone convergence gives a strict positive value at $0+$ after multiplication by $(-1)^{r+1}$. The integral is analytic for $\Re x>0$. Consequently $x^{r+2}\mathscr B^{(r)}(x)$ for $0\le r<6$ have distinct lowest powers at $0+$ and are linearly independent on $(1/2,2/3)$ by analytic uniqueness. Their evaluation vectors span $\mathbb R^6$ on that interval, which proves the stated choice. Set $Y_j=b^{1/x_j}$, listing the chosen ratios in decreasing order. Also set $x_0=2/3$.

## Finite calibration and bounds for the weights

Use the calibration translate $s=t+4h$ and common physical aperture $T=\log M=(1+b^2)^3$. For $0\le r<6$ and $0\le j\le6$, let $C_{rj}$ be the negative real part of the actual flat polar-free local trace of the finite sharp completion of $H_r(\cdot-s)$ at $Y_j$. All six derivative tests have fixed compact support in $(A,B)$, annihilate both polar evaluations, and satisfy the same support margin $s+B+1<\log Y_0$ for large $b$. The aperture exceeds the lower bound at every $Y_j<b^2$. Applying the [signed comparison, (10)](SignedComparison.md) separately to these six fixed tests gives
$$
 C_{rj}=e^{s/2}F_{Y_j}^{(r)}(s)+O_H(b^{-10}).                       \tag{4}
$$
Indeed one may take the maximum constant and minimum positive rate over this finite collection, and $\exp(-c\sqrt{Y_j}/\log Y_j)=O_H(b^{-10})$ for all $j$. The real part preserves the real leading quantity. This argument uses finite local traces on the derivative probes directly.

Choose the weights by $\sum_{j=0}^6 a_jC_{rj}=0$ for $0\le r<6$ and $\sum_j a_j=1$. To solve, eliminate $a_0$, write $a_j=(Y_0/Y_j)v_j$ for $j\ge1$, and multiply row $r$ by $L^{r+2}e^{-s/2}/Y_0$. The resulting system has entries and right-hand side
$$
 M_{rj}=\frac{L^{r+2}e^{-s/2}}{Y_j}(C_{rj}-C_{r0}),\qquad
 d_r=-\frac{L^{r+2}e^{-s/2}}{Y_0}C_{r0}.
$$
Since $s/L\to1$, equation (2) gives $M_{rj}\to-mx_j^{r+2}\mathscr B^{(r)}(x_j)$. The term from $C_{r0}$ in $M_{rj}$ is $O_H(Y_0/Y_j)=o(1)$, and $d_r$ stays bounded. The limit (3) is invertible and $m\ne0$. Hence the finite calibration has a unique solution for large $b$ and $v_j=O_H(1)$. This proves all three stated weight estimates.

## The compact Gamma average

The ratios $y/\log Y_j$ for $t-6h\le y\le s$ lie in a common compact subinterval of $(0,1)$ as $b\to\infty$. Applying (2) to the fixed sixth derivative and using the endpoint-weighted bound gives
$$
 \sup_{t-6h\le y\le s}\left|\left(\sum_j a_jF_{Y_j}\right)^{(6)}(y)\right|
              \ll_H Y_0L^{-8}.
$$
By (4) the derivatives of orders zero through five of the same combination at $s$ are $O_H(e^{-s/2}b^{-10})$. On $t-6h\le y\le t+3h$, Taylor's formula at $s$ uses $|y-s|\le10h=o(1)$, $e^{(y-s)/2}\le1$ and $e^{y/2}\ll_B\sqrt b$. Thus
$$
 \left|\sum_j a_j\mathcal E_{Y_j}(y)\right|
   \ll_H b^{-10}+\sqrt b\,Y_0 L^{-8}(10h)^6
   \ll_H b^{-1}L^{-2}.                                               \tag{5}
$$

For the lower tail put $u=6/\sqrt b<1$. The rate-$b$, shape-$N$ Gamma Chernoff bound gives
$$
 \Pr(Y_{\mathrm{Gamma}}\le t(1-u))
 \le \exp\{-N[-u-\log(1-u)]\}\le e^{-Nu^2/2}=e^{-18t}\ll_B b^{-18}.
$$
For $0\le y\le t-6h$ the [uniform tail estimate, (2)](GammaTail.md) implies $|\mathcal E_{Y_j}(y)|\ll_H Y_j e^{y/2}$. The combined absolute value on this range is therefore $O_H(Y_0\sqrt b)=O_H(b^2)$. Together with (5) and the Gamma mass bound this proves (1). Applying the signed comparison to the original fixed seed $H$ at every $y$ in the averaging window transfers (1) to the weighted finite completed local traces. Its errors are uniform in $y$, with $\sum|a_j|=O_H(1)$.

For each large prescribed translation $y$, taking $b$ nearest to $e^{y+B+1}$ gives $t=y+O_B(1/b)$, so (5) also gives a pointwise residual $O_H(e^{-y}(1+y)^{-2})$ for the combination chosen at that $b$. If every finite calibration entry has an additional real error of size at most $\eta\le1$, the perturbation in the scaled matrix and right-hand side still tends to zero. The same weight bounds hold, and the lower derivatives at $s$ now cost $O_H(e^{-s/2}(\eta+b^{-10}))$. Formula (1) then acquires an additive $O_H(\eta)$.

## The remaining comparison

The normalization $\sum_j a_j=1$ preserves the **original** compact Gamma-averaged radial test exactly. The measured local traces in (1) act on seven different completed columns with primorials $Q_j=\prod_{p\le Y_j}p$. The Mellin transforms of their limiting theta columns contain the respective factors $\zeta(q)\prod_{p\le Y_j}(1-p^{-q})$ and vanish on the nontrivial zero rows. At finite aperture the sharp sums include a continuum return and need not vanish on those rows. The finite assertion in (1) uses the uniform local comparison in (4). A proof of the exterior-zero criterion still needs to identify or bound the signed transfer from this combination of completed local observations to the narrow trace on the single original detector. The fixed-height reconstruction at a common endpoint in [the physical translation window](WindowRecovery.md) supplies no uniform estimate for that transfer on the diagonal Gamma family. In particular the summable error in (1) does not currently give the required one-sided prime estimate on the original test.
