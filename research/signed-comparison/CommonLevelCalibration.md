# Calibrating all seven completions on one physical reflected band

The seven signed local traces can be calibrated with the same spatial mask, reflected phase and polar-free band projection. Their finite arithmetic columns can also be expressed at one primorial. On the compact diagonal Gamma probes, the original rational **wide** trace admits a summable absolute-mean comparison with a single reflected prime-power sum. With appropriately enlarged arithmetic sieves, that sum uses only primes through the diagonal index and exponents above any prescribed fixed threshold. The original seven-sieve range also works with one explicit archimedean row. Establishing a one-sided bound for the resulting sum remains open.

## The common observation

Retain the real pinned seed $H=(\partial^2-1/4)g$, $m=\widehat g(1/2)<0$, $0<A<B<\log2$, $L=\log b$, $N=\lfloor b(L-B-1)\rfloor$, $t=N/b$, $h=t/\sqrt b$, and the Gamma law $d\Gamma$ of shape $N$ and rate $b$ from [the seven-endpoint theorem](CalibratedEndpoints.md). Here $\widehat f(z)=\int e^{zu}f(u)\,du$. Put
$$
 d=\sqrt2,\quad X=b^d,\quad I_b=[0,t+3h],\quad s=t+4h,
 \qquad T=\log M=(1+b^2)^3.
$$
There exist six distinct $x_j\in(1/2,2/3)$, $1\le j\le6$. Set $x_0=2/3$, $Y_j=b^{1/x_j}$, $Q_j=\prod_{p\le Y_j}p$. Write $G_j(y)$ and $h_j(y)$ for the finite sharp and infinite coprime columns on $H_y=H(\cdot-y)$. Denote by $t_X$ the actual flat polar-free local trace at the common reflected set $S_X=\{p:p\le X\}$ with the two common physical masks. For all sufficiently large $b$ there are real weights $u_j=u_j(b)$ with $\sum u_j=1$ and $\sum|u_j|\ll_H1$ such that
$$
 \int_{I_b}\left|t_X\!\left(\sum_{j=0}^6u_jG_j(y)\right)\right|d\Gamma(y)
    \ll_H \frac{b^{\sqrt2-5/2}}{(\log b)^2}.                       \tag{1}
$$
The same upper bound holds pointwise on $t-6h\le y\le t+3h$. Its sum over integer $b$ converges. The weights are calibrated from six derivatives of the **same** finite trace functional $t_X$ at $s$. The original diagonal-endpoint calibration can be arranged to use these same seven arithmetic moduli with its own weights. [Common-modulus transports, (5) and (5a)](CommonModulus.md)

There is a signed transfer to the original test. Put
$$
 \begin{split}
 N_b^-(y)&=\sum_{p\le X}(\log p)\sum_{n\ge1}p^{-n/2}
                  \sum_{j=0}^6u_j h_j(y)(-n\log p),\\
 A_b(y)&=\widehat H_y(5/2)\sum_{j=0}^6u_j
       \left[\zeta(3)\prod_{p\le Y_j}(1-p^{-3})-1\right].
 \end{split}
$$
Then
$$
 \int_{I_b}\left|t_X(H_y)+N_b^-(y)+A_b(y)\right|d\Gamma(y)
  \ll_H \frac{b^{\sqrt2-5/2}}{(\log b)^2}+b^{-3/2}.                \tag{2}
$$
One may replace $t_X(H_y)$ in (2) by $-\sum_{\rho}m_\rho\widehat H_y(\rho-1/2)$, with all nontrivial zeta zeros and multiplicities. In particular $N_b^-+A_b$ represents the original wide spectral trace in absolute Gamma mean to summable accuracy.

## Derivative asymptotics at fixed reflected cutoff

For $r\ge0$, put $H_r=(-\partial-1/2)^rH$. Let $G^r_j,h^r_j$ denote the corresponding columns. Use the arithmetic functional $\mathcal T_X(f)=W(f)+\sum_{p\le X}\mathcal P_p(f)-P_+(f)$ of [the common-level comparison](CommonModulus.md). For each of the seven fixed derivative probes $0\le r\le6$, uniformly for $0\le y\le s$,
$$
 t_X(G_j^r(y))=\mathcal T_X(h_j^r(y))+O_H(b^{-10}).                 \tag{3}
$$
Apply the [finite sharp-probe insertion theorem](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-insertion/PrimeInsertion.md) from $S_X$ to $S_{Y_j}$, with $Q_j$ fixed, and the [signed comparison, (8) and (10)](SignedComparison.md) at $Y_j$. All primes are bounded by $\max_jY_j<b^2$, and this physical aperture exceeds the required square-root threshold. Also $e^{s+B}<X$. The exponential errors allow any fixed negative power in (3).

For $x\in(1/2,2/3]$, put $Y=b^{1/x}$, $\ell=\log Y$, and first assume that none of $(1+nd)x$, $n\ge1$, is an integer. For $0\le r\le6$, uniformly on $t-6h\le y\le s$, the corresponding arithmetic functional satisfies
$$
 \frac{L^{r+2}e^{-y/2}}{X}\mathcal T_X(h_Y^r(y))
   \longrightarrow m f_r(x),\qquad
 f_r(x)=x^{r+2}\sum_{n\ge1}\omega^{(r+1)}((1+nd)x).               \tag{4}
$$
To prove (4), set $F(v)=e^{v/2}(g'-g/2)(v)$, so $\int F=-m$. For the primitive $g_r=(-\partial-1/2)^rg$ one has $F_r=(-\partial)^r F$. Apply the [smooth sifted-integer estimate and its higher-order remainder](BuchstabTail.md) to each negative sample. The atom vanishes. The jump contributes $O_H(Ye^{-y}/\ell)$ before the factor $e^{y/2}$, which is $o_H(X/L^{r+2})$ since $Y<b^2$ (or $Y=b^{3/2}$) and $d>1$. The errors in that estimate at order $r$ sum to $O_H(X/\ell^{r+3})$ by $\sum_{p\le X}(\log p)/(p^{1/\ell}-1)\le\ell\pi(X)\ll X$.

The regular term before $e^{y/2}$ is $-\ell^{-2}$ times the sum over $p\le X$ and $n\ge1$, weighted by $\log p$, of $\int F_r(v)\omega'_{\mathrm{reg}}((y+n\log p+v)/\ell)\,dv$. The bases $p\le X/L^{r+4}$ cost $o_H(X/L^{r+2})$ in this term by the preceding prime majorant with the reduced endpoint and the exponential bound for $\omega'_{\mathrm{reg}}$. On the remaining primes $\log p/\ell=dx+O_{r}(\log L/L)$. For bounded $n$ the arguments stay on smooth branches for large $b$. For all larger $n$ they lie beyond $r+4$, where the derivatives through order $r+1$ of $\omega$ agree across the integers. This follows by differentiating $(v\omega(v))'=\omega(v-1)$ on each branch. Its exponentially decreasing bounds for each fixed derivative are uniform there. Integrating by parts $r$ times now gives $\ell^{-r}\int F(v)\omega^{(r+1)}((y+n\log p+v)/\ell)\,dv$, with an integrable majorant $C_{H,r}e^{-c n}$ after this factor. For each fixed $n$, the argument tends uniformly on these primes to $(1+nd)x$. The prime number theorem and dominated convergence give (4), including the sign. The positive samples contribute $O_H(e^{y/2})$. The combined archimedean and upper-polar term is $O_H(e^{-y/2}+e^{5y/2}Y^{-2})$ by [the signed comparison, (11)](SignedComparison.md). These are both $o_H(Xe^{y/2}/L^{r+2})$ on this central interval.

## Invertibility of the common-level calibration

The functions $1,f_0,\ldots,f_5$ are linearly independent on the regular sites $x\in(1/2,2/3)$. To see this put $x_*=3/(1+3d)$, an interior point. The argument $(1+nd)x_*$ is an integer only for $n=3$. Indeed $3(1+nd)=k(1+3d)$ with $k$ integral and $d$ irrational implies $k=3$ and $n=3$. For each finite order of differentiation in $x$, every summand except $n=3$ has matching one-sided derivatives at $x_*$. In detail, for bounded $n\ne3$ choose a sufficiently small neighborhood to avoid the integer sites. For all larger $n$, every crossed integer lies beyond the differentiability order in question. The differentiated delay bounds, even multiplied by any fixed power of $n$, form a summable majorant there. Thus the sum excluding $n=3$ has matching derivatives of every fixed order at $x_*$.

Let $J(v)$ be the analytic continuation of the right branch of $\omega$ at $3$ minus the continuation of its left branch. Near $3$ it equals
$$
 J(v)=\frac1v\int_3^v\frac{\log(w-2)}{w-1}\,dw .                   \tag{5}
$$
Indeed the two branches at $2$ differ by $\log(u-1)/u$. The delay equation and continuity at $3$ give (5). Its right-hand side is real analytic on $v>2$ and $J'(v)$ diverges logarithmically as $v\downarrow2$, while $J(v)$ stays finite.

Suppose a linear combination of the seven functions vanished on all regular sites. Those sites are dense. On both sides of $x_*$ use continuity through successively higher orders as above. Subtracting the one-sided derivatives of every order implies that the analytic germ $\sum_{r=0}^5 a_r v^{r+2}J^{(r+1)}(v)$ has every Taylor coefficient zero at $3$, where the constants absorb the nonzero powers of $1+3d$. If one of the $a_r$ were nonzero, this would give a homogeneous linear differential equation for $J$ on $(2,\infty)$ with polynomial coefficients and leading coefficient nonzero at $2$. Solutions of a linear equation with analytic coefficients extend analytically through any ordinary point, contradicting the behavior of $J'$ at $2$. Equivalently, successively differentiating (5) gives a logarithmic singularity for $J'$ and poles of strictly increasing order for $J'',\ldots,J^{(6)}$. Thus all six derivative coefficients vanish, and then so does the constant coefficient.

The seven evaluation vectors therefore span $\mathbb R^7$ at regular sites in the open interval. The vector at $x_0=2/3$ is regular and has last coordinate $1$. Extend it to a basis with six regular sites in the open interval. This yields the asserted ratios. If compatibility with the original seven-level calibration is desired, its six-by-six determinant is real analytic in its six arguments and nonzero somewhere by [the original calibration](CalibratedEndpoints.md). Its nonvanishing set is dense. The common-level determinant remains nonzero under sufficiently small perturbations of the selected six sites, since its finite-order functions are continuous near those sites. Avoid the countable set of integer crossings in the same perturbation. Hence both choices of weights may be formed at the same seven arithmetic moduli.

## Finite weights and control of the compact Gamma window

Take real weights from the equations
$$
 \sum_j u_j=1,\qquad \sum_j u_j\operatorname{Re}t_X(G_j^r(s))=0,
                    \quad 0\le r<6 .
$$
Multiply row $r$ by $L^{r+2}e^{-s/2}/X$. By (3) and (4) the matrix tends to the invertible matrix with derivative rows $m f_r(x_j)$ and constant row $1$. Thus the physical equations have a unique real solution with $\sum|u_j|=O_H(1)$ for all large $b$.

Define $U(y)=e^{-y/2}\sum_j u_j\mathcal T_X(h_j(y))$. Its $r$th derivative is $e^{-y/2}\sum_j u_j\mathcal T_X(h_j^r(y))$. The fixed finite set of prime bases, rapid negative tails of every fixed-modulus theta column and its derivatives, and the uniform gap at the origin justify the differentiation on this compact window. By (3) and the real arithmetic formula, $|U^{(r)}(s)|\ll_H e^{-s/2}b^{-10}$ for $r<6$. From (4) at order six, $\sup_{[t-6h,s]}|U^{(6)}|\ll_H X/L^8$. Taylor's formula at $s$ gives on $[t-6h,t+3h]$ the bound
$$
 |e^{y/2}U(y)|\ll_H b^{-10}+\sqrt b\,X h^6/L^8
             \ll_H b^{d-5/2}/L^2 .
$$
On $0\le y<t-6h$ the absolute trace is $O_H((X+\max_jY_j)e^{t/2})$ using the same jump bound, the order-zero prime majorant and (3). Its Gamma mass is $O_B(b^{-18})$ by the [diagonal Chernoff bound](CalibratedEndpoints.md). This proves (1) for the actual physical trace including its imaginary part via (3).

## Transfer to the original detector

For every $j$ and $y\in I_b$ the entire positive half of $h_j(y)$ equals $H_y$. Indeed each survivor $n>1$ exceeds $Y_j>e^{y+B}$. Also $\sum_j u_j=1$. Therefore the positive prime samples on the common band agree exactly with those of $H_y$. The original test has both polar moments zero and no negative samples. By [the archimedean and upper-polar identity, (11)](SignedComparison.md), removing its first term gives uniformly
$$
 \sum_j u_j[W(h_j(y))-P_+(h_j(y))-W(H_y)]=A_b(y)+O_H(e^{9y/2}Y_0^{-4}).
$$
For this error, after the upper polar exponential and the term $e^{5v/2}$, the real-place kernel on $v<-1$ begins with $e^{9v/2}/(1-e^{2v})$. A shifted $n$th probe contributes at most $C_He^{9y/2}n^{-5}$ there. Summing over $n>Y_j$ proves the bound, which is $O_H(b^{-3/2})$ throughout $I_b$. Keeping $A_b$ is necessary for this estimate: the direct bound on the whole archimedean correction is only $O_H(b^{-1/2})$ on these parameters.

Subtract the original trace formula from the completed common-level trace in (3). The positive terms cancel and the remaining prime contribution is exactly $N_b^-(y)$. This gives (2) using (1). For $H_y$ itself the [original signed trace estimate, (9)](SignedComparison.md) at $X$ is uniform on $I_b$ since $e^{y+B+1}<X$. It proves the stated replacement by the all-zero trace. The [diagonal prime criterion](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/DiagonalMoments.md) still asks for an independent one-sided estimate on the original first-prime averages. Formula (2) expresses their wide spectral part on one reflected band, including the explicit scalar $A_b$. Every limiting theta column has a vanishing zeta factor at the nontrivial zero rows, and (1) alone supplies no sign inequality for $N_b^-$ or for the omitted rows of a narrow quotient.

## The original wide trace from arbitrarily high reflected prime powers

**Theorem.** Fix any integer $k\ge2$. There are seven fixed distinct ratios $x_j\in(1/(k+1),1/k)$ for which the following construction works. Use the single reflected set $S_b=\{p:p\le b\}$, the arithmetic sieves $Y_j=b^{1/x_j}$, and common aperture $T=\log M=(1+b^{k+1})^3$. Calibrate real weights $v_j$ at $s=t+4h$ by the same six derivative equations with $X=b$ and $\sum_j v_j=1$. Their absolute sum is bounded in $b$ by a constant depending on $H,k$ and the fixed sites. Define
$$
 R_{b,k}(y)=\sum_{p\le b}(\log p)\sum_{n\ge k}p^{-n/2}
                  \sum_{j=0}^6v_j h_j(y)(-n\log p).
$$
Then, writing $S_H(y)=\sum_\rho m_\rho\widehat H_y(\rho-1/2)$,
$$
 \boxed{\displaystyle
 \int_{I_b}\!\left|R_{b,k}(y)-S_H(y)\right|d\Gamma(y)
     \ll_{H,k}\frac{1}{b^{3/2}(\log b)^2}.}                         \tag{6}
$$
The same bound holds pointwise on $t-6h\le y\le t+3h$. In particular, for $\overline R_{b,k}=\int_{I_b}R_{b,k}(y)d\Gamma(y)$, rational zeta RH is equivalent to the one-sided statement
$$
  \frac1D\sum_{b_0\le b\le D}\overline R_{b,k}\le C_{H,k,\epsilon}D^\epsilon
       \quad(\epsilon>0,\ D\ \text{sufficiently large}).             \tag{7}
$$
Here $b_0$ is any sufficiently large fixed starting index. The arithmetic sieves grow with $b$ and depend on $k$ even though all reflected prime bases satisfy $p\le b$.

**Selection of the sieves.** In (4) take $d=1$ and let $x$ range over irrational sites in $(1/(k+1),1/k)$. The seven functions $1,f_0,\ldots,f_5$ are independent there. For a direct proof put $x_*=8/(8k+3)$, which lies in this interval in lowest terms. The integer values of $(1+n)x_*$ occur first at $8$ when $n_0=8k+2$, then at $16,24,\ldots$. At each integer $a\ge2$, the derivatives of $\omega$ agree through order $a-2$ and the jump of $\omega^{(a-1)}$ is $1/a!$. Indeed the initial jump of $\omega$ at $1$ is one, and differentiating $(u\omega(u))'=\omega(u-1)$ propagates that first jump with a factor $1/a$ at each successive integer. [Proof of the derivative jump](WindowRecovery.md)

For $0\le r\le5$, the jump in the $(6-r)$th derivative of $f_r$ at $x_*$ is
$$
       x_*^{r+2}(1+n_0)^{6-r}/8! \ne 0 .
$$
Every lower derivative of $f_r$ agrees there. All terms with $n\ne n_0$ have matching derivatives through the required order, by their smooth lower sites or their higher integer crossings and the summable differentiated bounds. In a vanishing combination, take the largest $r$ with nonzero coefficient. Differentiating on either side $6-r$ times and subtracting gives a contradiction, since all lower rows are smoother at this order. Equality on the dense irrational sites suffices, by continuity on both sides in neighborhoods appropriate to the finite derivative order. Thus one can select seven irrational sites giving an invertible evaluation matrix.

**The moving arithmetic scale.** For every chosen site let $c_j=1/x_j$, so $k<c_j<k+1$. On $I_b$ one has $e^{y+B}<b$. For $p\le b$, $1\le n<k$, each integer in the negative sample has size at most $p^n e^{y+B}<b^k<Y_j$. The only possible sieve survivor is $1$, which misses the positive support of $H_y$. Consequently all these samples vanish identically. The same argument applies up to $s$ for large $b$ because $s+B=L-1+o(1)$.

The jump in the rough-number formula needs a sharper count than the one used above (4). The exponents $n<k$ cannot reach it. The contribution at $n\ge k$ before the factor $e^{y/2}$ is bounded by $C_H\ell_j^{-1}\sum_{p^n\le U,n\ge k}\log p$ with $U=Y_j e^{-y-A}$. By Chebyshev and $n\le\log U/\log2$, this prime sum is $O_k(U^{1/k}\log(2U))$ when $U\ge1$, and is zero for $U<1$. On $t-6h\le y\le s$, $U^{1/k}\ll_H b^{(c_j-1)/k}$ has exponent strictly below one. Thus the jump is $o_{H,k}(b/L^{r+2})$ for every fixed $r$. The regular term, its derivative expansion in (4), and the negligibility of the positive and archimedean terms follow exactly as before with $X=b$. In (3) use $b^{k+1}$ as the upper prime bound on the stated aperture. The original probe has the fixed gap required by the signed comparison at $b$ for $y\le t+3h$, except potentially for the particular one-unit margin when $y$ is just above $t$. The direct argument for that comparison is given below.

The resulting six derivative equations have uniformly bounded solutions by their invertible limit. Taylor's estimate now gives $O_{H,k}(\sqrt b\, b\, h^6/L^8)=O_{H,k}(b^{-3/2}L^{-2})$ on the central window. On the lower range $0\le y<t-6h$ we still have $U^{1/k}\le b^{(k+1)/k}\le b^{3/2}$. The prime majorant and this jump bound give $O_{H,k}(b^2(1+L))$ for the traces there, uniformly for fixed $k$. The lower-tail Gamma mass $O_B(b^{-18})$ absorbs this bound. The full real-place correction $O_H(e^{5y/2}Y_j^{-2})$ is $o_{H,k}(b^{-3/2}L^{-2})$, since $\min_j c_j>k\ge2$. Thus no extra archimedean scalar is required in (6).

For the original probe one has $W(H_y)+\sum_{p\le b}\mathcal P_p(H_y)=-S_H(y)$ **exactly** by the all-zero formula, since $e^{y+B}< b$, the lower support is positive, and both polar evaluations vanish. On the physical side the fixed-probe insertion theorem and the real-place anchor also give this expression for $t_b(H_y)$ up to an exponentially small error: the original polar row is zero for each reflected threshold since its seam arguments are nonpositive, and its fixed positive support gap suffices for the real-place formula. This argument does not require the stronger one-unit margin for the *completed* probe at arithmetic cutoff $b$. Our completed columns have cutoff $Y_j\gg b^2$ and satisfy that stronger margin at their own sieve. Subtracting the positive samples from the calibrated trace now gives (6) with the stated sign.

Finally, the [compact diagonal criterion](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/DiagonalMoments.md) gives $\Pi_b=-\int_{I_b}S_H(y)\,d\Gamma(y)+o_H(1)$ for its original first-prime row. The positive higher powers and the real-place term on that test tend to zero in Gamma mean, including the square term since $\int H=0$. By (6), $\Pi_b=-\overline R_{b,k}+o_{H,k}(1)$. Averaging over the integer index and applying that criterion proves (7). The zero exclusion would follow from an independent upper bound in (7). Increasing $k$ changes both the sieves and the weights, so (6) supplies no uniform decay in $k$ for the signed sum.

The [matrix replay](check_common_level_calibration.py) checks the six triangular jumps at the sites for $k=2,5,11$ using exact rational arithmetic. For the $d=\sqrt2$ family it checks (5) by independent quadrature and evaluates one seven-site matrix. After normalizing each row by its largest absolute entry, the smallest singular value is $1.2321\times10^{-4}$. Changing the truncation from 22 powers to 28 and reducing the integration step changes that matrix in operator norm by $4.56\times10^{-15}$. These floating-point checks illustrate the coefficients. The branch and jump arguments prove invertibility for the sites selected by the theorems.
