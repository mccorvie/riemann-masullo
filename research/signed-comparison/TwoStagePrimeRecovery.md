# Recovering the original ordinary-prime test from two finite local traces

For each sufficiently large index, take two sharp reflected prime sets with the same arithmetic sieve and physical aperture. Their trace difference on one compact completed input recovers the original ordinary-prime observation with a summable absolute error. Thus the one-sided prime criterion can be stated directly for a difference of finite completed local traces. In (4), every prime base and the entire arithmetic sieve are bounded by the observation index $b$. Six calibration equations give absolute Gamma-mean error $O_H(b^{-3/2}(\log b)^{-9})$. Increasing the fixed number of equations gives any prescribed inverse power. An exact identity keeps the original global input when both measurements include a narrow trace.

Let $H=(\partial^2-\tfrac14)g$ be the original detector, with $g$ supported in $(A,B)\subset(0,\log 2)$, and write $H_y=H(\cdot-y)$. For each sufficiently large integer $b$, set
$$
 N=\lfloor b(\log b-B-1)\rfloor,\quad t=N/b,\quad h=t/\sqrt b,\quad
 Z=e^{t+A/2},\quad Y=b^{4/3},\quad \ell=\log Y.
$$
Use the shape-$N$, rate-$b$ Gamma measure on $I=[0,t+3h]$, without renormalizing. Write $\tau_R$ for the real flat polar-free local trace with primes through $R$, and $\Delta\tau=\tau_Y-\tau_Z$. Both stages use the same physical masks, $T=\log M=(1+Y)^3$, and the same arithmetic primorial $Q=\prod_{p\le Y}p$. [DiagonalMoments.md](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/DiagonalMoments.md#L74)

There is a finite sharp completion $C_y$, with coefficients constant throughout $I$, such that for $P_1(y)=\sum_p(\log p)p^{-1/2}H(\log p-y)$,
$$
 \int_I\left(
 |\Delta\tau(C_y)-P_1(y)|+
 |\Delta\tau(C_y-H_y)|
 \right)d\Gamma(y)
 \ll_H b^{-7/6}(\log b)^{-9}.
 \tag{1}
$$
For every genuine narrow strip trace $\mathcal N$ of positive width and order $s>1$, the mixed measurement is
$$
 (\mathcal N+\tau_Z)(H_y-C_y)+(\mathcal N+\tau_Y)(C_y)
 =\mathcal N(H_y)+\tau_Z(H_y)+\Delta\tau(C_y).
 \tag{2}
$$
The two compact global inputs sum to $H_y$ before taking any trace. This preserves every retained multiplicity, including at the strip edges. The second term of (1) bounds the error relative to $(\mathcal N+\tau_Y)(H_y)$. [Strip trace theorem](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/RiemannMasullo/Ch10_TraceSpectral/Sec3.lean#L2810)

**Proof.** For a primitive $u$, write $k_y[u]=((\partial^2-\tfrac14)u)(\cdot-y)$, $G_y[u]$ for its finite sharp coprime completion including the negative continuum return, and $h_y[u]$ for the unrestricted coprime sum. Define the normalized reflected contribution
$$
 R_u(y)=e^{-y/2}\sum_{Z<p\le Y}(\log p)
             \sum_{m\ge1}p^{-m/2}h_y[u](-m\log p).
$$
Put $y_*=t+4h$. Throughout $0\le y\le y_*$, one has $y+B+1<\ell$. The completed and original profiles therefore agree at every positive sample. Fixed-$Q$ prime insertion gives
$$
 \Delta\tau(G_y[u]-k_y[u])
   =+e^{y/2}R_u(y)+O_u(e^{-c\sqrt Y/\ell}).
 \tag{3}
$$
This increment formula permits $Z<e^{y+B}$. With $D=-\partial-\tfrac12$, differentiation gives $R'_u=R_{Du}$ by the rapid negative tail at fixed $Q$. [Finite completion](SignedComparison.md) · [Fixed-modulus prime insertion](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-insertion/PrimeInsertion.md#L102)

Write $\widehat u(z)=\int e^{zv}u(v)\,dv$ and $\mathscr B(x)=\sum_{m\ge1}\omega'(m+x)$. If $\widehat u$ has order $r$ at $1/2$, the retained Buchstab asymptotic gives, locally uniformly for $0<y/\ell<1$,
$$
 \frac{\ell^{r+2}}Y R_u(y)
 =\frac{\widehat u^{(r)}(1/2)}{r!}\mathscr B^{(r)}(y/\ell)+o(1).
$$
The sign is that of the retained negative samples. Equation (3) of the cited Buchstab calculation has the opposite orientation for complementary primes. Indeed, removing bases $p\le Z$ from the full retained sum costs $O_u(Z/\ell)$ after the $e^{-y/2}$ normalization. The sieve jump hits at most one power per prime because the support length is less than $\log 2$. The regular terms and remainder cost $O_u(\ell^{-2}\sum_{m\ge1}p^{-m/\ell})=O_u(1/(\ell\log p))$ per base before its $\log p$ weight. Chebyshev’s bound finishes the estimate, and $Z\asymp b$ makes it negligible at every fixed logarithmic order. The same calculation gives $|R_u|\ll_u Y/\ell$ on the whole window. [BuchstabTail.md](BuchstabTail.md)

Choose a real $\phi\in C_c^\infty((0,A/4))$ with $\widehat\phi(0)=0<\widehat\phi(1/2)$, for example the negative derivative of a nonzero nonnegative bump. Let $P$ be the degree-six Taylor polynomial at zero of $\widehat g(1/2+x)/\widehat\phi(1/2+x)$. Then $u_*=g-P(D)\phi$ vanishes to order at least seven in Mellin transform at $1/2$. Set
$$
 u_b=u_*+\sum_{j=1}^6 a_jD^j\phi,\qquad C_y=G_y[u_b].
$$
Choose the six coefficients by setting the left side of (3) to zero at $y_*$ for $u=D^iu_b,\ 0\le i<6$. The differences $G_{y_*}[D^iu_b]-k_{y_*}[D^iu_b]$ are supported on the negative half-line. All finite profiles and their differences use one aperture, including for the six equations. After scaling entry $(i,j)$ by $e^{-y_*/2}\ell^{i+j+2}/Y$, the matrix tends to $\widehat\phi(1/2)\mathscr B^{(i+j)}(3/4)$. Up to alternating row and column signs this is a positive definite moment matrix for $1,v,\ldots,v^5$, with measure $v e^{-3v/4}d\nu(v)$, where $-\mathscr B(x)=\int e^{-xv}d\nu(v)$ and $\nu$ has positive density on $v>0$. The seven vanished moments of $u_*$ then give $a_j=O(\ell^{j-7})$ by scaling row $i$ by $e^{-y_*/2}\ell^{i+9}/Y$. In particular $\widehat u_b(1/2)=0$ exactly, so both polar moments of the finite completion vanish. [BuchstabPeriod.md](BuchstabPeriod.md) · [Finite polar identities](SignedComparison.md)

On $[t-6h,y_*]$, the ratios $y/\ell$ tend uniformly to $3/4$. The derivative bounds above give $|R_{u_b}^{(6)}|\ll Y\ell^{-15}$, and (3) makes derivatives zero through order five at $y_*$ up to exponentially small errors. Taylor’s formula therefore costs $O(\sqrt b\,Yh^6\ell^{-15})$, the rate in (1). Below $t-6h$, Gamma mass is at most $e^{-18t}$, which absorbs the crude $O(\sqrt b\,Y)$ bound. Finally, the auxiliary profiles lie below $\log Z$ on all of $I$. On the central interval the original first-prime support lies strictly between $\log Z$ and $\ell$, while $2\log Z>y_*+B$ excludes every higher positive power from the increment. On the central window the increment for the original input is $+P_1(y)$ up to the finite-aperture comparison error. The difference of the positive profiles for $u_b$ and $g$ contributes no term to this increment, since its support is strictly below $\log Z$ on $I$. Their negative samples in the original compact probes also vanish. Below the central window Chebyshev bounds all these original increments by $O_H(\sqrt b)$, absorbed by the Gamma tail. This proves (1). [Gamma tail estimate](CalibratedEndpoints.md)

Replacing the first-prime observation by this completed increment changes the diagonal average through $X$ by $O_H(X^{-1})$. The independent one-sided lower bound for the signed increment remains open, even in this rational principal case.


The trace identity (2) is linear in the original compact input at each fixed width. Its use requires measuring the uncompleted residual $H_y-C_y$ as well as the completed input. To prove the rational exterior-zero statement from (1), it would suffice to show independently that the index mean of the signed local increments is bounded below by $-C_\epsilon X^\epsilon$ for every $\epsilon>0$. The calibration controls the difference between the local increment and the prime observation. It supplies no independent sign for their common leading term. [Original one-sided criterion](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/DiagonalMoments.md)

## Both finite stages use only primes through the index

**Corollary.** Set $Y=b$, $\ell=\log b$, $T=\log M=(1+b)^3$, and keep $Z=e^{t+A/2}$. Both reflected stages and the arithmetic primorial now use only primes at most $b$. With six calibration equations the right side of (1) improves to $O_H(b^{-3/2}\ell^{-9})$, and (2) holds unchanged. More generally every fixed integer $J\ge6$ admits a completion $C_y$ with $J$ calibration equations for which
$$
 \int_I\left(|(\tau_b-\tau_Z)(C_y)-P_1(y)|+
 |(\tau_b-\tau_Z)(C_y-H_y)|\right)d\Gamma(y)
 \ll_{H,J} b^{3/2-J/2}\ell^{-J-3}.                                 \tag{4}
$$
This gives any prescribed fixed inverse power of $b$ by choosing $J$ before taking the limit. Coefficients are constant over $I$ and both polar evaluations of the finite completion vanish exactly. All prime powers of bases in the two sets enter their geometric traces.

To verify the endpoint asymptotic, fix $K>0$, $t-Kh\le y\le y_*$ and write $D=-\partial-1/2$ as above. For every fixed compact primitive $v$ supported in a compact subinterval of $(0,B)$ and integer $r\ge0$,
$$
 \frac{\ell^{r+2}}bR_{D^r v}(y)
  \longrightarrow (1-\kappa)\widehat v(1/2)\mathscr B^{(r)}(1-),
 \qquad \kappa=e^{A/2-B-1}\in(0,1),                                \tag{5}
$$
uniformly on this central interval. This also treats a primitive $u$ vanishing to Mellin order at least $r$ at $1/2$. The first $r$ moments of $e^{w/2}u(w)$ then vanish. Integrating it from $-\infty$ $r$ times produces a compact function, since the polynomial tail of the antiderivative is zero. Choosing its sign and multiplying by $e^{-w/2}$ gives $u=D^rv$ on the same containing interval, with $\widehat v(1/2)=\widehat u^{(r)}(1/2)/r!$.

In the sifted-integer formula let $F_v(w)=e^{w/2}(v'(w)-v(w)/2)$. Then $F_{D^rv}=(-\partial)^r F_v$ and $\int F_v=-\widehat v(1/2)$. For $Z<p\le b$ the argument $y+n\log p$ is at least $2\ell-O_{H,K}(1)$, so both the atom and the jump at $\ell$ vanish on the central interval. For each fixed $n\ge1$, throughout these primes and $w\in\operatorname{supp}v$,
$$
 \frac{y+n\log p+w}{\ell}=n+1+
          \frac{y-\ell+n\log(p/b)+w}{\ell}\longrightarrow (n+1)- .
$$
Indeed $Z/b\to\kappa>0$ and the numerator of the fraction on the right is at most $-1+o(1)$. Thus all primes in the band approach the same left branch, including at the derivative jumps of the early powers. For any fixed finite set of $n$, the arguments stay on those branches throughout the support for large $b$. For all remaining sufficiently large $n$ the arguments are at least $n/2$, beyond the integer crossings affecting the first $r+1$ derivatives of $\omega$. The differentiated delay equation gives a common summable bound $C_r e^{-c n}$ there. In the regular term integrate by parts $r$ times in $w$. This gives a factor $\ell^{-r}$ and the derivative $\omega^{(r+1)}$. The arbitrarily high order version of the smooth sifted-integer remainder, taken as $O_{H,r}(\ell^{-r-3}e^{-(y+n\log p)/\ell})$, sums to $O_{H,r}(b\ell^{-r-3})$. The ordinary prime number theorem gives $b^{-1}\sum_{Z<p\le b}\log p\to1-\kappa$. Dominated convergence proves (5), with its positive retained-sample sign. The same argument from the interior shows $\sum_{n\ge1}\omega^{(r+1)}((n+1)-)=\mathscr B^{(r)}(1-)$. [Higher-order sifted-integer estimate](BuchstabTail.md)

Choose the degree-$J$ Taylor polynomial in the construction of $u_*$, use auxiliaries $D^j\phi$ for $1\le j\le J$, and impose the derivative equations for $0\le i<J$. Their normalized entries now tend to $(1-\kappa)\widehat\phi(1/2)\mathscr B^{(i+j)}(1-)$. The Stieltjes representation extends these left derivatives to $x=1$ by dominated convergence. Up to row and column signs the matrix is the Gram matrix of $1,w,\ldots,w^{J-1}$ for the positive measure $w e^{-w}d\nu(w)$ times the same nonzero factor $(1-\kappa)\widehat\phi(1/2)$. It is positive definite because that measure has positive density on $(0,\infty)$. Thus the finite coefficients have $a_j=O_{H,J}(\ell^{j-J-1})$. The vanishing order $J+1$ of $u_*$ and (5) at each fixed derivative order give $\sup|R_{u_b}^{(J)}|\ll_{H,J} b\ell^{-2J-3}$. [Buchstab derivative measure](BuchstabPeriod.md)

The fixed-modulus insertion estimate (3) still applies with $Y=b$. Specifically, $y+B\le\ell-1+o(1)$ makes all positive samples of the completion agree with its input. Its arithmetic modulus, reflected primes and fixed-derivative translated symbols meet the insertion theorem at the common aperture. This increment uses no identification of an individual completed trace with its full complementary sum at cutoff $b$. On $t-Kh\le y\le t+3h$, Taylor's formula costs $O_{H,J,K}(\sqrt b\,b\,h^J\ell^{-2J-3})$, exactly the scale in (4). With $K=2J$ the lower Gamma mass is at most $e^{-K^2t/2}$ for large $b$, absorbing the crude $O_{H,J}(b^{3/2})$ bound there. The original support lies strictly above $\log Z$ on this central interval and below $\ell$ throughout $I$, and the auxiliary positive supports lie below $\log Z$ throughout $I$. Also $2\log Z>y_*+B$. The same positive-sample comparison proves (4), while its exact mixed narrow identity is (2).

The [endpoint numerical check](check_two_stage_endpoint.py) computes the left limits from the delay equation and compares them with the Stieltjes moments. It also evaluates the normalized sum over the actual band $Z<p\le b$ for three finite indices. The proof of the common factor $1-\kappa$ and of (4) uses (5).

## Both signs occur for the actual local increments

Define $d_b=\int_I (\tau_b-\tau_Z)(C_y)\,d\Gamma(y)$ for the six-equation construction and $C=B+1$. There are $D>1$ and $c>0$ such that for every sufficiently large $X$ there are integers $b_+,b_-\in[X,DX]$ with $d_{b_+}\ge c$ and $d_{b_-}\le-c$. In the presence of a zero $\rho=1/2+a+i\gamma$ with $a>0$, one can instead require $d_{b_+}\ge c X^a$ and $d_{b_-}\le-c X^a$, allowing the constants to depend on the zero. Thus either sign of a proposed pointwise monotonicity law for these measured trace increments fails even on arbitrarily late intervals.

Indeed (4) and the original single-index Gamma concentration estimate give
$$
 d_b=P_1(\log b-C)+O_H((1+\log b)/\sqrt b).
$$
For the concentration estimate, Taylor expand $P_1$ about $\log b-C$, use the shape-$N$ mean and variance and the Chebyshev bounds $|P_1^{(r)}(y)|\ll_H e^{y/2}$ for $r=0,1,2$. The exponential tilt controls the second-order remainder and the discarded upper Gamma tail. For real $v\ge0$, choosing the nearest integer $b$ to $e^{v+C}$ changes the argument by $O(1/b)$ and the value of $P_1$ by $O_H(1/\sqrt b)$. Apply the compact-filter fixed-window theorem for $P_1(v)$ and put its fixed log interval inside $[\log X-C,\log(DX)-C]$ with a fixed margin at both ends for rounding. If every zero is on the line, the signed trigonometric series has zero mean, positive mean square and bounded-gap recurrence at both signs. An exterior zero gives the stronger lower magnitudes above. The open subpower lower estimate permits such bounded sign changes. [Single-index concentration](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/PrimeEstimate.md) · [Fixed-window theorem for the original detector](https://github.com/phi9t/riemann-masullo/blob/e74bc91f5f44f0eb307a9b3bdbbaf1c7280eceb0/research/prime-moments/CompactZeroFilter.md)
