# Signed prime moments at real Laplace parameters

Masullo §12.3, p. 514, and Theorem 12.5.1.1, pp. 519–520. Work in the rational principal radial type. Write $w=\rho-\tfrac12$ for a distinct nontrivial zeta zero, $m_w$ for its multiplicity, and $\Theta=\sup_w\Re w$. Normalize the norm-one Haar mass to one, or lift a radial profile $f$ as $V^{-1}f(\log|g|)$ if that mass is $V$. Use the transform $h(z)=\int H(t)e^{zt}\,dt$. The all-zero explicit formula and the strip quotient trace with its actual retained multiplicities are the arithmetic inputs. For a polar-free profile supported strictly above norm one, the all-zero spectral trace equals **minus** the sum of the archimedean and finite local terms. [Translated formula and the individual prime terms](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7150535543) · [Fixed-width comparison and signs](https://github.com/mccorvie/riemann-masullo/issues/7353#issuecomment-7148058188)

There is one fixed real smooth compact profile $H$, and an explicit finite first-prime sum $\Pi_{N,b}$ for integers $N,b\ge1$, for which
$$
 \boxed{\quad \Theta=\lim_{b\to\infty}b\,\limsup_{N\to\infty}
      \frac{\log(1+\max(0,-\Pi_{N,b}))}{N}.\quad}                 \tag{1}
$$
Each observation uses one compact Bruhat test. A one-sided lower bound $\Pi_{N,b}\ge -C_b$ for all $N$ along any unbounded sequence of integers $b$ would suffice for rational zeta RH. So would a bound $-C_b\exp(\epsilon_b N/b)$ there with $\epsilon_b\to0$. Equation (1) proves the equivalence by the all-zero formula. An independent estimate for this signed finite sum at unbounded $b$ remains open.

Bombieri and Lagarias express Li's zero sums arithmetically using the Guinand–Weil formula. Sekatskii gives derivative criteria centered at general real parameters. Here the observable is the negative part of a *finite sum over first prime powers*, with a compact test for each $(N,b)$. The iterated rate measures the exterior abscissa even when the supremum is unattained. [Bombieri and Lagarias, *Complements to Li's Criterion*](https://websites.umich.edu/lagarias/doc/bombieri.pdf) · [Sekatskii, *Generalized Bombieri–Lagarias’ Theorem and Generalized Li’s Criterion*](https://arxiv.org/abs/1304.7895)

A [single-sequence version](DiagonalMoments.md) samples one order at each integer rate. The signed average through $X$ needs only primes at most $X$ in its shorter-cutoff form.

The [sparse observation theorem](SparseObservation.md) and the [prescribed-window theorem](WindowOscillation.md) reduce the one-sided estimate to finitely many compact prime tests in each of any chosen sequence of diverging windows. A [rational spline](RationalSpline.md) gives an unaveraged finite prime sum and an explicit height error. The [effective prime kernel](PrimeEstimate.md) identifies the signed weights of the original diagonal average.

## The compact global tests

Choose $0<A<B<\log 2$. A real $H\in C_c^\infty((A,B))$ can be chosen with $h(0)=h(-1/2)=h(1/2)=0$ and $h(w)\ne0$ at every nontrivial centered zero, independently of the divisor. Take a translated probability distribution $g$ made by convolving uniforms on $[0,\ell2^{-j}]$, $j\ge1$, with support strictly inside $(A,B)$. Its Fourier transform decays to every polynomial order by retaining finitely many box factors, so it has a smooth density. Each bilateral Laplace factor $(e^{\ell2^{-j}z}-1)/(\ell2^{-j}z)$ is zero only on the imaginary axis and the product converges locally with summable deviations from one. Set $H=(\partial^2-1/4)\partial(e^t g(t))$. The shifted box product has no zeros on the closed critical strip in centered coordinates. The additional polynomial is $-z(z^2-1/4)$. Ordinary zeta has no real zero in $(0,1)$, by the alternating eta series. This is the existing compact detector construction with short support and the zero moment included. [Prior construction](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7128949260) · [Fixed-test signed criterion](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7149073962)

Use $H_y(t)=H(t-y)$ and define the single global radial profile
$$
 F_{N,b}(t)=\int_0^{12N/b}
       \frac{b^N y^{N-1}e^{-by}}{(N-1)!}\,H_y(t)\,dy,\qquad
 \Pi_{N,b}=\sum_{p\le \exp(B+12N/b)}
                 \frac{\log p}{\sqrt p}\,F_{N,b}(\log p).       \tag{2}
$$
All powers of $p$ are separated below using the explicit formula. Formula (2) itself is a finite sum over ordinary primes. The convolution is $C_c^\infty$ with support in $[A,B+12N/b]$. Its three Mellin moments at $0,\pm1/2$ vanish exactly. All its unweighted $L^1$ and supremum derivative seminorms are bounded by the corresponding norms of $H$, because the truncated Gamma density has mass at most one. Its support avoids the norm-one classes.

## Moment identity and physical truncation

Put $c_w=m_w h(w)$. Vertical integration by parts on the closed critical strip and the classical $O(T\log(2+T))$ zero count give $\sum_w |c_w|<\infty$. Let $S(y)=\sum_w c_we^{wy}$. Its untruncated normalized Laplace moment at **real** parameter $b$ is
$$
 W_{N,b}=\int_0^\infty\frac{b^N y^{N-1}e^{-by}}{(N-1)!}S(y)\,dy
       =\sum_w c_w\left(\frac b{b-w}\right)^N.                 \tag{3}
$$
Absolute interchange is justified by $\sum|c_w|e^{y/2}$. Every $b$ in (3) is strictly in the domain of absolute convergence, also for the Euler first-prime sum. Indeed $\sum (\log p)\,p^{-1/2-b}(1+\log p)^{N-1}<\infty$ for fixed $b,N$; the positive log support below $\log2$ eliminates the lower endpoint correction when substituting $u=\log p-y$.

The discrepancy between (3) and the wide trace on the compact probe (2) obeys
$$
 |\mathrm{Tr}_{\mathrm{wide}}(F_{N,b})-W_{N,b}|\le
 \left(\sum_w |c_w|\right) (4e^{-3})^N.                       \tag{4}
$$
In the discarded integral put $d=b-1/2$. Split $e^{-dy}$ in half, use one half to pay $e^{-6dN/b}$, and integrate the other against the Gamma monomial. Since $d/b\ge1/2$, this costs at most $[(2b/d)e^{-6d/b}]^N\le(4e^{-3})^N$. Formula (4) also holds for any submultiset, including all retained or lost zero multiplicities, with the same majorant.

For the logarithmic translates, the finite terms are $P_k(y)=\sum_p(\log p)p^{-k/2}H(k\log p-y)$, $k\ge1$. The real-place term on positive support satisfies $A_\infty(y)=O_H(e^{-y/2})$ from its density $e^{-t/2}/(1-e^{-2t})$. Writing $R=e^{y/2}$ gives
$$
 P_2(y)=R^{-1}\sum_p(\log p)\frac{H(2\log(p/R))}{p/R}
     \ \longrightarrow\ \tfrac12\int H(u)\,du=0
$$
by the ordinary prime number theorem on a fixed compact multiplicative interval. It is bounded by Chebyshev's bound. For $k\ge3$ there are $O(1+y)$ possible $k$, $p\le \exp((y+B)/3)$, and the contribution per pair is $O_H((1+y)e^{-y/2})$. Thus $\sum_{k\ge3}|P_k(y)|=O_H((1+y)^2e^{-y/6})$. These estimates bound the sum of the real-place and higher-power terms uniformly in $y$. Its truncated Gamma average tends to zero for each fixed $b$, because the Gamma mass of any fixed bounded interval tends to zero as $N\to\infty$. The compact local formula with its two polar terms zero now gives
$$
 \Pi_{N,b}=-W_{N,b}+O_H(1)\quad(b,N\ge1),\qquad
 \Pi_{N,b}=-W_{N,b}+o_{b,H}(1)\quad(N\to\infty).              \tag{5}
$$
The archimedean density is in centered coordinates for the even rational type. [Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*, §2, p. 186](https://www.bdim.eu/item?fmt=pdf&id=RLIN_2000_9_11_3_183_0) · [Local density](https://github.com/mccorvie/riemann-masullo/issues/7353#issuecomment-7144393140) · [Classical prime number theorem](https://dlmf.nist.gov/27.12) · [Zero count](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)

## Two-sided excursions of the signed moments

For fixed $b\ge1$, let $d_b=\min_w|b-w|$, $q_b=b/d_b$. The discrete divisor has finitely many nearest sites and the remaining distances are separated from $d_b$. Their total in (3) is $O_H(q_b'{}^N)$ for some $q_b'<q_b$. The leading term is $q_b^N U_N$, where
$$
 U_N=\sum_{|b-w|=d_b} c_w e^{iN\theta_w},\qquad
 e^{i\theta_w}=\frac{d_b}{b-w}.
$$
The phases are distinct. No phase is one because the nontrivial zeta zeros are nonreal. Conjugate symmetry of the divisor and the reality of $H$ give real $U_N$. Its Cesàro mean is zero. Its Cesàro mean square is $\sum_{|b-w|=d_b}|c_w|^2>0$ by the finite geometric-series formula. Since $U_N$ is bounded, the means of its positive and negative parts have positive lower limits: use $|U_N|\ge U_N^2/\|U\|_\infty$ and $2(U_N)_\pm=|U_N|\pm U_N$. Thus $U_N$ exceeds a fixed positive constant and falls below its negative on two infinite subsequences.

For $q_b>1$, (5) gives exponentially large excursions of both signs at rate $\log q_b$. For $q_b\le1$, (3) and (5) give bounded moments. In particular at every $b$,
$$
 \limsup_{N\to\infty}N^{-1}\log(1+\max(0,-\Pi_{N,b}))
       =\max(0,\log q_b).                                       \tag{6}
$$
The upper bound in (1) follows from $d_b\ge b-\Theta$. For any fixed $w$ we have $d_b\le|b-w|$ and $b\log(b/|b-w|)\to\Re w$. Taking the supremum gives the reverse inequality. The functional equation gives $\Theta\ge0$ and identifies $\Theta=0$ with rational zeta RH. At a candidate $w=a+i\gamma$, $a>0$, the nearest cluster incurs $q_b>1$ for every $b>|w|^2/(2a)$. The argument uses no assumption that the rightmost real part is attained. [Classical zero symmetries](https://dlmf.nist.gov/25.10)

As an unconditional range for (2), verification of the critical line to height $T$ implies $d_b>b$ for every $b\le T^2$. A higher candidate has $|b-w|^2-b^2=|w|^2-2b\Re w>\gamma^2-b\ge0$, and the verified zeros have $\Re w=0$, $\gamma\ne0$. Thus the estimate below yields $|\Pi_{N,b}|=O_{H,b}(\kappa_b^N)$, with $\kappa_b<1$, for every integer $1\le b\le9\cdot10^{24}$ using the 2021 verification with $T=3\cdot10^{12}$. The verification gives a finite range of real Laplace parameters. [Platt and Trudgian, *Bull. London Math. Soc.* 53 (2021)](https://doi.org/10.1112/blms.12460)

There is also an unconditional bound uniform in both indices beyond this range. For $b>T^2$ put
$$
 A_b=\frac12-\frac{1}{55.241(\log\sqrt b)^{2/3}
                            (\log\log\sqrt b)^{1/3}}.
$$
Any site with $|b/(b-w)|>1$ has $\Re w>0$ and $T<|\Im w|<\sqrt b$, by the same disk inequality and the verified height. The explicit Vinogradov–Korobov region gives $\Re w\le A_b$ there. Consequently (3) and (5) imply
$$
 |\Pi_{N,b}|\le C_H(1-A_b/b)^{-N}+C_H
                  \qquad (b>T^2,\ N\ge1).
$$
Here $C_H$ is independent of $b,N$. This supplies a geometric rate $b\log(1/(1-A_b/b))$ tending to $1/2$, whereas (8) asks for a rate tending to zero. [Mossinghoff, Trudgian and Yang, *Explicit zero-free regions for the Riemann zeta-function*, Theorem 1.1](https://doi.org/10.1007/s40993-023-00498-y)

### Excursions in every long block at fixed $b$

For $q_b>1$ there is a block length depending only on the detector and $b$ such that every sufficiently late block of that length contains both signs of $q_b^{-N}\Pi_{N,b}$ bounded away from zero. To see this, normalize every spectral multiplier by $q_b$, writing the resulting real sequence $M_k=\sum_i a_i\lambda_i^k$ with $|\lambda_i|\le1$ and $\sum_i|a_i|<\infty$. Write $C_u=\sum_{\lambda_i=u}a_i$ for $|u|=1$. On the nearest cluster $C_1=0$ and some $C_u\ne0$ since the phases are distinct and nonreal or different from one. For $b_{N,j}=2^{-N}\binom Nj$, the rotated binomial block average $\sum_{j=0}^Nb_{N,j}\bar u^{m+j}M_{m+j}$ tends to $C_u$ uniformly in all starts $m$. In fact the multiplier on a row with $z=\bar u\lambda_i$ is $z^m((1+z)/2)^N$. Off $z=1$ it tends uniformly to zero in $m$ and is bounded by one. Dominated convergence proves the claim. The [Lean lemma](BinomialPhase.lean) checks this limit for arbitrary start sequences and absolutely summable rows.

Take $v=\overline{C_u}/|C_u|$. The weights $b_{N,j}(1\pm\Re(v\bar u^{m+j}))$ are nonnegative and have mass tending uniformly to one because $u\ne1$. Their weighted sums of $M_{m+j}$ tend uniformly to $\pm|C_u|$. A sufficiently large fixed $N$ therefore forces a sample of each sign throughout every block. The arithmetic sequence differs from $-M_k$ by an error tending to zero after normalization. This statement fixes $b$; it does not assert a common block length as $b$ increases.

## Check from the absolutely convergent Euler product

For $\Re s>1$ write $Q(s)=\sum_p(\log p)p^{-s}$ and $L(s)=-\zeta'(s)/\zeta(s)$. In that half-plane $L(s)=\sum_{k\ge1}Q(ks)$. Substitution of $u=\log p-y$ and $B<\log2$ give the exact Laplace transform of the translated first-prime row,
$$
 \int_0^\infty e^{-zy}P_1(y)\,dy
      =h(z)Q(1/2+z)\qquad(\Re z>1/2).
$$
Write $J(z)=h(z)Q(1/2+z)$. Chebyshev's bound gives $|P_1(y)|\le C_H e^{y/2}$. Differentiation under the absolutely convergent integral and the tail bound of (4) give
$$
 \Pi_{N,b}=\frac{(-1)^{N-1}b^N}{(N-1)!}\,J^{(N-1)}(b)
                 +O_H((4e^{-3})^N).
$$
The Euler identity continues $Q(s)$ meromorphically to $\Re s>1/3$ by
$$
 Q(s)=L(s)-L(2s)+\sum_{k\ge2}Q(2ks)-\sum_{k\ge3}Q(ks).
$$
Both remainder series converge normally there by absolute convergence and the geometric decay in $k$. In the closed disk $|z-b|\le b$, the only possible singularities of $J$ are the poles at centered nontrivial zeros $w$. The pole at $s=1$ is removed by $h(1/2)=0$. At the point of tangency $z=0$ the square term's pole is removed by $h(0)=0$, and $\zeta(1/2)\ne0$. All other points in the disk have $\Re z>0$, where $L(2s)$ is regular. At a site $w$ the residue is $-m_w h(w)$. Thus if $d_b>b$, $J$ is holomorphic on a larger concentric disk by compactness. Taylor's bound gives exponential decay of the actual first-prime sequence, including the compact truncation error. When $d_b<b$, removing the poles on the nearest circle in the Taylor coefficients gives the same leading sequence $-q_b^NU_N$ as (5), with an exponentially smaller remainder. This calculation verifies the first-prime sign and the origin of the zero-mass condition directly.

## The remaining geometric estimate

Fix any $\beta_b>0$ tending to zero, for example $\beta_b=1/(b+2)$. Let $T_{\beta_b,N,b}$ be the genuine strip quotient trace at that width and order three. Set $D_{N,b}=T_{\beta_b,N,b}+A_\infty(F_{N,b})+\sum_{p,k}(\log p)p^{-k/2}F_{N,b}(k\log p)$. This is the narrow trace plus the local terms in the normalization above. The explicit formula makes it the narrow-minus-wide trace. The retained strip multiplicities lie between zero and $m_w$, are supported on $|\Re w|\le\beta_b$, and are complete in the strip interior. Their edge cap depends only on the real part and multiplicity, hence is equal on conjugate sites. Thus the trace and $D_{N,b}$ are real. Equations (3)–(4) give
$$
 |T_{\beta_b,N,b}|\le C_H\left(\frac b{b-\beta_b}\right)^N
       +C_H(4e^{-3})^N                                             \tag{7}
$$
for every $b>\beta_b$. If $\Theta>0$, then for all sufficiently large $b$ the rate $\log q_b$ strictly exceeds $\log(b/(b-\beta_b))$ by (1) or directly by the bound with any fixed right-hand zero. Both large excursions survive in $D_{N,b}=T_{\beta_b,N,b}-W_{N,b}+O_H((4e^{-3})^N)$. If $\Theta=0$, the narrow trace retains every site and $D_{N,b}=0$. Thus (1) holds with $D_{N,b}$ replacing $\Pi_{N,b}$. In particular it suffices to establish geometrically, on one sequence $b\to\infty$, a lower bound
$$
 D_{N,b}\ge -C_b e^{\epsilon_b N/b}
       \quad\text{for all sufficiently large }N,\qquad \epsilon_b\to0.
                                                                    \tag{8}
$$
Equivalently one may ask that the negative-part growth in (1) have lower limit zero along $b\to\infty$ after multiplication by $b$. The known signed spectral-to-local comparison for a wide strip alone leaves (8) open. Functional-equation symmetry then includes both edges of every prescribed positive-width open strip once $\Theta=0$.

The M03 contribution on this test family has explicit uniform control. Its fixed-test translation estimate applied within (2) costs at most $C_s(1+N)^{s/2}2^N$, since the integration is over $y\le12N/b$ and the full Gamma expectation of $e^{y/2}$ is $(b/(b-1/2))^N\le2^N$. Take the common prime bound $Y_N=\lceil e^{12N+B+1}\rceil$ and $T=\log M=(1+Y_N)^3$ (or the larger M02 positive-order power). This includes every prime in (2) and absorbs that factor, even after summing $1+Y_N$ stages. This transfers the already proved **observed auxiliary correction** uniformly. The signed comparison with the actual geometric residual in (8) is further input. [M03 fixed-observer theorem](https://github.com/phi9t/riemann-masullo/blob/ff6de75ef5c9d21bd8a5eef78bfbaba1225520e0/research/global-wide-return/WideReturn.md)

## Resolving an individual site, including an edge

Fix a candidate $\lambda=a+i\gamma$ with $a>0$, a real $c>1/2$, $z_0=c+i\gamma$ and $r=c-a>0$. Write $\eta_w=r/(z_0-w)$. In (2) replace the Gamma multiplier by $r^N y^{N-1}e^{-z_0y}/(N-1)!$. With truncation at $K N$ for sufficiently large fixed $K$ the error is $O(q^N)$ for some $q<1$, by the same tail argument. This gives complex moments $V_N=\sum_w c_w\eta_w^N+O(q^N)$; for a signed width loss replace $c_w$ by the corresponding actual lost multiplicity times $h(w)$, with the sign appropriate to the chosen orientation.

Only the finitely many $w\ne\lambda$ in $|z_0-w|\le r$ can have $|\eta_w|\ge1$. Form the finite polynomial
$$
 P(X)=\prod_{\substack{w\ne\lambda\\ |z_0-w|\le r}}
                   \frac{X-\eta_w}{1-\eta_w}
       =\sum_{j=0}^J p_j X^j .
$$
It satisfies $P(1)=1$, kills the competing sites, and is bounded on the unit disk. Discreteness gives a gap below one in modulus for all remaining sites. Absolute summability yields, for a suitable $0<q_*<1$,
$$
 \sum_{j=0}^J p_j V_{N+j}=m_\lambda h(\lambda)+O(q_*^N).
$$
Here $V_N$ denotes the **wide spectral** moment. On the finite first-prime observation with the same complex multiplier, the filtered limit is $-m_\lambda h(\lambda)$. Indeed $P_1(y)=-S(y)+R(y)$ with $R$ bounded, and integrating $R$ against the absolute value of this Gamma weight costs $O_H((r/c)^N)$, exponentially small because $r=c-a<c$. Truncation remains exponentially small for large fixed $K$. This agrees with the negative residue of the prime Laplace transform at $\lambda$. The two growth exponents above already use this arithmetic sign.

Thus finite neighboring moments of one seed extract the chosen site through the full trace multiplicity even if another zero lies farther to the right. A lost-multiplicity trace extracts that multiplicity instead, so taking a strictly smaller width recovers the full order at a putative edge. The extraction polynomial may depend on the finitely many competing sites. Neither (1) nor (8) uses that polynomial or any knowledge of their locations. Existing results provide ordinary horizontal Abel boundary extraction and single-site two-ended division with different test families. [Boundary Cesàro criterion](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7152386933) · [Two-ended source division](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7255416119)

The [numerical check](check_abel_moments.py) evaluates (2) at $N=4,b=8$ using Gauss–Legendre quadrature for a compact four-translate test with the same three vanishing moments. It compares with the derivative of the Möbius-inverted zeta logarithmic derivative by independent multiprecision quadrature. With prime bound $678$ the values agreed at $-0.002439409204447$ within $2.1\cdot10^{-17}$. A separate finite divisor with one competing site inside the target disk recovered the complex coefficient at $N=100$ within $1.3\cdot10^{-26}$. These calculations test the normalizations and filter on finite inputs.

## Fixed windows and prescribed short intervals

A positive compact filter isolates a hypothetical exterior zero even if other zeros lie farther right. This gives both signs of the observation in every sufficiently large window of fixed multiplicative width. Applied before counting prime powers, the filter also gives surplus and deficit in ordinary-prime intervals of the same prescribed integer length, with bounds uniform over that length. A separate Gaussian frequency observation recovers the exterior abscissa as an ordinary limit on any prescribed sequence of scales. [Positive compact filter](CompactZeroFilter.md) · [Ordinary-prime intervals](ShortPrimeIntervals.md) · [Gaussian frequency observations](GaussianFrequency.md)
