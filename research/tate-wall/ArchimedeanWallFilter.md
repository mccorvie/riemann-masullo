# Filtering the rational Tate wall on a fixed prime-free interval

Consider the rational real place, the trivial angular type and the order-zero matched two-ended reconstruction of §12.3, p. 514. Fix a nonempty open interval $I$ with $\overline I\subset(-\log 2,0)$. At every fixed half-width $0<\beta<1/2$, there are real probes $k_{N,\beta}\in C_c^\infty(I)$ that cancel the first $N$ nonconstant Bessel rows of **both** local cutoff walls, the observed principal row at index zero, and both printed polar moments. Their remaining Bessel and observed principal traces are bounded by

$$
 C\frac{B^N}{(N!)^2}.
$$

One additional derivative, normalized by a positive weighted mean of finitely many real Mellin samples, gives the same bound for the entire matched local trace. Calibrating that derivative from two actual finite local traces gives exact zero on the finite matched band for each sufficiently large aperture at fixed width and filter order. The wall bounds are uniform in $\beta$. The filters use $2N+1$ translates of a compact seed, with every fixed derivative norm bounded by $C_j A^N$. Every individual nonreal centered spectral site in the critical strip retains a nonzero Mellin sample. The filter and the bounds use only the archimedean rows and can be constructed without any information about the zeros. The trace statement uses the rational wall expansions posted on the open issue. [Low-pass and high-pass formulas (3) and (5)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250772017) · [Observed principal formula](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7251125020) · [Lean results for the low-pass crossing](https://github.com/mccorvie/riemann-masullo/pull/7904)

## The two grids

Write $d=1/2-\beta$, $p=1/2-2\beta=2d-1/2$, $s_n=1/2+2n$, $s'_n=p+2n$, and $d_n=d+2n$. Use $K(z)=\int k(r)e^{zr}\,dr$. At an exterior collar of depth $D\ge0$, the low-pass term is

$$
 B_{\mathrm{lo}}(D;k)=\sum_{n,m\ge1} c_n c_m\,
 \frac{G_{nm}}{d_n+d_m}e^{-(d_n+d_m)D}K(s_n),
 \qquad c_n=\frac{2(-1)^n\pi^{2n+d}}{n!\,\Gamma(n+d)},
$$

$$
 G_{nm}=\frac{(d_n-d)(d_m-d)}{(d_n+d_m)(d_n+d)(d_m+d)}.
$$

The high-pass crossing at the matching wall and the observed principal trace have the respective formulas

$$
 B_{\mathrm{hi}}(k)=\sum_{n,m\ge0}\frac{c_n c_m}{(d_n+d_m)^2}K(s'_n),
 \qquad P_{\mathrm{obs}}(k)=\sum_{n,m\ge0}\frac{d A_n A_m}{d+n+m}K(s'_n),
 \qquad A_n=\frac{(-1)^n\pi^{2n+d}}{n!\,\Gamma(n+d+1)}.
$$

These are three distinct terms. The matched local trace involves the first two. The matched local-minus-global formula already cancels the high-pass crossing and involves the first and third. [Two-wall calculation](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250772017) · [Signed discrepancy, equation (1)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7251125020)

## A finite filter with bounded support

Choose $u>0$ and a compact interval $J$ with $J+[0,2u]\subset I$. Take a real $g\in C_c^\infty(J)$ whose transform $G(z)$ has no zeros on $|\Re z|\le1/2$. For instance, translate into $J$ the distribution of a sum of independent uniforms on intervals of lengths $v_j=v 2^{-j}$, with $v$ smaller than the length of $J$, then multiply its density by $e^r$. Its transform is an exponential times the product of the entire functions $(e^{v_j(1+z)}-1)/(v_j(1+z))$. Each factor is nonzero on the strip and the deviations from one are summable on compact sets. On vertical lines of bounded real part the first $m$ factors give $O_m((1+|\Im z|)^{-m})$, while the other factors stay bounded in product. Fourier inversion gives a real smooth compact density. This choice only serves to retain every nonreal site simultaneously.

Form $k^0_\beta=(\partial_r^2-1/4)(\partial_r+p)g$. Its transform is $K^0_\beta(z)=(z^2-1/4)(p-z)G(z)$. Thus $K^0_\beta(\pm1/2)=K^0_\beta(p)=0$. All its derivative norms are bounded independently of $\beta$.

For $N\ge1$, write $h=u/N$ and $a_1=1/4, a_2=p/2\in(-1/4,1/4)$. For either $a$ define the real signed measure

$$
 \mu_{N,a}=\mathop{*}_{j=1}^N
 \frac{\delta_0-e^{-2h(j+a)}\delta_h}{1-e^{-2h(j+a)}},
 \qquad
 F_{N,a}(z)=\prod_{j=1}^N
 \frac{1-e^{-h(2(j+a)-z)}}{1-e^{-2h(j+a)}}.
$$

Use $k_{N,\beta}=k^0_\beta*\mu_{N,a_1}*\mu_{N,a_2}$. It is a linear combination of translates by $0,h,\ldots,2Nh=2u$. Its transform is $K_{N,\beta}=K^0_\beta F_{N,a_1}F_{N,a_2}$, so it kills $s_1,\ldots,s_N$ and $s'_1,\ldots,s'_N$ as well as the three base moments. Each zero of the factors in $F_{N,a}$ has real part $2(j+a)\ge3/2$. Every nonreal $w$ with $|\Re w|\le1/2$ therefore survives.

The mass of each filter is one. Its total variation is exactly

$$
 \|\mu_{N,a}\|_{\mathrm{TV}}=\prod_{j=1}^N\coth(h(j+a))
 \le \prod_{j=1}^N\left(1+\frac{4N}{3uj}\right)
 \le \left[e\left(1+\frac4{3u}\right)\right]^N.
$$

Nonzero coefficients at displacement $jh$ have sign $(-1)^j$, giving the equality. The bounds use $j+a\ge3j/4$, $\coth x\le1+1/x$ and $N!\ge(N/e)^N$. Young's inequality bounds every fixed $L^1$ or supremum derivative norm by $C_j A^N$ for an $A$ independent of $\beta$.

For $v=\max(\Re w,0)\le1/2$, the reverse triangle inequality and concavity of $1-e^{-t}$ on the positive real axis give

$$
 |F_{N,a}(w)|\ge\prod_{j=1}^N\left(1-\frac{v}{2(j+a)}\right)
 \ge c N^{-v/2}.
$$

The last inequality follows by taking logarithms, using the uniformly bounded sums of the squared fractions and $\sum_{j\le N}(j+a)^{-1}=\log N+O(1)$. The constant is uniform in $a,v$ and the ordinate. In particular the two filters cost at most a factor $c^{-2}N^v$ in the magnitude of a fixed surviving input sample. At left exterior sites each factor has modulus at least one.

## The remaining wall traces

Uniformly for $0<d<1/2$, gamma recurrence and compactness give

$$
 |c_n|\le C\frac{n(\pi^2)^n}{(n!)^2}\ (n\ge1),\quad |c_0|\le C,\qquad
 |A_n|\le C\frac{(\pi^2)^n}{(n!)^2}\ (n\ge0).
$$

The factor $G_{nm}$ lies between zero and $1/(d_n+d_m)$. In all three series the terms $n\le N$ vanish, including $n=0$ when it occurs. The surviving real arguments $s_n,s'_n$ are positive. Since the support lies in $I\subset(-\infty,0)$, $|K_{N,\beta}(s)|\le\|k_{N,\beta}\|_1\le C A^N$ for every $s\ge0$. On the remaining indices the rational factors in the three sums are uniformly bounded, including the $m=0$ terms. Sum $m$ absolutely and use

$$
 \sum_{n>N}\frac{n t^n}{(n!)^2}\le C_t\frac{B_t^N}{(N!)^2}\quad(t>0).
$$

For example, for all sufficiently large $N$ the ratio of consecutive summands is at most $1/2$, and finitely many smaller $N$ can be absorbed in $C_t$. Consequently, with $B$ depending on $u$,

$$
 |B_{\mathrm{lo}}(D;k_{N,\beta})|\le C\frac{B^N}{(N!)^2}e^{-(2N+4+2d)D},
 \qquad |B_{\mathrm{hi}}(k_{N,\beta})|+|P_{\mathrm{obs}}(k_{N,\beta})|
 \le C\frac{B^N}{(N!)^2}.
$$

The collar exponent uses $n\ge N+1,m\ge1$. Thus for any requested $M>0$, choosing $N=\lceil\kappa Y/\log Y\rceil$ with $2\kappa>M$ makes all three remainders $O(e^{-MY})$ as $Y\to\infty$. Here $Y$ indexes the requested accuracy. The derivative and coefficient costs are $e^{O(Y/\log Y)}$. This is a bound on the cofinal wall scalars. The aperture limits in the cited reconstruction are first taken at each fixed $N$. A joint finite-aperture schedule requires a rate uniform for these moving probes, or a separately chosen diagonal sequence. It also requires the corresponding global comparison.

## Canceling the real orbital scalar with finitely many samples

The same probes can make the **entire matched local trace** small. Use the nonnegative tilted density for $g$, so $G(s)>0$ on the real axis. Write $s_0=1/2$. On the prime-free negative support the geometric series for the real density converges uniformly, giving
$$
 \operatorname{Arch}(k)=\int_{-\infty}^0k(r)\frac{e^{r/2}}{1-e^{2r}}\,dr
 =\sum_{j\ge0}K(s_j).
$$
For $j>N$, every numerator in both grids of $F_{N,a}(s_j)$ is strictly negative. There are $2N$ such factors in the product of the two grids. Their denominators are positive. At those sites $s_j^2-1/4>0$ and $p-s_j<0$. It follows that $b_j=-K_{N,\beta}(s_j)>0$ for all $j>N$, independently of the width. [Real-place wall and complete matched trace, equation (7)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250772017)

Let $J_N\ge N+1$ be an integer or infinity. Use the positive weighted mean
$$
 \lambda_{N,J_N}=\frac{\sum_{N<j\le J_N}s_j b_j}{\sum_{N<j\le J_N} b_j}
 \ge s_{N+1},\qquad
 \widetilde k_{N,\beta}=k_{N,\beta}+\lambda_{N,J_N}^{-1}k'_{N,\beta}.
$$
All infinite sums here converge absolutely by the negative support. The new multiplier $1-z/\lambda_{N,J_N}$ kills the sum of the orbital samples with $N<j\le J_N$ exactly. It retains every nonreal centered spectral site. It has modulus at least one on $\Re z\le0$ and tends to one on fixed compact sets as $N\to\infty$. Since $\lambda_{N,J_N}^{-1}\le1/s_{N+1}$, every previous seminorm and Bessel bound continues to hold. This uniform control includes the added derivative.

For $J_N=\infty$, $\operatorname{Arch}(\widetilde k_{N,\beta})=0$ exactly. For a finite construction, let $-\eta<0$ be an upper support bound independent of $N,\beta$ and take
$$
 J_N=\max\left(N+1,\left\lceil N\log(N+2)/\eta\right\rceil\right).
$$
For $s\ge0$, $|K_{N,\beta}(s)|\le C A^N e^{-\eta s}$. Therefore
$$
 |\operatorname{Arch}(\widetilde k_{N,\beta})|
 \le C A^N\sum_{j>J_N}e^{-\eta s_j}\left(1+\frac{s_j}{s_{N+1}}\right)
 \le C_\eta A^N e^{-2\eta J_N}(1+J_N/N)
 \le C'\frac{(B')^N}{(N!)^2}.
$$
The last bound follows from $e^{-2\eta J_N}\le(N+2)^{-2N}$, absorbing the logarithmic factor into $(B')^N$. This construction uses $O_I(N\log(N+2))$ real Mellin samples of one sign. Errors in a numerical approximation to $1/\lambda_{N,J_N}$ enter the orbital scalar multiplied by $\operatorname{Arch}(k'_{N,\beta})$, whose absolute size is at most $C A^N$ by the fixed negative support.

For the cofinal local compression $L_\beta$ in the upstream equation (7), these bounds yield
$$
 |L_\beta(\widetilde k_{N,\beta})|
 =|\operatorname{Arch}(\widetilde k_{N,\beta})-\widetilde K_{N,\beta}(1/2)
     -B_{\mathrm{lo}}(0;\widetilde k_{N,\beta})-B_{\mathrm{hi}}(\widetilde k_{N,\beta})|
 \le C\frac{B^N}{(N!)^2}.
$$
The ordinary explicit formula on the same prime-free, two-pole-zero support says that the all-zero sum is $-\operatorname{Arch}(\widetilde k_{N,\beta})$. It is zero with the exact mean and has the same factorial bound with the finite mean. This is a cancellation of the **total** sum, even though every single nonreal zero still has a nonzero sample. The negative exterior subsum remains a separate observable. [Signed all-zero and half-plane comparisons following equation (7)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250772017) · [Transported half-plane trace](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250487080)

## Exact cancellation of the finite matched local trace

A second choice of the derivative coefficient uses two observations of the genuine finite local operator. Let $L_{\beta,R}(k)=\operatorname{Tr}_{H_\beta}(M_R C_k Q^{\mathrm{loc}}_{R,\beta})$, with tied annuli as in the cited reconstruction. Write $A_N=-\operatorname{Arch}(k_{N,\beta})=\sum_{j>N}b_j>0$ and $D_N=\operatorname{Arch}(k'_{N,\beta})=\sum_{j>N}s_j b_j\ge s_{N+1}A_N$. There exist constants $c,C>0$, independent of $N,\beta$, such that $A_N\ge c e^{-CN}$. Indeed, take just $j=2N$. The gap $s_{2N}-2(i+a)\ge2N$ for every $i\le N$ makes each numerator magnitude at least $e^{2u}-1$. All denominators are at most one. Since $g$ is nonnegative with some positive mass, $G(s_{2N})\ge e^{r_-s_{2N}}\int g$ for a fixed lower bound $r_-$ on its support. Finally $|(s_{2N}^2-1/4)(p-s_{2N})|\ge1$ uniformly. Multiplying the bounds proves the claim.

Both Bessel estimates apply to $k_{N,\beta}$ and to its derivative, because the derivative retains the same roots and obeys the same fixed-seminorm bound. Equation (7) of the two-wall calculation therefore gives
$$
 L_\beta(k_{N,\beta})=-A_N+O(\varepsilon_N),\qquad
 L_\beta(k'_{N,\beta})=D_N+O(\varepsilon_N),\qquad
 \varepsilon_N=B^N/(N!)^2.
$$
The error is $o(A_N)$ uniformly in $\beta$. Thus for all sufficiently large $N$ the first scalar is negative, the second positive, and their negative ratio is at most $2/s_{N+1}$. This ratio calibrates the cofinal trace to zero exactly.

The corresponding **finite** scalar is real for every real probe considered here. On weighted real-place half-densities let $Jf=\overline f$. The finite local band is the closure of inverse cosine transforms of the complex annular frequency core with its real mean-zero constraint. Conjugation preserves the core because the cosine kernel and the constraint are real, and hence it preserves the closed band and its orthogonal complement. Therefore $Q^{\mathrm{loc}}_{R,\beta}$ commutes with $J$. The real spatial multiplier $M_R$ and convolution by a real $k$ also commute with $J$, including the positive real weights of the flattened charts. Their trace-class product commutes with $J$. For any trace-class operator $T$ one has $\operatorname{Tr}(JTJ)=\overline{\operatorname{Tr}(T)}$, by taking the trace on the conjugated orthonormal basis. This proves reality without a self-adjointness assumption on the product. [Finite band, its real cosine core, and the convergence in (7)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250772017)

For every such $N$ and every fixed $0<\beta<1/2$, take $R$ sufficiently large that the finite-to-cofinal errors for the **two specified inputs** are each at most $\varepsilon_N$. This is possible by convergence for fixed compact tests. Set
$$
 c_{N,\beta,R}=-\frac{L_{\beta,R}(k_{N,\beta})}{L_{\beta,R}(k'_{N,\beta})},
 \qquad k^{\mathrm{fin}}_{N,\beta,R}
   =k_{N,\beta}+c_{N,\beta,R}k'_{N,\beta}.
$$
The denominator is positive, $0<c_{N,\beta,R}\le3/s_{N+1}$ for large $N$, and linearity gives the exact finite-stage equality
$$
 L_{\beta,R}(k^{\mathrm{fin}}_{N,\beta,R})=0 .
$$
The multiplier $1-c_{N,\beta,R}z$ preserves every nonreal spectral site, has modulus at least one on the left half-plane, and preserves all previously canceled real rows. Also $|L_\beta(k^{\mathrm{fin}}_{N,\beta,R})|\le(1+c_{N,\beta,R})\varepsilon_N$, by the chosen finite-to-cofinal errors and linearity. The Bessel bounds give $|\operatorname{Arch}(k^{\mathrm{fin}}_{N,\beta,R})|\le C'\varepsilon_N$, so the ordinary all-zero sum on this same input is that small. The threshold for $R$ may depend on both $N$ and $\beta$. The coefficient itself uses just the two genuine finite local traces. A prescribed aperture, an independently prescribed detector, and the signed exterior comparison still require additional estimates.

## What the filter does to bounded spectral heights

There is an explicit limit on each fixed compact set of Mellin variables. With $f(t)=(1-e^{-t})/t, f(0)=1$,

$$
 N^{z/2}F_{N,a}(z)\longrightarrow f(2u)^{-z/2}
 \frac{\Gamma(1+a)}{\Gamma(1+a-z/2)}.
$$

Indeed the factors $(2(j+a)-z)/(2(j+a))$ multiply to a gamma quotient. Its $N$-dependent ratio times $N^{z/2}$ tends to one uniformly on compact sets, including zeros of the reciprocal gamma factor by its entire continuation. The other factors are $f(2h(j+a)-hz)/f(2h(j+a))$. A fixed complex neighborhood of $[0,2u]$ admits a holomorphic logarithm of $f$. Taylor expansion there makes the total log ratio

$$
 -\frac{uz}{N}\sum_{j=1}^N(\log f)'(2u(j+a)/N)+O_{u,z}(N^{-1})
 \longrightarrow -\frac z2\log f(2u).
$$

The estimates hold uniformly on compact $z$-sets and for $a\in[-1/4,1/4]$. The two-grid normalization is $N^z$. It accounts for a known logarithmic translation and leaves an explicit nonzero multiplier at every nonreal centered site. Extending this compact-height limit to the entire zero sum calls for a separate tail estimate. [Gamma quotient asymptotics, DLMF §5.11(iii)](https://dlmf.nist.gov/5.11#iii)

## Cost of preserving a fixed sample

Every real or complex signed probe supported in a fixed interval $[r_-,r_+]\subset I$, with $K(5/2+2j)=0$ for $0\le j<N$, obeys for each fixed $z_*$ and $1<R<\coth((r_+-r_-)/2)$

$$
 |K(z_*)|\le C_{R,z_*,r_-,r_+}R^{-N}\|k\|_1.
$$

Set $x=e^{2r}\in[A_0,B_0]=[e^{2r_-},e^{2r_+}]$. The moment conditions kill every $e^{5r/2}Q(x)$ with $\deg Q<N$. On the Bernstein ellipse of parameter $R$ about $[A_0,B_0]$, the function $x^{(z_*-5/2)/2}$ is analytic since the ellipse stays in $\Re x>0$. The ellipse reaching zero has parameter $(\sqrt{B_0}+\sqrt{A_0})/(\sqrt{B_0}-\sqrt{A_0})=\coth((r_+-r_-)/2)$. Truncating its Chebyshev expansion at degree $N-1$ gives uniform error $C_R R^{-N}$. This follows by writing $x=(A_0+B_0)/2+(B_0-A_0)(t+t^{-1})/4$ and bounding Laurent coefficients on $|t|=R$ and $|t|=1/R$. Integrate the error against $e^{5r/2}k(r)\,dr$. In particular a fixed probe annihilating all the low-pass rows is zero by uniqueness of its entire Laplace transform. Maintaining a nonzero fixed sample to polynomial precision therefore has at least exponential cost in the number of exactly removed rows. The explicit filters have this exponential order.

## The residual comparison and combinations of observations

Let $\Delta_{\beta,N}$ denote the matched local-minus-global reconstruction in equation (1) of the observed principal calculation. Its exact spectral and local terms now give
$$
 \Delta_{\beta,N}=-\sum_{\Re w<-\beta}m_w K_{N,\beta}(w)
  +V_{\mathrm{ext}}(\beta;k_{N,\beta})
  +O\!\left(\frac{B^N}{(N!)^2}\right).
$$
The same identity and bound hold for the corrected probes $\widetilde k_{N,\beta}$. Here $V_{\mathrm{ext}}$ is the observation of the exterior Hardy model-space projection, conjugated by the lower Tate phase and the inverse principal factor and observed through the positive half-line. The two local terms absorbed into the error are $-B_{\mathrm{lo}}(0;k_{N,\beta})-P_{\mathrm{obs}}(k_{N,\beta})$. The high-pass terms have already canceled in this signed identity. [Matched discrepancy, equation (1)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7251125020)

For the *transported half-plane* global observation used immediately after equation (7) of the two-wall calculation, the discrepancy instead has the form $-\sum_{\Re w<-\beta}m_w\widetilde K_{N,\beta}(w)-B_{\mathrm{lo}}-B_{\mathrm{hi}}$ at generic widths. Its two local errors have the displayed factorial bound. The transported global observation and the two-ended source-band observation use different projections. Identifying either one with the printed symmetric-strip trace is an additional requirement. [Transported comparison after equation (7)](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7250772017) · [Two-ended global source band](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7251093338)

For any finite linear combination over widths or probes of the construction with the same seed and $N$, the sum of the absolute wall errors is bounded by $C B^N\sum_j |b_{j,Y}|/(N!)^2$, where $b_{j,Y}$ are the combination coefficients. The constants above are uniform for the widths. If $\sum_j|b_{j,Y}|\le e^{LY+o(Y)}$, choose $2\kappa>M+L$ to get an aggregate error $O(e^{-MY})$. This bound accounts for the amplification of the coefficients on the cofinal wall scalars. Passing to a prescribed finite aperture needs the aperture error after multiplication by the same coefficients. Using these tests to detect exterior zeros still needs a signed estimate on the two surviving spectral terms, uniform on the observation scales, and control of the inverse filter on growing height windows if the target is the original compact detector. Translating the probe beyond the prime-free interval also introduces the finite-place terms.

The order-zero reconstructed wall and the actual full-band compressed operators in the printed comparison have different identifications. PR #7929 gives the actual operators at a generic width an exact correction equal to the exterior sum, and #7930 shows how the three steps of p. 520 combine. An independent signed cancellation remains open. The arithmetic complementary-prime contribution computed in #7932 belongs to a separate comparison. [Actual operators at generic widths](https://github.com/mccorvie/riemann-masullo/pull/7929) · [Assembly of the three steps on p. 520](https://github.com/mccorvie/riemann-masullo/pull/7930) · [Complementary-prime contribution](https://github.com/mccorvie/riemann-masullo/pull/7932)

## Finite checks

The executable substitutes 114 selected roots with rational arithmetic, checks exact centering on 12 finite positive-weight arrays and compares the shifted-wall traces against their coefficient series. With 245 decimal digits the direct shifted expressions and the independently zeroed rows agree within $10^{-150}$ on the truncated Bessel series. Across three widths and three wall series, the largest absolute value at $N=16$ is $3.893429\times10^{-16}$. A spline example also checks the new orbital scalar by integrating the differential filter against the physical real-place density on eight polynomial pieces. At $N=3$ the physical integral and the Mellin tail agree within $10^{-42}$. The finite examples check signs and normalization. The estimates above control the infinite series. [Executable checks](check_archimedean_wall_filter.py)
