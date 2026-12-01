# Both signs in a fixed multiplicative window

Let $w=\rho-1/2$ run through the distinct centered nontrivial rational zeta zeros. Suppose $w_*=a+i\gamma$ is one of them, with $a>0$ and $\gamma>0$. For the ordinary-prime row $P(t)$, the economical average $A(e^t)$, or the rational spline observation extended to real $e^t$, write $D(t)$ for the observation. There are $L,c>0$ such that for both signs and every sufficiently large $T$,
$$
 \int_T^{T+L} e^{-at}D(t)_\pm\,dt\ \ge c.                         \tag{1}
$$
Thus each interval $[X,e^L X]$ contains an observation of each sign of size at least a constant times the local scale to the power $a$. The log-window length may be chosen $L\ll a^{-2}$ with an absolute implied constant. The positive mass $c$ and the starting scale may depend on the selected zero and detector. The window has a fixed multiplicative ratio even when the chosen zero has zeros strictly to its right. The proof adapts the compact positive-kernel method of Stechkin and Popov to these signed detector expansions. [Earlier window theorem](WindowOscillation.md) · [Rational spline](RationalSpline.md) · [Short ordinary-prime intervals](ShortPrimeIntervals.md)

## Relation to Stechkin and Popov

Stechkin and Popov proved the fixed-ratio signed-integral phenomenon for $R(x)=\psi(x)-x$. Write $\beta_{\max}=\sup_\rho\Re\rho$ in their uncentered convention. If $\beta_{\max}>1/2$ is unattained, their Theorem 10 gives $\int_x^{Ax}R(u)_\pm du>x^{1+\beta_{\max}-\varepsilon}$ for every fixed $A>1$, $\varepsilon>0$, and all sufficiently large $x$. If it is attained and $\beta_{\max}>1/2$, their Theorem 11 gives $\int_x^{A_1x}R(u)_\pm du\gg x^{1+\beta_{\max}}$ with $A_1=\exp(2\pi k_1)$, where $k_1$ sums $|\Im\rho|^{-1}$ over the distinct zeros on that line, including both signs of the ordinate. [Stechkin and Popov, *The asymptotic distribution of prime numbers on the average*, Theorems 10–11, p. 1034](https://www.mathnet.ru/links/da3f9b538a05557efb87b2d923fa2e71/rm1018_eng.pdf#page=10)

Their Lemma 7 constructs a nonnegative continuous kernel supported in $[-2\pi q,2\pi q]$, where $q$ sums reciprocal positive ordinates of the competing sites. Its transform preserves their selected pair and annihilates the other modes in the upper strip. They select a zero of least positive ordinate there, then translate the kernel over one period to obtain the two signs. Below we choose an arbitrary prescribed exterior pair. A modification of the interval density preserves the selected harmonic when another site on its vertical line has a dividing ordinate. The resulting formula applies to the compact prime rows, diagonal averages and rational spline. The construction also accommodates the finitely many shifted sites needed for exact additive prime intervals. [Stechkin and Popov, Lemma 7 and (49.4)–(55.4), pp. 1066–1068](https://www.mathnet.ru/links/da3f9b538a05557efb87b2d923fa2e71/rm1018_eng.pdf#page=42) · [Exact additive prime intervals](ShortPrimeIntervals.md)

## A positive compactly supported measure

For each $a>0$ one has
$$
 \sum_{\Re w\ge a,\ \Im w>0}\frac1{\Im w}<\infty .                 \tag{2}
$$
Indeed, for $\sigma=1/2+a$, Ingham's bound is $N(\sigma,U)\ll_\sigma U^{3(1-\sigma)/(2-\sigma)}\log^5(2U)$. Its power is strictly below one, so dyadic summation proves (2), even with multiplicities. [Ingham, 1940](https://doi.org/10.1093/qmath/os-11.1.201) · [Chourasiya and Simonič, introduction](https://arxiv.org/abs/2507.15184)

There is a uniform quantitative bound. Write $Z(a)$ for the sum in (2), and fix $0<a<1/2$. Simonič's Theorem 1 gives, for $U\ge H_0$ and $\sigma=1/2+a/2\le3/4$,
$$
 N(\sigma,2U)-N(\sigma,U)\ll U^{1-a/8}\log U+(\log U)^2
$$
with an absolute constant and a fixed $H_0$. His counting convention is $\Re\rho>\sigma$, which includes every $\Re\rho\ge1/2+a$ with this choice. For $U_j=2^jH_0$, division by $U_j$ and summation bound the contribution to $Z(a)$ above $H_0$. The series from $(\log U_j)^2/U_j$ is absolutely bounded. The main series is $\ll\sum_{j\ge0}(j+1)2^{-ja/8}=(1-2^{-a/8})^{-2}\ll a^{-2}$. The finitely many positive ordinates below the fixed height contribute an absolute constant uniformly in $a$. Hence $Z(a)\ll a^{-2}$, including multiplicities if desired. [Simonič, *Explicit zero density estimate for the Riemann zeta-function near the critical line*, Theorem 1, p. 2](https://arxiv.org/pdf/1910.08274#page=2)

We use the following construction. Suppose $\mathcal V$ is any countable set of sites $v=b+i\tau$, $\tau>0$, with $\sum_{v\in\mathcal V}\tau^{-1}<\infty$ and $w_*\notin\mathcal V$. For any $d>0$ there is a smooth, nonnegative probability density $g$ supported in
$$
 [0,S],\qquad S=d+2\pi\sum_{v\in\mathcal V}\tau^{-1},
$$
whose bilateral transform $\widehat g(z)=\int e^{zu}g(u)du$ vanishes at every $v,\bar v$ in the specified pairs and is nonzero at $w_*$.

For each $v$ put $\ell=2\pi/\tau$. On $[0,\ell]$ use the probability density proportional to $e^{-bu}$. Its transform vanishes at $v$. At $w_*$ it is nonzero unless $b=a$ and $\gamma/\tau$ is a positive integer. In that case $k=\gamma/\tau\ge2$ since $v\ne w_*$. Replace this factor by the probability density proportional to
$$
 e^{-bu}\left(1+\tfrac12\cos(k\tau u)\right).
$$
Fourier orthogonality on a period still gives zero at $v$, and the unnormalized value at $w_*$ is $\ell/4$. All factors are real.

Convolve these probability measures. One can realize the convolution as the law of the sum of independent variables supported on $[0,\ell_v]$. The sum converges absolutely for every outcome and belongs to $[0,\sum\ell_v]$. For the transform $Q_v$ of each factor one has $|Q_v(z)-1|\le |z|\ell_v e^{|z|\ell_v}$. Thus the product converges locally uniformly and its value at $w_*$ is nonzero. Convolution with a nonnegative smooth probability bump supported inside $[0,d]$ and inside an interval of length $<\pi/(2\gamma)$ gives $g$. The phases at $w_*$ on the bump occupy less than a quarter turn, so its transform there is nonzero. The empty product is the unit mass at zero.

## The signed observation

The cited detector formulas give, as $t\to\infty$,
$$
 D(t)=-\sum_w c_w e^{wt}+O(1),\qquad
 \sum_w|c_w|<\infty,\quad c_{\bar w}=\overline{c_w},\quad c_{w_*}\ne0.
$$
Take $\mathcal V$ to consist of all positive-imaginary sites with $\Re w\ge a$ other than $w_*$. Write $C_*=c_{w_*}\widehat g(w_*)$. Then
$$
 e^{-at}\int g(u)D(t+u)du=-2\Re(C_*e^{i\gamma t})+o(1).              \tag{3}
$$
Indeed the surviving terms strictly to the left tend individually to zero and are dominated by $e^{S/2}|c_w|$. The bounded error contributes $O(e^{-at})$. This proves the asymptotic on the whole real tail. Multiplicities are already in the coefficients.

In any $[T,T+2\pi/\gamma]$ choose $t$ at either extremum of the sinusoid. For all sufficiently large $T$, the appropriate signed integral of $D(t+u)$ against $g$ is at least $|C_*|e^{at}$. Positivity of $g$, its bounded density, and $u\le S$ give (1), for example with $L=2\pi/\gamma+S$ and $c=|C_*|e^{-aS}/\|g\|_\infty$. The period $2\pi/\gamma$ accounts for the single positive site omitted from the filter. Thus $L=d+2\pi Z(a)$ for distinct sites, and taking $d=1$ gives the claimed $O(a^{-2})$ bound. For up to $J$ real translates of each competing site the same accounting gives $L\le d+2\pi JZ(a)$ when only the unshifted target is omitted. These bounds control the physical cutoff ratio through $e^L$. The integral lower bound also applies when the largest real part is unattained. For the compact averages exact integer interpolation gives witnesses in $[\lfloor X\rfloor,\lfloor e^L X\rfloor]$. For the rational spline the interpolation error on a unit step is $O(X^{-1/2})$ and these same integer bounds apply. To require an integer witness at least $X$ for every real $X$, start at $\lceil X\rceil$ and enlarge the stated log width by one, which also gives $L\ll a^{-2}$.

Consequently any preassigned centers $T_k\to\infty$ and window lengths $L_k\to\infty$, however slowly, suffice for the following rational RH criterion. A bound $\int_{T_k}^{T_k+L_k} e^{-\epsilon t}D(t)_-dt=O_\epsilon(1)$ for every $\epsilon>0$ contradicts (1) at an exterior zero by choosing $0<\epsilon<a$. Under RH the observations are bounded, which gives the integral bound for every such choice. The zero-dependent $g$ enters the proof only. The signed prime observation and the chosen windows are specified without it.

If $\Theta=\sup_w\Re w>0$ is unattained, then for any fixed $L>0$ and $0<b<\Theta$ there is a selected $w_*$ with $a>b$ for which (1) holds on this prescribed width. To see this, take a sequence of zeros with $a\to\Theta$. Their positive ordinates tend to infinity by discreteness, and $\sum_{\Re w\ge a,\ \Im w>0}1/\Im w\to0$ by dominated convergence in (2) at any fixed positive lower abscissa. The support length and one period in the preceding proof can therefore both fit within $L$. When $\Theta>0$ is attained, use $a=\Theta$ in (1). The additional global bound $|D(t)|\ll e^{at}$ then shows that each of the sets $\{t\in[T,T+L]:\pm D(t)\ge c' e^{at}\}$ has Lebesgue measure bounded below uniformly in $T$, for a sufficiently small $c'>0$.

There is also an unconditional fixed-window conclusion for the project's detectors. In the exterior-zero case (1) already bounds both unnormalized local sign integrals below by a positive constant. Under RH the signed expansions have error $o(1)$. For the rational spline, the square row tends to $\tfrac12 M(1/2)=0$ by the ordinary prime number theorem on its compact interval, and the remaining higher powers and real-place contributions tend to zero. For the other two detectors the $o(1)$ remainder is part of their original expansions. The zero series is then a nonzero, absolutely convergent real trigonometric series with no constant frequency. Its mean is zero and its mean square is positive, by termwise averaging. It takes values of each sign separated from zero. Each sign recurs with bounded gaps and persists on intervals of a fixed positive length. To see recurrence, approximate the series uniformly by a finite trigonometric sum. The phase orbit of that sum is dense in its compact closure, and finitely many translates of any neighborhood of the identity cover the closure. The corresponding return times therefore have bounded gaps. Uniform continuity supplies the fixed length. Adding $o(1)$ preserves these conclusions for large $T$. Thus, in either case, some fixed multiplicative window contains ordinary-prime observations of each sign and nonvanishing magnitude at every sufficiently large scale.

Ingham's classical sign-change result for $\pi(x)-\operatorname{li}(x)$ when the rightmost abscissa is attained is described by Pintz. Quantitative relations for the ordinary prime-number-theorem remainder can also give effective thresholds or explicit dependence on the chosen zero. Here the nonzero product at $w_*$ and the starting scale are qualitative. [Pintz, *Sign changes of* $\pi(x)-\operatorname{li}x$](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1978.Pintz_4a.pdf) · [Schlage-Puchta, *Oscillations of the error term in the prime number theorem*](https://www.ipv.uni-rostock.de/storages/uni-rostock/Alle_MNF/Mathematik/Struktur/Lehrstuehle/Algebra/papers/Oscillations.pdf)

Kaczorowski obtained lower bounds for the cumulative count of sign changes of the unsmoothed prime-number-theorem remainder, including a distinction according to attainment of the rightmost zero abscissa. [Morrill, Platt and Trudgian, introduction](https://arxiv.org/abs/1910.14203)
