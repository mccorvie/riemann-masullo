# Prime observations at preassigned scales with arbitrarily few frequencies

Let $t_k$ be any prescribed sequence of positive real numbers tending to infinity. At each scale $X_k=e^{t_k}$ take a growing list of rational frequencies. The list may grow arbitrarily slowly. Four positive translation averages of the **same signed compact prime test** per frequency suffice to recover the exterior zero abscissa as an ordinary limit along these scales. A frequency where one zero dominates also recovers the complex zero and its multiplicity from two complex prime sums. No phase-alignment subsequence is needed.

## What is measured

Use the explicit real spline $K$ of the [rational spline theorem](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/RationalSpline.md). Fix $0<\kappa<1$ and $0<v\le\kappa^2/8$. For $t>0$, $I_t=[(1-\kappa)t,(1+\kappa)t]$, put
$$
 P(y)=e^{-y/2}\sum_{p\le e^y}(\log p)K(pe^{-y}),\qquad
 d\mu_t(y)=\frac{\exp(-(y-t)^2/(2vt))}{\sqrt{2\pi vt}}\,dy .
$$
Define a real base $B(t)$ and a complex frequency observation $J(t,r)$ by
$$
 B(t)=\int_{I_t}P(y)\,d\mu_t(y),\qquad
 J(t,r)=\int_{I_t}P(y)e^{-ir(y-t)}\,d\mu_t(y).
$$
For $\omega\in\{1,-1,i,-i\}$ set $P_\omega(t,r)=B(t)+\Re(\omega J(t,r))$. These four masks on translations have values $1+\Re(\omega e^{-ir(y-t)})\in[0,2]$. Each observation is **one finite linear sum over ordinary primes**, with real weight calculated by integrating a known function independently of the primes. Only $p\le X^{1+\kappa}$ occur, where $X=e^t$. The lower end of the support is $p\ge (33/32)^{-15}X^{1-\kappa}$. In particular one can fix the relative width $\kappa$ in log scale as small as desired before choosing the centers. This trades a wider interval of prime sizes for fewer observations than the Gauss rule in the [prescribed-window theorem](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/WindowOscillation.md).

Let $r_1,r_2,\ldots$ be an enumeration of the nonnegative rationals, $N_k$ any positive integers tending to infinity, and $u_\pm=\max(0,\pm u)$. For either sign define the observed maximum
$$
 D_k^\pm=\max_{j\le N_k,\ \omega\in\{1,-1,i,-i\}}
                P_\omega(t_k,r_j)_\pm .
$$
Write $\Theta=\sup_w\Re w$ for the distinct centered nontrivial zeta zeros $w=\rho-1/2$. Then
$$
 \boxed{\displaystyle
   \lim_{k\to\infty}\frac{\log(1+D_k^-)}{t_k}
   =\lim_{k\to\infty}\frac{\log(1+D_k^+)}{t_k}
   = f_v(\Theta),\qquad f_v(x)=x+\tfrac12v x^2 .}                    \tag{1}
$$
Consequently a subpower bound for the negative observations at one such sequence of scales would suffice for rational RH. In fact it suffices to bound the four negative parts separately for each *fixed* rational frequency by $O_{r,\epsilon}(e^{\epsilon t_k})$ for each $\epsilon>0$, with no uniformity in the frequency. Under RH all observations are uniformly bounded. The count $4N_k$ is a count of linear tests; evaluating one such test can involve many primes.

## How a frequency selects a zero

By the explicit formula for this spline, on $y\ge\log2$ one has
$$
 P(y)=-\sum_w c_we^{wy}+O(1),\qquad c_w=m_w M(1/2+w)\ne0,
$$
where $M$ is its Mellin transform, the arithmetic sign is negative, and $\sum_w|c_w|(1+|w|)<\infty$. Indeed $M(\beta+i\gamma)\ll(1+|\gamma|)^{-10}$ on the critical strip. The square and higher prime-power terms and the archimedean correction are bounded. This is the real-index version of the cited spline theorem. In particular $|P(y)|\ll e^{\Theta y}$ on the measured intervals for large $t$, so $|P_\omega(t,r)|\ll e^{f_v(\Theta)t}$ by the Gaussian moment identity.

Write $w=x+i\gamma$ and define
$$
 E_w(r)=w+\tfrac v2(w-ir)^2,\qquad
 g_w(r)=\Re E_w(r)=f_v(x)-\tfrac v2(\gamma-r)^2,\qquad
 g(r)=\max_w g_w(r).
$$
On any compact frequency interval all but finitely many $g_w$ tend uniformly to $-\infty$ in height. Thus the maximum is attained and locally depends on finitely many sites. Distinct sites have distinct profiles. If they have different ordinates the difference of profiles is affine with nonzero slope. At the same ordinate $f_v$ is strictly increasing on $[-1/2,1/2]$. The maximum therefore has a unique site away from a locally finite set of tie points.

On the full real line the Gaussian integral of $e^{wy-ir(y-t)}$ is $e^{tE_w(r)}$. Replacing the integral over $I_t$ for each spectral mode by this full integral makes an exponentially small error uniformly in $w,r$, summed with the absolutely summable $|c_w|$. In detail, after absolute values the tilted Gaussian has mean $t+vtx$, variance $vt$, and multiplier $e^{tf_v(x)}$. Each omitted tail is bounded by
$$
 \exp\{t[f_v(1/2)-(\kappa-v/2)^2/(2v)]\}.
$$
The exponent is strictly negative for $0<v\le\kappa^2/8$, $\kappa<1$, since $\kappa-v/2\ge15\kappa/16$ and $f_v(1/2)\le 33/64$. Multiplying the omitted integrand by $1+|y-t|$ still costs only a polynomial in $t$ with an exponentially decaying remainder, by Gaussian tail integration. The bounded arithmetic remainder contributes $O(1)$ to the truncated observation. Therefore, uniformly for real $r$,
$$
 J(t,r)=-\sum_w c_we^{tE_w(r)}+O(1).                              \tag{2}
$$
At any $r$ with $g(r)>0$ and a unique maximizing site $w_r$, it follows that
$$
 J(t,r)=-c_{w_r}e^{tE_{w_r}(r)}(1+O_r(e^{-\delta_r t}))              \tag{3}
$$
for some $\delta_r>0$. Discreteness gives a gap below $g(r)$ and absolute summability bounds all other sites at once. The positive growth also absorbs the bounded error.

## Both signs at every sufficiently late chosen scale

Put $G=f_v(\Theta)$. Since the zeta zeros have nonzero ordinates bounded away from zero, $g(0)<G$. Indeed, for $\gamma_0=\inf_w|\Im w|>0$,
$g(0)\le G-v\gamma_0^2/2$. The discreteness of the divisor in the closed critical strip and the absence of real nontrivial zeros justify $\gamma_0>0$. Hence $|B(t)|\ll\exp[t\max(0,g(0))]$.

Suppose $\Theta>0$. For every $q$ with $\max(0,g(0))<q<G$, choose a site $w$ with $f_v(\Re w)>q$ and, by conjugation, positive ordinate $\gamma$. In a neighborhood of $\gamma$ one still has $g(r)>q$. Choose a rational $r$ there avoiding the locally finite tie set. By (3), $|J(t,r)|\gg_r e^{g(r)t}$. Among the four masks, the largest real projection is at least $|J|/\sqrt2$, and its opposite is available. The base $B(t)$ has strictly lower growth. Thus for **all** sufficiently large $t$ some masks have values at least $c_r e^{g(r)t}$ and at most $-c_r e^{g(r)t}$. The rational $r$ is fixed independently of $t$ and the choice of centers. It eventually belongs to every growing prefix. Letting $q\uparrow G$ proves both lower limits in (1). When $\Theta=0$, the pointwise upper bound and nonnegativity of $\log(1+D_k^\pm)$ suffice. This proof also gives the stated fixed-frequency version of the criterion.

## Recovering the selected site from prime sums

Form a second complex prime observation by differentiating the known frequency weight,
$$
 J_r'(t,r)=\int_{I_t}-i(y-t) P(y)e^{-ir(y-t)}\,d\mu_t(y).
$$
If $g(r)>0$ and $w_r$ is unique, define
$$
 \widehat w_t=ir+\frac{i}{vt}\frac{J_r'(t,r)}{J(t,r)} .
$$
Then $\widehat w_t=w_r+O_r(e^{-\delta'_r t})$ for some $\delta'_r>0$. Indeed differentiating the spectral Gaussian gives the multiplier $-ivt(w-ir)$ at each site. The arithmetic remainder in the derivative is $O(\sqrt t)$ by the first absolute Gaussian moment. The previous tail estimate and $\sum |c_w|(1+|w|)<\infty$ justify the calculation and the divided estimate. For sufficiently large $t$ the denominator is nonzero by (3). Consequently
$$
 \lim_{t\to\infty}\frac{-J(t,r)\,\exp[-tE_{\widehat w_t}(r)]}
                         {M(1/2+\widehat w_t)}=m_{w_r}.
$$
The exponential accuracy ensures $t(E_{\widehat w_t}-E_{w_r})\to0$ and the Mellin factor is nonzero at the limiting site. The same formulas apply along any prescribed $t_k\to\infty$. They recover exposed growing sites for this family of frequency profiles; a site hidden below another profile requires a different reconstruction.

The [finite check](check_gaussian_frequency.py) verifies the derivative and sign conventions on a prescribed conjugate spectrum and evaluates a compact modulated ordinary-prime sum in two orders. The criterion leaves open the independent arithmetic estimate for these nonnegative translation averages of the signed prime input.
