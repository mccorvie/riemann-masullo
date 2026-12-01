# Recovering a zero row from the full translation orbit

Fix the sieve endpoint $Y\ge3$ throughout. Let $k=g''-g/4$ be an original compact probe above zero, let $h_Q$ be its **untranslated** completed column, and put $q=1/2+z$ and $Z_Y(q)=\zeta(q)\prod_{p\le Y}(1-p^{-q})$. Extend the prime-sampling scalar to all real translations by
$$
 E_Y(y)=\sum_{p>Y}\sum_{j\ge1}(\log p)p^{-j/2}h_Q(-j\log p-y).
$$
On the physical measurement window this agrees with the complementary prime sum in the [signed comparison](SignedComparison.md). For $K(z)=\int e^{zt}k(t)dt$, its bilateral transform satisfies
$$
 B_Y(z)=\int_{\mathbb R}e^{-zy}E_Y(y)\,dy
       =K(z)Z_Y(q)\frac{-Z'_Y(1-q)}{Z_Y(1-q)},\qquad 0<\Re q<1.
$$
In particular, for a nontrivial zero $\rho$ of multiplicity $m$ and $w=\rho-1/2$ one has
$$
 B_Y^{(m-1)}(w)=Z_Y^{(m)}(\rho)K(w).
$$
This gives a finite-endpoint identity relating the completed measurements to the original detector. It requires the whole translation orbit, including translates outside the admissible local trace comparison.

To prove the transform identity, first take $\Re q<0$. Substitution $t=-j\log p-y$ supplies the Mellin transform of $h_Q$ and the prime series at $1-q$. The latter converges absolutely, and the completed column and its derivatives have tails of every fixed exponential order. To reach $0<\Re q<1$, use the functional equation $Z_Y(q)=m_Q(-z)Z_Y(1-q)$ with the reciprocal Tate factor in [the reflection formula](BuchstabTail.md). The resulting function $-K(z)m_Q(-z)Z_Y'(1-q)$ is holomorphic for $\Re q<1$. In that half-plane the finite denominators are nonzero and the gamma numerator has no poles. At $q=0$, the possible double pole of $Z'_Y(1-q)$ is canceled by the zero of $K$ at $z=-1/2$ and the zero of the reciprocal gamma factor there. Bounds from Stirling and the compact smoothing give rapid vertical decay on closed finite-width substrips. Moving the inversion line to the right for $y<0$ and to the left for $y>0$ proves absolute convergence of the defining bilateral integral in the asserted strip, also after multiplication by any fixed polynomial in $y$.

At the site $q=\rho$, the reflected logarithmic derivative in the formula has principal part $m/(z-w)$: $1-\rho$ is also a zero of order $m$, and reflection reverses the local coordinate. Multiplication by $Z_Y(q)$ gives the displayed derivative, including the multiplicity factor and the factorial. Consequently, if $m_{\alpha,s}(\rho)$ is the multiplicity retained in the true narrow quotient, the unperturbed wide-minus-narrow trace has the exact expression
$$
 \sum_{\rho}\big(m-m_{\alpha,s}(\rho)\big)
          \frac{B_Y^{(m-1)}(\rho-1/2)}{Z_Y^{(m)}(\rho)} .
$$
Distinct sites are summed once. The series is absolutely convergent because each quotient equals $K(\rho-1/2)$. At the edge of the strip $m_{\alpha,s}=\min(m,\lceil(s-1)/2\rceil)$; in the open interior all copies are retained. [Upstream strip trace](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec3.lean#L2810)

There is a cost to this recovery. For fixed $\rho=\sigma+i\gamma$, $0<\sigma<1$, the prime number theorem with partial summation gives
$$
 \log\left|\prod_{p\le Y}(1-p^{-\rho})\right|
   =-\Re\frac{Y^{1-\rho}}{(1-\rho)\log Y}+o_\rho(Y^{1-\sigma}/\log Y).
$$
Indeed the quadratic and higher terms in the logarithm cost $O_\rho(1+\sum_{p\le Y}p^{-2\sigma})=o_\rho(Y^{1-\sigma}/\log Y)$. The prime sum with first power has the displayed leading term by integrating $t^{-\rho}/\log t$; the prime-number-theorem discrepancy is of smaller order. For $Y=\exp(2\pi n/|\gamma|)$ the real part of the main fraction is positive and grows without bound. Hence $|Z_Y^{(m)}(\rho)|=|\zeta^{(m)}(\rho)\prod_{p\le Y}(1-p^{-\rho})|\to0$ on this sequence. Direct division has no bounded amplification factor uniform in $Y$. Controlling the signed combination on the original detector still needs an estimate that handles both this division and the unmeasured translations.
