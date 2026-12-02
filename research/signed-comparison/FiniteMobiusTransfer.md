# Finite undamped Möbius transfer to negative translations

The original compact rational detector can be recovered with summable error from finite physical observations of the coprime completion. The inverse uses real Möbius coefficients with no Abel damping. Its cutoff is exact in physical space. On the calibrated Gamma tests, every nonidentity translate lies wholly below the polar seam. The sign of their weighted sum remains to be estimated.

Fix the detector $H=(\partial^2-1/4)g$ of [the diagonal criterion](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/DiagonalMoments.md), supported in $(A,B)\subset(0,\log2)$, and put $H_y(t)=H(t-y)$. Use $\widehat f(z)=\int e^{zt}f(t)\,dt$. At a fixed $Y\ge3$, write $Q=\prod_{p\le Y}p$ and
$$
 h_v(t)=\sum_{(n,Q)=1}n^{-1/2}H(t+\log n-v),\qquad
 E_Y(v)=\sum_{p>Y}\sum_{j\ge1}(\log p)p^{-j/2}h_v(-j\log p).
$$
The latter is the [full-orbit complementary observation](TranslationRecovery.md). For $0\le y\le\log Y-B-1$ let $\mathcal D(y)=W(H_y)+\sum_{p,j\ge1}(\log p)p^{-j/2}H_y(j\log p)$. Here $W$ has density $e^{-|t|/2}/(1-e^{-2|t|})$ off the origin. Thus $\mathcal D(y)=-\sum_\rho m_\rho\widehat H_y(\rho-1/2)$ by the rational all-zero formula.

**Theorem.** For any integer $D\ge2$, set $c_d=\mathbf1_{(d,Q)=1}\mu(d)/\sqrt d$, $L=\log(2Y)$ and
$$
 \eta_{Y,D}=L^2\left(e^{-c\sqrt{\log D}}+D^{-1/(4L)}\right)
$$
for a sufficiently small absolute $c>0$. Uniformly throughout the stated translation range,
$$
 \mathcal D(y)=-\sum_{d\le D}c_d E_Y(y-\log d)+O_H(Ye^{y/2}\eta_{Y,D}).       \tag{1}
$$
Put $f=\sum_{d\le D}c_dh_{y-\log d}$ and $R=f-H_y$. The nonidentity terms of $R$ have exactly the coefficients
$$
 R(t)=\sum_{\substack{m>D\\(m,Q)=1}}\frac{H(t+\log m-y)}{\sqrt m}
                    \sum_{\substack{d\mid m\\d\le D}}\mu(d).                  \tag{2}
$$
In particular $R(t)=0$ for $t\ge y+B-\log D$, and also for $t\ge-1$. Every negative sample $R(-j\log p)$ for $p^j\le De^{-y-B}$ vanishes identically. Grouping by $m=dn$ at each fixed $t$ is a finite operation. For $1<m\le D$ the divisor sum is zero, and every surviving $m>1$ exceeds $Y$. This proves (2) including the right-closed cutoff.

## The reciprocal on the upper polar line

Let $s=1+i\tau$, $z=s-1/2$, $Z_Y(s)=\zeta(s)\prod_{p\le Y}(1-p^{-s})$ and $M_D(s)=\sum_{d\le D,(d,Q)=1}\mu(d)d^{-s}$. The exact transform is $\widehat R(z)=e^{yz}\widehat H(z)[Z_Y(s)M_D(s)-1]$, with the removable value taken after multiplication by $\widehat H$ at $s=1$.

The unconditional Mertens estimate $|\sum_{n\le x}\mu(n)|\ll x e^{-c_0\sqrt{\log x}}$ and partial summation give a boundary truncation error $O((1+|\tau|)e^{-c_1\sqrt{\log x}})$ for $\sum_{n\le x}\mu(n)n^{-s}-1/\zeta(s)$. Indeed the integral of $e^{-c_0\sqrt{\log u}}du/u$ from $x$ to infinity has the required bound after reducing $c_0$. Continuity from $\Re s>1$ identifies the boundary sum, including $1/\zeta(1)=0$. The error is $O(1+|\tau|)$ also when $x<1$ by the same integral starting at one. [Unconditional Mertens estimates](https://moore.pims.math.ca/lecture/video/explicit-estimates-mertens-function)

The Dirichlet convolution of $\mu$ with the indicator of integers having prime factors at most $Y$ has coefficient $\mathbf1_{(n,Q)=1}\mu(n)$, by the local Euler factors. Thus $M_D(s)=\sum_{a\ \mathrm{smooth}}a^{-s}\sum_{n\le D/a}\mu(n)n^{-s}$, with the first sum over these integers including $1$. For $a\le\sqrt D$ apply the preceding estimate at $x=D/a$. The total reciprocal mass is $\prod_{p\le Y}(1-1/p)^{-1}\ll L$. For $a>\sqrt D$ the reciprocal mass is at most
$$
 D^{-1/(4L)}\prod_{p\le Y}(1-p^{-1+1/(2L)})^{-1}\ll L D^{-1/(4L)}.
$$
For the last inequality compare logarithms of the products at $1-1/(2L)$ and $1$. Their difference is $O(L^{-1}\sum_{p\le Y}(\log p)/p)=O(1)$. This proves an $O((1+|\tau|)\eta_{Y,D}/L)$ error for $M_D(s)-1/Z_Y(s)$ on the boundary. The product $|\prod_{p\le Y}(1-p^{-s})|\le\prod_{p\le Y}(1+1/p)\ll L$, and $\widehat H(s-1/2)\zeta(s)$ decreases rapidly in height with a removable pole at $1$. Hence
$$
 |\widehat R(1/2+i\tau)|\ll_H e^{y/2}\eta_{Y,D}(1+|\tau|)^{-2}.              \tag{3}
$$
This argument uses convergent boundary sums and a finite inverse. [Mertens' product and weighted prime sums](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)

## Signs, deep samples and the physical comparison

The completed test $f$ annihilates all nontrivial zeta zeros and has zero lower polar moment. Its positive samples equal $H_y$. The [all-zero formula](SignedComparison.md) therefore gives
$$
 -\sum_{d\le D}c_d E_Y(y-\log d)-\mathcal D(y)
 =W(R)-\widehat R(1/2)+\sum_{p\le Y}(\log p)\sum_{j\ge1}p^{-j/2}R(-j\log p).       \tag{4}
$$
Apply Poisson summation to $e^{t/2}R(t)$ on the lattice $(\log p)\mathbb Z$. The nonnegative spatial sites vanish. The contribution of each base $p$ in (4) equals $\sum_{n\in\mathbb Z}\widehat R(1/2+2\pi i n/\log p)$, hence has magnitude at most $C_He^{y/2}\eta_{Y,D}(1+\log p)$ by (3). All terms have rapid tails at fixed $D,Y$ by the theta-column estimates. Also $\|e^{t/2}R\|_\infty\ll_H e^{y/2}\eta_{Y,D}$. On the support of $R$ the real-place weight after upper-pole subtraction is $e^{2t}/(1-e^{2t})$ against $e^{t/2}R(t)$. Thus its cost is $O_H(e^{y/2}\eta_{Y,D}\min(1,e^{2(y+B)}D^{-2}))$. Summing the prime bounds by Chebyshev gives (1).

On the compact window $I_b=[0,t+3h]$ of [the seven-endpoint calibration](CalibratedEndpoints.md), every endpoint lies in $b^{3/2}\le Y<b^2$, $e^{y/2}\ll_H\sqrt b$, and the required support margin holds. For $D=\lceil\exp(C(\log b)^2)\rceil$ with sufficiently large fixed $C$, (1) has error $O_H(b^{-2})$ uniformly in $y$. Every exponent $j\le c'\log b$ at every $p\le Y$ then vanishes from (4) by (2), for a fixed $c'>0$.

Write $G_{M,Y,v}$ for the finite sharp, continuum-corrected column on $H_v$ and $t_Y$ for the actual flat polar-free trace. Use $T=\log M=(1+b^2)^3$ for all terms. For $d>1$ with $c_d\ne0$ we have $d>Y$ and $v=y-\log d<-B-1$. Consequently both the finite and limiting columns lie wholly below $-1$, including the finite return. For every reflected threshold displacement in $[0,1]$ the unmasked polar-row integral equals the upper polar value, since its weight there is exactly $e^{t/2}$. There is no positive prime sample and the real-place kernel has a fixed gap. The anchor, moving-probe insertion and polar replacement proofs in [the signed comparison, (3)–(10)](SignedComparison.md) therefore give $t_Y(G_{M,Y,v})=-E_Y(v)$ up to the aperture error. More explicitly, in all three symbol estimates on $\Re z=0,\pm1/\log Y$, translation multiplies the unshifted transform by $e^{vz}$, of modulus at most $e^{|v|/\log Y}$. The real-place anchor uses its corresponding $L^1$ estimate and the uniform kernel bound away from zero. The finite-to-infinite replacement keeps its factor $M^{-1/\log Y}$, and the spatial-mask replacement keeps its exponential gain from $T/\log Y$. Thus the per-translate error is $O_H(\exp(C_H|v|/\log Y-c\sqrt Y/\log Y))$ on this aperture. The term $d=1$ uses the original signed comparison on its positive window. Since $|v|\le\log D+O_H(\log b)$ and $\sum_{d\le D}|c_d|\le2\sqrt D$, the total aperture error is $O_H(b^{-10})$. [Moving-probe insertion and its three symbol bounds](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-insertion/PrimeInsertion.md)

In particular (1) holds with $-E_Y(v)$ replaced by $t_Y(G_{M,Y,v})$. Combining it with the calibrated weights $a_j$ at the seven endpoints, the $d=1$ contribution has absolute Gamma mean $O_H(1/[b(\log b)^2])$. The original $\mathcal D$ therefore agrees with the remaining $d>1$ signed finite local combination to that same summable accuracy in absolute Gamma mean. These extra measurements are outside the original translation window. The [single-band calibration](CommonLevelCalibration.md) instead represents the original wide spectral trace by one sum of reflected higher prime powers. Both reconstructions leave the one-sided estimate on their respective signed observable open.

The [integer replay](check_finite_mobius_transfer.py) compares the exact forward-and-inverse dilation counts with (2) at right-closed cutoffs and tests the disappearing prime powers at the cutoff boundary.
