# Recovering original zero rows inside the physical translation window

Fix $0<a<b$, $g\in C_c^\infty((a,b))$, $k=g''-g/4$ and $H_f(z)=\int e^{zv}f(v)\,dv$. Write $\ell=\log Y$, and use the complementary-prime measurement $\mathcal E_Y^g(y)$ of the [signed comparison](SignedComparison.md). Its normalization is

$$
 L_Y(g,\lambda)=\frac{\ell^2}{Y e^{\lambda\ell/2}}\mathcal E_Y^g(\lambda\ell),
 \qquad F(v)=e^{v/2}(g'(v)-g(v)/2),\qquad \mu_j=\int v^j F(v)\,dv .
$$

For every fixed integer $R\ge0$, $R+1$ measurements of this same probe at a single sieve endpoint recover $\mu_0,\ldots,\mu_R$ asymptotically, with an explicit matrix depending only on Buchstab's function and $\log Y$. Use the translation ratios $\lambda_i=(i+1)/(R+2)$ for $0\le i\le R$. They obey $0\le\lambda_i\ell\le\ell-b-1$ for all sufficiently large $Y$. The negative of the actual flat polar-free trace on the sharply completed probe gives the same result on the aperture path of the [signed comparison, (10)](SignedComparison.md).

## The filter at one sieve endpoint

Let $\omega$ be Buchstab's function, zero below one, and take its ordinary derivatives on the open intervals between successive integers. Define

$$
 A_{ij}(\ell)=\frac{1}{j!}\sum_{d=0}^{R-j}\frac{(-1)^d}{\ell^d}
           \sum_{m\ge1}m^d\omega^{(j+d+1)}(m+\lambda_i),
 \qquad D(\ell)=\operatorname{diag}(1,\ell^{-1},\ldots,\ell^{-R}).
$$

Every inner series converges absolutely. With $L_i=L_Y(g,\lambda_i)$ and $\mu=(\mu_j)_{j=0}^R$,

$$
 L=A(\ell)D(\ell)\mu+O_{g,R}(\ell^{-R-1}).                        \tag{1}
$$

The inverse of $A(\ell)$ exists and has bounded norm for all sufficiently large $Y$, with a bound allowed to depend on $R$. In particular the explicit estimate $\widehat\mu=D(\ell)^{-1}A(\ell)^{-1}L$ satisfies

$$
 |\widehat\mu_j-\mu_j|\le C_{g,R}\ell^{j-R-1},\qquad 0\le j\le R. \tag{2}
$$

An additive error of size $\eta$ in the maximum norm of the normalized measurement vector adds at most $C_R\ell^j\eta$ to this bound. All measurements lie in the physical window and refer to the same $Q=\prod_{p\le Y}p$. The coefficients in (1) depend only on $R$, $Y$ and Buchstab’s function.

### Expansion of the prime average

Put $y=\lambda\ell$ for $\lambda$ in a fixed compact subinterval of $(0,1)$. The smooth sifted-integer formula and the signs of the retained negative samples in the [Buchstab calculation, (2)–(3)](BuchstabTail.md) give, at any fixed order $R$,

$$
 L_Y(g,\lambda)=\frac1Y\sum_{p\le Y}\log p\sum_{m\ge1}\int F(v)
       \omega'_{\mathrm{reg}}\!\left(m+\lambda+\frac{v+m\log(p/Y)}{\ell}\right)dv
      + O_{g,R}(\ell^{-R-1}).                                      \tag{3}
$$

Indeed the strengthened smooth-sieving remainder is $O_{g,R}(\ell^{-R-3}e^{-(y+m\log p)/\ell})$ before summation. The prime and power sum of the exponential weights with $\log p$ costs $O(Y)$. The sieve jump contributes $O_g(\ell Y^{-\lambda})$ after normalization. The positive prime samples, the archimedean term and its nonpolar correction are exponentially small in $\ell$ in this normalization. The sign in (3) includes the change from the retained trace to the complementary-prime distribution.

Restrict first to $p>Y/\ell^A$ and $m\le C\log\ell$, with $A,C$ chosen in terms of $R$. The sum for the omitted small primes before division by $Y$ is $O_g(\ell\pi(Y/\ell^A))$. The remaining large-$m$ tail is $O_g(Ye^{-C\log\ell/2})$, by the exponential bound for $\omega'_{\mathrm{reg}}$ in (3). On the restricted set the displacement from $m+\lambda$ throughout the support of $F$ is $O_{g,R}((\log\ell)^2/\ell)$. All arguments stay on their smooth branches. The delay equation gives exponentially decreasing bounds in $m$ for every fixed derivative used below, uniformly on these branch segments. One obtains these bounds by differentiating $u\omega'(u)=\omega(u-1)-\omega(u)$ repeatedly, starting with the factorial bound for $\omega'$ on the unit intervals.

Taylor expand $\omega'$ to order $R$ in this displacement. Its averaged remainder is $O_{g,R}(\ell^{-R-1})$ because

$$
 \frac1Y\sum_{p\le Y}\log p\,(1+\log(Y/p))^{R+1}=O_R(1),\qquad
 \sum_{m\ge1}(1+m)^{R+1}e^{-m/2}<\infty.
$$

The first bound follows by partial summation from $\sum_{p\le x}\log p\ll x$. The polynomial terms extend to all $p\le Y$ and $m\ge1$ within the same error by increasing $A,C$. For instance, on the omitted bases the powers of $\log(Y/p)$ cost at most $\ell^R$, and the total base weight is $O(Y/\ell^A)$. For each fixed nonnegative integer $d$ and any fixed $N$,

$$
 \frac1Y\sum_{p\le Y}\log p\,(\log(p/Y))^d=(-1)^d d!+O_{d,N}(\ell^{-N}).
$$

For this equality the range below $\sqrt Y$ costs $O_d(Y^{-1/2}(1+\ell)^d)$. On the remaining range apply the prime number theorem with its classical remainder and partial summation, then use $\int_0^1(\log t)^d dt=(-1)^d d!$. In the term of Taylor order $j+d$, selecting $v^j(m\log(p/Y))^d$ gives the coefficient $1/(j!d!)$. These two formulas give precisely (1).

### Why the matrix is invertible

Write $B(x)=\sum_{m\ge1}\omega'(m+x)$. The limiting matrix in (1) has entries $A_{ij}(\infty)=B^{(j)}(\lambda_i)/j!$. The [Stieltjes representation](BuchstabPeriod.md) gives

$$
  (-1)^{j+1} B^{(j)}(\lambda_i)=\int_{(0,\infty)} v^j e^{-\lambda_i v}\,d\nu(v),
$$

where $d\nu(v)=\mathbf{1}_{(0,\infty)}(v)\,v(1-e^{-v})^{-1}d\mu_{\mathrm{St}}(v)$, excluding the atom of $\mu_{\mathrm{St}}$ at zero, and $\mu_{\mathrm{St}}$ has strictly positive density for $v>0$. All these integrals are absolutely convergent. Write $n=R+1$, $\delta=1/(R+2)$. Expanding the two determinants and permuting the integration variables gives

$$
 \det\!\left[\int e^{-\lambda_i v}v^j d\nu(v)\right]_{i,j=0}^{R}
 =\frac1{n!}\int \det[e^{-\lambda_i v_k}]_{i,k}\,
      \det[v_k^j]_{k,j}\prod_{k=0}^{R}d\nu(v_k).
$$

On $v_0<\cdots<v_R$, the second determinant is a positive Vandermonde. The first is $\prod_k e^{-\delta v_k}$ times the Vandermonde in the strictly decreasing numbers $e^{-\delta v_k}$, with sign $(-1)^{n(n-1)/2}$. Their product is symmetric in the $v_k$ and has one strict sign off the diagonals. The integral is nonzero. Thus the limiting matrix is invertible, and (1) gives (2). Replacing $\mathcal E_Y^g$ by the negative of the associated physical trace incurs an additional error $O_g(\ell^2e^{-c\sqrt Y/\ell}/Y)$ in the measurement vector, within (1) for every fixed $R$.

## Original narrow and omitted rows

For each nontrivial zero $\rho$, let $w=\rho-1/2$. Integration by parts gives the entire identity

$$
 H_k(w)=(1-\rho)\int e^{(\rho-1)v}F(v)\,dv .
$$

The scalar recovered from the measurements for this site is

$$
 \widehat K_{Y,R}(\rho)=(1-\rho)\sum_{j=0}^{R}\frac{(\rho-1)^j}{j!}\widehat\mu_j.
$$

With $q=|1-\rho|$, its error for all sufficiently large $Y$ is at most

$$
 q\,\|F\|_1\frac{(bq)^{R+1}}{(R+1)!}
 +C_{g,R}\,q\sum_{j=0}^{R}\frac{q^j}{j!}\ell^{j-R-1}.              \tag{4}
$$

In Taylor's integral remainder the factor $e^{\theta(\rho-1)v}$ has modulus at most one for $v>0$, $0\le\theta\le1$. This proves (4), with no division by the primorial at $\rho$. First taking $Y\to\infty$ and then $R\to\infty$ recovers $H_k(w)$, uniformly on each fixed bounded set of zero sites. An original translation by any fixed $u\ge0$ contributes the explicit factor $e^{wu}$.

In particular let $c_\rho=m_{\alpha,s}(\rho)$ for the narrow quotient or $c_\rho=m_\rho-m_{\alpha,s}(\rho)$ for the omitted part. With the distinct sites and their specified multiplicities from the [strip trace](TranslationRecovery.md), the original translated trace has the formula

$$
 \sum_\rho c_\rho e^{wu}H_k(w)=
 \lim_{H\to\infty}\lim_{R\to\infty}\lim_{Y\to\infty}
 \sum_{|\Im\rho|\le H}c_\rho e^{wu}\widehat K_{Y,R}(\rho).          \tag{5}
$$

The inner limits are over finitely many sites. The outer sum converges absolutely by rapid vertical decay of the compact smooth test and the usual zero count with multiplicities. This use of the spectral labels in the target row requires their specified values. Formula (5) recovers the coefficients on the original detector from the physical completed measurements. The approximation order, output height and output translation in (4)–(5) are fixed when taking the sieve limit. The independent bound on growing translated prime averages in the [diagonal criterion](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/prime-moments/DiagonalMoments.md) remains open.

## Conditioning on interior translation ratios

The factor $\ell^j$ for a perturbation in the $j$-th recovered moment is necessary on this data scale. Let $J\Subset(0,1)$ be any fixed compact interval. Choose $\phi\in C_c^\infty((a,b))$ with $H_\phi(1/2)\ne0$, and $g_j=(-\partial-1/2)^j\phi$. The first $j$ moments $\mu_0,\ldots,\mu_{j-1}$ vanish, and $\mu_j=-j!H_\phi(1/2)\ne0$. The locally uniform [higher-moment theorem](BuchstabTail.md) gives $\|L_Y(g_j,\cdot)\|_{C(J)}=O_{\phi,j,J}(\ell^{-j})$. Any method consistent at both this probe and the zero probe, recovering $\mu_j$ from these normalized data, must consequently have Lipschitz constants $\gg_{\phi,j,J}\ell^j$ if it is Lipschitz. The same lower bound holds for any subset of the interior samples with the maximum norm.

Fix a nontrivial zero site $w$. The seed $\phi$ may also be chosen with $H_\phi(w)\ne0$, for example a nonnegative bump of sufficiently short support. Since $H_{g_j}(w)=(w-1/2)^jH_\phi(w)\ne0$, each $g_j$ has a nonzero original row there. Applying the preceding estimate for arbitrarily large fixed $j$ shows that a single sequence of Lipschitz reconstructions consistent on every compact probe for this site must have its Lipschitz constants in the normalized $C(J)$ norm grow faster than every fixed power of $\log Y$. This expresses the price of recovering unrestricted probes as the approximation order increases.

## Recovery on a fixed bounded interval of translations

Every fixed interval $0\le y\le L$ with $L>0$ also determines the original rows as $Y\to\infty$. Write
$$
 \mathcal L_Y(y)=L_Y(g,y/\ell),\qquad M_F(z)=\int e^{zv}F(v)\,dv
       =-(z+1)H_g(z+1/2).
$$
At bounded $y$ the first two terms of the physical measurement are
$$
 \mathcal L_Y(y)=-H_g(1/2)B(0+)+\tfrac14 e^{-y/2}H_g(0)
                    +O_{g,L}(\ell^{-1}).                             \tag{6}
$$
Higher orders give $H_g(1/2-1/m)$ for each $m\ge2$. These sites accumulate at $1/2$.

For $R\ge0$ set $m=R+2$, $h=L/(2R+1)$, $S_h f(y)=f(y+h)$ and
$$
 P_R(X)=(X-1)^{R+1}\prod_{d=2}^{R+1}(X-e^{-h/d}).
$$
An empty product equals one. Then, with $s_m=1/2-1/m$,
$$
 \boxed{\quad
 \frac{m!\,\ell^R (P_R(S_h)\mathcal L_Y)(0)}
      {(-m)^R(1-1/m)P_R(e^{-h/m})}
       =H_g(s_m)+O_{g,R,L}(\ell^{-1}).
 \quad}                                                             \tag{7}
$$
The denominator is nonzero, and the degree of $P_R$ is $2R+1$. Formula (7) therefore uses $2R+2$ samples of the same probe at one sieve endpoint, all inside $[0,L]$. An additive error $\eta$ in these normalized samples costs at most $C_{R,L}\ell^R\eta$ in (7).

### Uniform passage from the discrete prime average

Let $\Phi=\omega'_{\mathrm{reg}}$ on the smooth branches and choose its right-continuous values at the integers. It has bounded variation on the entire real axis. The jumps of $\Phi$ occur at 1 and 2, its derivative is bounded on either side of each breakpoint, and its fixed-order derivatives decrease exponentially on successive unit intervals. These one-sided bounds follow from the differentiated delay equation used in (3). For each fixed $N$, there is $C_N$ such that, with $M=\lceil C_N\log\ell\rceil$, uniformly on the **whole** admissible interval $0\le y\le\ell-b-1$,
$$
 \mathcal L_Y(y)=\sum_{d=1}^{M}\int F(v)\int_0^\infty e^{-s}
           \Phi\!\left(d+\frac{y+v-ds}{\ell}\right)ds\,dv
             +O_{g,N}(\ell^{-N}).                                    \tag{8}
$$

To justify the local terms in (8), increase the order of the smooth-sieving remainder in (3). The atom in the rough-number measure is absent since $v>0$ and $y+d\log p>0$. The sieve jump in the normalized measurement is, up to sign,
$$
 \frac{\ell}{Y}\sum_{n\ge1}\Lambda(n)F(\log(X/n)),\qquad X=Ye^{-y}.
$$
The identity $\int e^{-v}F(v)dv=0$ cancels its continuous main term. The [uniform jump estimate](AdaptiveEndpoint.md) bounds its absolute value by $C_g\ell\exp(-y-c_g\sqrt{\ell-y})$. This is smaller than every fixed inverse power of $\ell$ on the full window, by splitting at $y=\ell/2$. The positive prime samples cost $O_g(\ell^2/Y)$ after normalization. Equations (4) and (11) of the [signed comparison](SignedComparison.md) cancel the local polar seam for every physical threshold and bound the remaining archimedean terms by $O_g(\ell^2/Y+\ell^2 e^{2y}/Y^3)$. These estimates include bounded $y$ and the upper endpoint.

It remains to replace the prime average in (3). The contribution from $p<\sqrt Y$ with all powers is $O_g(\ell\pi(\sqrt Y)/Y)$. For $p\ge\sqrt Y$ the terms with $d>M$ cost $O_g(e^{-M/2})$ after normalization. For each remaining $d,v$, the function $x\mapsto\Phi((y+v+d\log x)/\ell)$ has total variation at most $\operatorname{Var}(\Phi)$ on $[\sqrt Y,Y]$. Partial summation against $\vartheta(x)-x$ thus replaces the prime sum there by the integral against $dx$ at price $O_g(e^{-c\sqrt{\ell}})$ after division by $Y$, uniformly in $d,v,y$. This follows also by integrating the variation measure and using the bound on the prime discrepancy of every subinterval. Exact coincidences of an integer argument with a sampled prime are immaterial after the $v$ integration. Extending each of these **finitely many** integrals to $0<x\le Y$ costs $O_g(Y^{-1/2})$ per $d$. The substitution $x=Ye^{-s}$ gives (8). In particular a jump near the last discrete prime is covered by the same variation estimate.

### The integer crossings at the lower edge

Write $\Phi^{(j)}(d\pm)$ for the one-sided derivatives. On bounded $0\le y\le L$ the following expansion holds for every fixed $R$,
$$
 \mathcal L_Y(y)=\sum_{j=0}^R \ell^{-j}
 \left[p_{j,g}(y)+
   \sum_{d=1}^{j+2}(-d)^j
       \big(\Phi^{(j)}(d-)-\Phi^{(j)}(d+)\big)
       M_F(-1/d)e^{-y/d}\right]+O_{g,R,L}(\ell^{-R-1}).              \tag{9}
$$
Here $p_{j,g}$ is a polynomial of degree at most $j$. For its coefficients one can use
$$
 p_{j,g}(y)=\frac1{j!}\sum_{d\ge1}\Phi^{(j)}(d+)
       \int F(v)\int_0^\infty e^{-s}(y+v-ds)^j ds\,dv.
$$

In (8), take $N$ sufficiently large, and discard $s>D\log\ell$ at an arbitrarily high fixed inverse-logarithmic order. The remaining arguments are within $O((\log\ell)^2/\ell)$ of the integer $d$. Expand separately on its two sides. The polynomial using the right-hand derivatives gives $p_{j,g}$ because its terms can be extended back to all $s$ and $d$ by exponential decay. The correction from the left branch uses $s>(y+v)/d>0$. Precisely,
$$
 \int_{(y+v)/d}^\infty e^{-s}(y+v-ds)^j ds
     =e^{-(y+v)/d}(-d)^j j!.
$$
The integrated remainder is $O_{g,R,L}(\ell^{-R-1})$. Indeed the one-sided derivative bound supplies $C_R e^{-d/2}$, and the moments of $(L+b+ds)^{R+1}$ under $e^{-s}ds$ are bounded by $C_{g,R,L}(1+d)^{R+1}$. Increasing $D,C_N$ absorbs the truncations in all polynomial terms and remainders.

For $d\ge2$, the identity $(u\omega(u))'=\omega(u-1)$ propagates one additional order of continuity at each successive integer. At $d$, all derivatives of $\omega$ through order $d-2$ agree, and the jump of $\omega^{(d-1)}$ equals $1/d!$. To prove the jump size, begin with the jump one of $\omega$ at 1. Differentiate the identity $d-2$ times on either side of $d$. After taking the difference the result is $d$ times the jump of $\omega^{(d-1)}$ at $d$ equal to the jump of $\omega^{(d-2)}$ at $d-1$. This proves the formula by induction, including $d=2$. Thus only $d\le j+2$ contribute a difference in (9). Since $M_F(-1)=0$, the $d=1$ term vanishes. At order zero, $\Phi(2+)-\Phi(2-)=1/2$ and $\Phi(1+)-\Phi(1-)=-1$. Using $\mu_0=-H_g(1/2)$ and $M_F(-1/2)=-H_g(0)/2$ gives (6).

The shift polynomial $P_R(S_h)$ kills all the polynomials in (9) and all the exponentials with $2\le d\le R+1$. Exactly one term survives, at $j=R$, $d=m=R+2$. Its coefficient is $(-m)^R(1-1/m)H_g(s_m)/m!$. This proves (7).

For an explicit passage from these samples to an original zero row, use polynomial interpolation at the first $n$ sites $s_2,\ldots,s_{n+1}$. Let $I_nH_g$ denote the polynomial of degree at most $n-1$ with these values. For $|\Re w|\le1/2$,
$$
 |H_g(w)-I_nH_g(w)|
 \le \|e^{v/2}g\|_1\frac{b^n}{n!}\prod_{d=2}^{n+1}|w-s_d|.           \tag{10}
$$
Indeed the interpolation error for $z\mapsto e^{vz}$ is the product in (10) times its divided difference at these nodes and $w$. The divided difference is $v^n$ times the integral of $\exp(v\sum_{i=0}^n t_i z_i)$ over the simplex of barycentric coordinates, whose volume is $1/n!$. This identity follows by repeated application of the fundamental theorem of calculus to the divided-difference recursion and also holds for complex nodes. The exponential is bounded by $e^{v/2}$ throughout that simplex. Integrating against $g$ gives (10). For each fixed $n$ recover its finitely many values by (7) with $Y\to\infty$, then let $n\to\infty$. Multiplying by $w^2-1/4$ gives $H_k(w)$. The same height truncation as in (5) recovers the narrow or omitted trace.

## Conditioning on the entire physical window

The boundary terms in (9) also give a lower bound for any inverse based on the whole normalized window. For every fixed integer $N\ge1$ and any nontrivial zero site $w$ there is a compact primitive $g_N$ with $H_{k_N}(w)\ne0$ such that
$$
 \sup_{0\le y\le\ell-b-1}|\mathcal L_Y^{g_N}(y)|=O_{g_N,N}(\ell^{-N}). \tag{11}
$$
To construct it, choose a compact smooth seed $\phi$ with $H_\phi(w)\ne0$, and take
$$
 g_N=(-\partial-1/2)^{N+1}\prod_{d=2}^{N+2}(-\partial-s_d)\phi .
$$
The resulting Mellin polynomial has only real roots, all away from the nonreal site $w$. It forces $\mu_0,\ldots,\mu_N$ and $M_F(-1/d)$ for $1\le d\le N+2$ to vanish. In particular every polynomial and exponential term through order $N$ in (9) vanishes.

For uniformity in $y$, in (8) choose its error order larger than $N+2$ and again restrict $s\le D\log\ell$, $d\le C\log\ell$, increasing these constants to absorb the tails. Fix $K>CD+1$ large enough to cover the integer rounding. On $0\le y\le K(\log\ell)^2$ the two Taylor segments of the proof of (9) still stay within $O((\log\ell)^2/\ell)$ of $d$. Their order-$N$ remainders after integration are $O_{g_N,N}((1+\log\ell)^{2(N+1)}\ell^{-N-1})$. This is $O(\ell^{-N})$. Extending the polynomial terms back to the whole $s$-ray and $d$-sum incurs an arbitrarily high inverse-logarithmic error by the same exponential estimates, even after multiplying by the displayed powers of $\log\ell$. The polynomial term vanishes by the ordinary moments, and each crossing term vanishes by its single exponential moment.

On $K(\log\ell)^2\le y\le\ell-b-1$, one has
$$
 0<y-ds\le y+v-ds<\ell
$$
on the restricted $s,d$ range for every $0<v\le b$. Thus the whole segment from $d+(y-ds)/\ell$ to $d+(y+v-ds)/\ell$ stays on the same branch, even at the largest admissible translation. Taylor expansion in $v/\ell$ integrates to zero through degree $N$. The remaining bound is $O_{g_N,N}(\ell^{-N-1})$ by the one-sided derivative bounds and the summability in $d$. Together with the uniform discrete-prime and seam bounds in (8), this proves (11).

Consequently a sequence of Lipschitz maps recovering the row at $w$ for every compact probe, with input norm the supremum of the normalized data on the entire physical window, has Lipschitz constants growing faster than every fixed power of $\log Y$. Compare its values on $g_N$ and the zero probe in (11), and then take $N$ arbitrarily large. The physical traces obey the same conclusion by the uniform aperture estimate. This lower bound concerns normalized input errors and unrestricted compact probes. Formulas (4), (7) and (10) give finite-order recovery with their stated conditioning, while the independent one-sided estimate for the growing original detector remains open.

The [numerical check](check_window_recovery.py) integrates the continuous prime average in (8) before the Taylor expansions. It checks the discontinuity of each first nonsmooth derivative through the sixth integer and the rates in (2) and (7) at orders zero and one. At $\ell=2000,4000,8000$, the absolute errors in the bounded-translation estimate of $H_g(1/6)$ for its compact test are respectively $0.1470,0.0740,0.0371$. These checks test the finite-order filters. The discrete prime replacement and physical aperture estimates enter through their written proofs.
