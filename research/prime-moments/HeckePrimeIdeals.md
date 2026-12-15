# A one-sided prime-ideal criterion for each unitary Hecke character

Let $K$ be a fixed number field and $\chi$ a fixed unitary Hecke character. At an unramified finite place let $\alpha_{\mathfrak p}$ be the coefficient in the Euler factor $(1-\alpha_{\mathfrak p}(N\mathfrak p)^{-s})^{-1}$, and put $\alpha_{\mathfrak p}=0$ at ramified places. Write $m(w)$ for the multiplicity of a nontrivial zero of $L(s,\chi)$ at $1/2+w$, zero at absent sites. Let $\Theta_\chi=\sup_{m(w)>0}\Re w$. The functional equation with the dual and complex conjugation preserve $m$ under $w\mapsto-\bar w$. Hence $0\le\Theta_\chi\le1/2$.

There is a real sequence $M_\chi(X)$ of signed first-prime-ideal observations through norm $X$ such that
$$
 \limsup_{X\to\infty}\frac{\log(1+M_\chi(X)_-)}{\log X}=\Theta_\chi .
$$
This includes nonreal characters, real zeros, arbitrary unitary archimedean parameters and pure norm twists. It reduces the general-field exterior bound to one arithmetic inequality per character. Its constants are allowed to depend on $K$ and $\chi$. An independent subpower lower bound for these observations remains open even for $K=\mathbb Q$ and $\chi=1$.

## The observations

Use $0<A<B<\log 2$, $C=B+1$ and the compact seed with transform $h_0(z)=(1/4-z^2)G(1+z)$ from [CharacterMoments.md](CharacterMoments.md). The tilted box product $G(1+z)$ is nonzero on the closed centered critical strip and positive on its real interval. If $L(s,\chi)=\zeta_K(s-i\tau)$ for $\tau\ne0$, multiply $h_0(z)$ by
$$
 \prod_{e\in\{-1,1\}}\big((z-e/2)^2+\tau^2\big).
$$
In all other cases take $h=h_0$. The extra polynomial is implemented by constant-coefficient differentiation of the compact seed. In the norm-twisted case this kills the two shifted polar evaluations, keeps every open-strip zero visible, and is strictly positive on the real axis. In every case $h(r)>0$ for $-1/2<r<1/2$.

Let $H$ denote the resulting compact seed and $q=N\mathfrak p$. Define
$$
 P(y)=\sum_{\mathfrak p}\frac{\log q}{\sqrt q}\Re\big((1+i)\alpha_{\mathfrak p}\big)H(\log q-y).
$$
For integers $b$ sufficiently large put $t_b=\log b-C$, $N_b=\lfloor bt_b\rfloor$, $L_b=(N_b/b)(1+3/\sqrt b)$. Let $\Pi_b$ be the integral of $P(y)$ against the shape-$N_b$, rate-$b$ Gamma density over $0\le y\le L_b$. Set $M_\chi(X)=X^{-1}\sum_{b_0\le b\le X}\Pi_b$. Choose $b_0$ with $B+L_b\le\log b$ and $N_b\ge1$ thereafter. Each observation uses finitely many prime ideals of norm at most its index.

## Spectral expression and poles

In the completed Hecke explicit formula the positive translate selects the coefficient $\alpha_{\mathfrak p}^k$ at $k\log q$. The reflected term vanishes since the support lies on positive log norms. The conductor and discriminant terms multiply $H(-y)=0$. The archimedean integral for a real place has density off zero of modulus at most $C e^{-u/2}/(1-e^{-2u})$ on $u>0$; for a complex place the corresponding bound is $Ce^{-u/2}/(1-e^{-u})$. The unitary parameters supply phases, parity and angular order can only improve the decay. Since $u\in y+(A,B)$, the finite sum of these terms is bounded on $y\ge0$. The actual poles have been removed by the stated seed. [Centered Hecke explicit formula and real and complex kernels](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/AppB_AnalyticNT/Sec4b.lean#L3376)

One has $\sum_{N\mathfrak p\le x}\log N\mathfrak p\ll_K x$ by grouping above rational primes (the sum of the residue degrees over a given prime is at most $[K:\mathbb Q]$). The square row is $O_{K,H}(1)$ by this bound on $q\asymp e^{y/2}$. At $k\ge3$ use $q\le e^{(y+B)/3}$, $q^{-k/2}\ll e^{-y/2}$ and $k\ll_H 1+y$. Thus all those terms together are $O_{K,H}((1+y)e^{-y/6})$. Taking $\Re((1+i)\cdot)$ in the explicit formula gives
$$
 P(y)=-\sum_{w} c_w e^{wy}+O_{K,\chi,H}(1),\qquad
 c_w=h(w)\frac{(1+i)m(w)+(1-i)m(\bar w)}2 .
$$
The sum is over distinct sites of $\chi$ and its conjugate. Rapid transform decay and the fixed-character zero count yield $\sum_w|c_w|(1+|w|)^j<\infty$ for each fixed $j$. This argument requires only boundedness of the square term. In particular a norm twist in $\chi^2$ causes no additional assumption here. [Fixed-character zero-count consequence](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/AppB_AnalyticNT/Sec4b.lean#L9290)

The diagonal sampling computation in [CharacterMoments.md](CharacterMoments.md) uses a uniform bound on this error, the estimate $|P(y)|\ll_{K,H}e^{y/2}$ and two differentiated exponential-series bounds. They all hold here. It gives
$$
 -M_\chi(e^t)=F(t)+O(1),\quad F(t)=\sum_w d_we^{wt},\quad
 d_w=\frac{e^{-Cw}}{1+w}c_w.
$$
At each site at least one of $m(w),m(\bar w)$ is positive, so the displayed coefficient is nonzero. At a real site $r$, $d_r=m(r)e^{-Cr}h(r)/(1+r)>0$. If $\Theta_\chi=0$, boundedness settles the theorem. Otherwise assume the positive exponent of $F$ were smaller, and choose $0<\sigma<\Theta_\chi$ strictly above that exponent. For suitable $D$ the function $D e^{\sigma t}-F(t)$ is nonnegative. Its Laplace transform continues as $D/(s-\sigma)-\sum_w d_w/(s-w)$. By the singularity theorem for positive Laplace integrals, an abscissa greater than $\sigma$ would have to be a real pole. There its strictly negative residue contradicts positivity from the right. An abscissa at most $\sigma$ would make the transform holomorphic at an actual pole with $\Re w>\sigma$. This contradiction proves the lower bound. The upper bound follows by absolute summation. Integer cutoffs suffice by the exact interpolation $M_\chi(X)=\lfloor X\rfloor M_\chi(\lfloor X\rfloor)/X$.

The transform of $-M_\chi(e^t)$ continues meromorphically to $\Re s>0$, since the bounded error has holomorphic Laplace transform there. At a site its residue $d_w$ therefore determines $m(w)$ and $m(\bar w)$ separately by taking the real and imaginary parts of $(1+w)e^{Cw}d_w/h(w)$ and adding or subtracting them. The open left half-strip follows by reflection.

## Recovering the critical-line orders over every fixed field

For reconstruction on the boundary one can add an explicitly measured square row to each observation. In the definition of $\Pi_b$, add under the same compact Gamma integral
$$
 P_2(y)=\sum_{\mathfrak p} (\log q)q^{-1}\Re((1+i)\alpha_{\mathfrak p}^2)H(2\log q-y).
$$
It uses only primes of norm $q\le\sqrt b$ and is uniformly bounded. Denote the corrected average by $M_\chi^{(2)}$. The terms left in the explicit formula are now the archimedean integrals and $k\ge3$, both tending to zero by the bounds above. Thus $-M_\chi^{(2)}(e^t)=F(t)+o(1)$ after Gamma concentration and averaging. This step uses no prime ideal theorem in character classes. The positive-real-part poles and their residues are unchanged by the bounded correction, since its Laplace transform is holomorphic on $\Re s>0$. After subtracting $F_>(t)=\sum_{\Re w>0}d_we^{wt}$, the Cesàro coefficient of the result at frequency $\gamma$ equals $d_{i\gamma}$ by termwise averaging of the absolutely summable remaining series. This recovers the two oriented orders at each boundary point, including the central one because $h(0)>0$. In the Dirichlet case the preceding note obtains the same extraction from first powers plus a known constant. The one-sided GRH criterion above already uses only first powers.

The exact first-prime residue also recovers every boundary order by taking its integer part. A square pole can add one half before rounding. [First-power boundary residues](HeckeBoundaryResidues.md)
