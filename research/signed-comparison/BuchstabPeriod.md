# A positive measure for the periodized Buchstab derivative

For $0<x<1$ put $B(x)=\sum_{m\ge1}\omega'(m+x)$, the coefficient in the [full complementary-prime asymptotic](BuchstabTail.md). For every integer $r\ge0$,
$$
 (-1)^{r+1} B^{(r)}(x)>0.
$$
In particular a multiplier with any fixed finite order of vanishing encounters a nonzero derivative at **every** interior translation ratio. This extends the elementary strict-sign argument for $r=0$.

## Laplace transform on the Fourier lattice

Write $\omega=0$ below $1$ and let $\omega'_{\mathrm{reg}}$ exclude the jump of size one at $1$. Buchstab's convolution identity, or the convolution exponential in the [sifted-sum proof](BuchstabTail.md), gives for $\Re s>0$
$$
 L(s)=\int_1^\infty \omega(u)e^{-su}\,du=\exp(E_1(s))-1,\qquad
 E_1(s)=\int_1^\infty \frac{e^{-su}}u\,du=e^{-s}M(s),
 \qquad M(s)=\int_0^\infty\frac{e^{-v}}{s+v}\,dv .
$$
The last equality follows by writing $1/u=\int_0^\infty e^{-uv}dv$ and integrating in $u$. The Laplace transform of the regular derivative is $sL(s)-e^{-s}$. Its boundary values at $s=2\pi i n$, $n\in\mathbb Z$, are the Fourier coefficients of $B$ on $(0,1)$, by absolute integrability of the regular derivative and periodization. Factorial decay on successive intervals gives continuity of $B$ in that open interval.

Set $G(s)=\exp(M(s))-1$. For $s=2\pi i n\ne0$, the Fourier coefficient just computed is $sG(s)-1$. At $n=0$ it is the limit of $sG(s)-1$ as real $s\downarrow0$: here $M(s)=\log(1/s)+O(1)$ by splitting the defining integral at one. Thus $(e^{-s}-1)M(s)\to0$ while $s\exp(M(s))$ stays bounded. This verifies the zero mode separately.

## Positive representing measure

The function $G$ is positive on the positive real axis and holomorphic off the nonpositive real axis. If $s=x+i y$ with $y>0$, then
$$
 0<-\Im M(s)=\int_0^\infty\frac{y e^{-v}}{(x+v)^2+y^2}\,dv<\pi .
$$
The strict upper bound follows by comparison with the Poisson kernel integrated over the whole real line. Therefore $\Im G(s)<0$ throughout the upper half-plane. The Stieltjes characterization gives $G(s)=c+\int_{[0,\infty)}(s+v)^{-1}\mu(dv)$ for a positive measure. On the positive axis $G(s)\to0$ and $sG(s)\to1$ as $s\to\infty$, so $c=0$ and $\mu$ has total mass one. Moreover $M(s)=s^{-1}-s^{-2}+O(s^{-3})$ by integrating the first two terms of the geometric expansion with remainder. Hence $sG(s)=1-(2s)^{-1}+O(s^{-2})$, and $\mu((0,\infty))>0$. [Schilling, Song and Vondraček, *Bernstein Functions*, 2nd ed., Corollary 7.4](https://doi.org/10.1515/9783110269338)

It follows that
$$
 B(x)=-\int_{(0,\infty)}\frac{v e^{-v x}}{1-e^{-v}}\,\mu(dv),\qquad 0<x<1.
$$
Indeed the $n$th Fourier coefficient on the right is $-\int_{(0,\infty)}v/(v+2\pi i n)\,\mu(dv)$, which equals $sG(s)-1$ on the nonzero lattice. At zero it is $-\mu((0,\infty))$, also the required limit. Fubini holds because the nonnegative unnegated kernel integrates to one in $x$ for each $v>0$. An atom at zero is excluded from this integral. Fourier uniqueness in $L^1(0,1)$ and continuity in the open interval prove the identity pointwise. Differentiating under the integral on compact subintervals is valid to every order, since the exponential dominates every power of $v$. The positive mass on $(0,\infty)$ gives the asserted strict inequalities.

For numerical comparison the absolutely continuous density on $v>0$ is
$$
 \frac{d\mu}{dv}=\frac1\pi \exp[-e^{-v}\operatorname{Ei}(v)]\sin(\pi e^{-v}).
$$
This follows by Stieltjes inversion: $\Im M(-v+i0)=-\pi e^{-v}$ and the real principal value is $-e^{-v}\operatorname{Ei}(v)$. Both boundary limits are locally uniform on positive compact intervals. The method-of-steps calculation provides an independent numerical evaluation. [Coefficient check](check_buchstab.py)
