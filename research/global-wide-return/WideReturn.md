# Observing a two-cutoff arithmetic completion in the global wide metric

Masullo §12.3, p. 514. Work over the rationals in the principal radial component. We estimate the finite arithmetic correction after the original global spectral observation. The result uses every nontrivial zeta zero with its full multiplicity. The signed comparison of the local geometric trace with the global spectral and polar terms is a further problem. [Upstream comparison problem](https://github.com/mccorvie/riemann-masullo/issues/7353)

## Statement

Use log norm $t$, Haar coordinate $dt$, $\langle t\rangle=(1+t^2)^{1/2}$, and wide space $H=L^2(e^{|t|}\langle t\rangle^sdt)$ with fixed $s\ge3$. Write $P$ for the orthogonal projection onto the complement of the closed global theta space in this component, at central twist and half-width $1/2$. For $\phi\in C_c^\infty(\mathbb R)$ let $C_\phi f(t)=\int\phi(v)f(t-v)\,dv$. A radial test on the idèle classes with compact norm-one Haar mass $V$ uses the profile $V^{-1}\phi(\log|g|)$. Upstream's common-kernel theorem identifies $\ker P$ with the joint kernel of $\partial_z^j\int e^{zt}f(t)\,dt$ at $z=\rho-1/2$ for $0\le j<\operatorname{ord}_\rho\zeta$. Every site is interior. In particular $PC_\phi=PC_\phi P$ is the lifted nuclear quotient convolution. [Wide weight](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch09_HardySobolev/Sec2.lean#L3066) · [Common kernel](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec2.lean#L6600) · [Lift of quotient convolution](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec4a.lean#L1123)

Fix $k_0\in C_c^\infty(\mathbb R)$, $k=(\partial+1/2)k_0$, $g_L(t)=g(t-L)$, and $\tau_u f(t)=f(t+u)$. Take $Y\ge3$, squarefree $Q$ and a finite set $S$ of primes, each supported at primes $\le Y$. They may vary independently. With $d_Q=\prod_{p\mid Q}(1-p^{-1})$ put
$$
 B_M=\sum_{n\le M,\, (n,Q)=1} n^{-1/2}\tau_{\log n} C_{k_L}
       -d_Q\sqrt M\,\tau_{\log M}C_{k_{0,L}}.
$$
Let $U$ be the order-zero unitary reflected Tate multiplier for $S$. Let $r$ and $g$ be the spatial and reflected frequency profiles at log aperture $T$. The proof uses $|r|,|g|\le1$, $r=1$ for $|t|\le T-1$, $r=0$ for $|t|>T$, $g=1$ for $t\ge-T/2+1$, and $\operatorname{Var}(g)\le1$. These hold for the two probability radius laws in the rational chart. Write
$$
 Z=M_r B_M U^* M_g U .
$$
A finite stage is first defined on flat $L^2$, by inclusion from $H$. Its output has a realization in $H$ because the spatial support is compact. [Sharp completion and physical masks, including normalization](https://github.com/phi9t/riemann-masullo/blob/a2728a3b46e826b00230f58ef8dcd841202ff9f2/research/sharp-gated-dilations/SharpSpatialCompletion.tex)

**Theorem.** Fix $C_L$ and $|L|\le C_L\log Y$. With $D=\min(T,\log M)\ge4$, there are $A,B,c>0$ independent of $Q,S,Y,M,T,L$ and of the two radius laws such that
$$
 \boxed{\quad \|P C_\phi Z\|_{\mathcal S_1(H)}
 \le A\exp\{B(1+Y)\log(2+Y)-c\sqrt D\}.\quad}                 \tag{1}
$$
The constants may depend on $s,C_L$ and the fixed kernels. The same bound holds for the quotient compression $P C_\phi Z|_{PH}$, for the absolute value of its signed trace, and upon further output projection onto any subset of the zero rows. In particular it applies to every right-hand zero simultaneously. A translated observing test $\phi_b(t)=\phi(t-b)$ costs at most $C_s e^{|b|/2}\langle b\rangle^{s/2}$ by $P\tau_u=P\tau_uP$ and weighted translation. The proof works uniformly for tests on fixed compact supports with bounded smooth seminorms.

For example take $T=\log M=(1+Y)^3$. The return in (1) is $O(e^{-c'Y^{3/2}})$ for sufficiently large $Y$. For the fixed-test positive-order aperture in the prime-insertion result, take $T=\log M=(1+Y)^{2m+3}$ with $m=\lceil s/2\rceil+3$. Summing (1) over all prime stages up to $Y$ costs at most $1+Y$. These choices put the estimates on a common path. They do not establish the signed trace identity for the translated arithmetic sum, the continuum return and the two global polar terms. [Prime-insertion estimates](https://github.com/phi9t/riemann-masullo/tree/5dca0bb754e0af98f30fc961620e36ff0fc4a79b/research/prime-insertion)

## 1. A trace-ideal estimate inside either edge of the wide strip

Use $H_\sigma=L^2(e^{2\sigma |t|}\langle t\rangle^sdt)$ and $H=H_{1/2}$. On the flat Mellin line let $B_\infty$ be convolution with symbol
$$
 b_\infty(z)=e^{zL}K(z)\zeta(q)\prod_{p\mid Q}(1-p^{-q}),\qquad
 q=1/2+z,\quad K(z)=(1-q)\int e^{zv}k_0(v)\,dv .
$$
The apparent pole at $q=1$ is removable. For fixed $Q,L$ its kernel is $\sum_{(n,Q)=1}n^{-1/2} k_L(t+\log n)$. This vanishes sufficiently far to the right and decays faster than any exponential to the left by Poisson summation and the cancelled real integral. Finite Möbius inversion gives the assertion for each $Q$ from $Q=1$. Thus $B_\infty:H\to H$ is bounded at each stage, and its Mellin product vanishes to the required order at every zero. In particular $PB_\infty=PC_\phi B_\infty=0$. No bound for its full wide norm uniform in $Q$ is used.

For $0<\eta\le1/16$, let $\sigma=1/2-2\eta$ and $a_\pm=\pm(1/2-\eta)$. We claim
$$
 \|Z-B_\infty\|_{\mathcal S_1(H,H_\sigma)}
 \le A(C/\eta)^{C(1+Y)} e^{-c_0\eta D} .                        \tag{2}
$$
Here and below the spaces are compared by the identity on function representatives.

**Arithmetic estimates.** Write $b_M=e^{zL}K(z)H_M(q)$ with $H_M(q)=\sum_{n\le M,(n,Q)=1}n^{-q}-d_Q M^{1-q}/(1-q)$. On the two indicated lines, for each fixed $j$,
$$
 \sup_\xi\langle\xi\rangle^j
 \bigl(|b_\infty|+|b_M|+M^{\eta/2}|b_M-b_\infty|\bigr)(a_\pm+i\xi)
 \le A_j(C/\eta)^{C_j(1+Y)} .                                    \tag{3}
$$
For $x\ge1$, partial summation bounds the error in $\sum_{n\le x} n^{-q}-x^{1-q}/(1-q)-\zeta(q)$ by $x^{-\Re q}(1+|q|/\Re q)$. For $0<x<1$, subtraction at $x=1$ bounds the same error by $C(1+|q|)/\eta+\log(1/x)$, hence by $C(1+|q|)x^{-\eta/2}/\eta$ on these lines. Möbius inversion over $d\mid Q$ with $x=M/d$ introduces at most $\prod_{p\mid Q}(1+p^{-\Re q+\eta/2})\le2^Y$. The same elementary continuation at $x=1$ bounds $(1-q)\zeta(q)$ polynomially in $|\xi|,1/\eta$. Rapid vertical decay of the compact smooth kernel and $e^{|L|/2}\le Y^{C_L/2}$ give (3).

**Spatial mask.** On each output half-line, inverse Mellin transformation on $a_\pm+i\mathbb R$ writes a convolution with symbol $b$ as a rank-one integral with column $\mathbf1_{\{\pm t>0\}}e^{-(a_\pm+i\xi)t}$ and row $f\mapsto\int e^{(a_\pm+i\xi)v}f(v)\,dv$, with density $b(a_\pm+i\xi)d\xi/(2\pi)$. The row is bounded on $H$, uniformly in $\eta,\xi$, since $s>1$. The column's $H_\sigma$ norm is $O_s(\eta^{-C_s})$. On $|t|>T-1$ it gains $O(e^{-\eta(T-1)/2})$, by splitting the decaying exponential in two. Applying (3) to $M_r(B_M-B_\infty)+(M_r-I)B_\infty$ gives (2) for $M_r B_M-B_\infty$. Fourier inversion on compact smooth input and the integrable bounds justify the trace-norm integrals.

**Reflected cutoff.** It remains to estimate $M_r B_M U^*(M_g-I)U$. The positive-exponent Mellin symbols of $U^*$ and $U$ are $m(z)$ and $m(-z)$, respectively, where
$$
 m(z)=\pi^{-z}\frac{\Gamma(1/4+z/2)}{\Gamma(1/4-z/2)}
       \prod_{p\in S}\frac{1-p^{-1/2+z}}{1-p^{-1/2-z}} .
$$
At any $|\Re z|\le d=1/2-\eta/2$, the modulus of either symbol is $\le(C/\eta)^{C(1+Y)}\langle\Im z\rangle^d$. Indeed each finite denominator is at distance at least $1-2^{-\eta/2}$ from zero in modulus, and Stirling's formula and the simple gamma pole give the real-place bound. With the flat distribution norm $\|f\|_{H^{-d}_{\rm flat}}=\|\langle\xi\rangle^{-d}\widehat f\|_2$, shifting to $-d$ gives $\|e^{-dt}Uf\|_{H^{-d}_{\rm flat}}\le(C/\eta)^{C(1+Y)}\|f\|_H$.

A bounded-variation mask $v$ has multiplier norm $\le C\eta^{-1}(\|v\|_\infty+\operatorname{Var}v)$ on $H^{-d}_{\rm flat}$. For a half-line this follows by Fourier transformation from the Hilbert transform. On dyadic shells of indices $i,j$ at distance at least two the conjugated block norms are $O(2^{-(1/2-d)|i-j|})$ by the Hilbert–Schmidt kernel bound. Neighboring shells use the unweighted transform bound. Sum the geometric series, and integrate translated half-lines against the variation measure.

Put $F=T/2-1$. For $a=a_+$ or $a_-$ the quantity $a+d$ is at least $\eta/2$. The multiplier $e^{(a+d)(y+F)}(g(y)-1)$ is supported in $y\le-F$ and has uniformly bounded variation and supremum. It follows that
$$
 \|e^{a\,\cdot}(M_g-I)U\|_{H\to H^{-d}_{\rm flat}}
 \le(C/\eta)^{C(1+Y)}e^{-(a+d)F}.                                \tag{4}
$$
On the respective output half-line conjugate $B_M U^*$ by $e^{at}$. The symbol from $H^{-d}_{\rm flat}$, after isometric identification with flat $L^2$, becomes $\langle\xi\rangle^d b_M(a+i\xi)m(a+i\xi)$. The cost of this factor followed by multiplication by $\mathbf1_{\{\pm t>0\}}r(t)e^{\sigma|t|-at}\langle t\rangle^{s/2}$ is bounded in trace norm by $(C/\eta)^{C(1+Y)}$. In detail use $\|M_v b(D)\|_1\le C\mathcal A(v)\mathcal A(b)$, $\mathcal A(h)=\sum_{j\in\mathbb Z}\|h\|_{L^2[j,j+1]}$. On unit space-frequency cell pairs the Fourier kernel after removing scalar phases is $e^{\pm iuv}$ for $0\le u,v\le1$ and its absolutely summable Taylor expansion gives the trace bound. Equation (3) handles the symbol and $e^{\sigma|t|-at}=e^{-\eta|t|}$ on that half-line. These conjugations first hold for compact smooth input: $Uf$ decays at the negative end after a shift strictly farther left than $-|a|$ inside the pole-free strip, so the cut input can be truncated there in both flat and tilted norms. Approximation in $H$ also gives flat $L^2$ convergence of the input to the bounded physical mask. This identifies the distributional limit locally with that physical product. Density and (4) give the composition on all of $H$. Combining (4) with the spatial estimate proves (2), with absolute $c_0>0$.

## 2. Summing every zero block after the global observation

The [Mellin interpolation lemma](ContourLift.md) supplies rectangles indexed by $n\in\mathbb Z$, with $v_n=\log(4+|n|)$, $\eta_n=c_*/v_n\le1/16$, and $\sigma_n=1/2-2\eta_n$. It constructs operators $J_n:H_{\sigma_n}\to H$ with $\|J_n\|\le C_{b,\phi}(4+|n|)^{-b}$ for every fixed $b$. On wide input $P C_\phi=P\sum_n J_n$. Each block reproduces the full jets of $C_\phi f$ inside its rectangle and vanishes to full order at all other sites. The construction uses the classical zero-free edges for zeta and avoids division by the distance between two zeros inside any rectangle.

For each finite stage apply this identity to $Z-B_\infty:H\to H$, a bounded map. Use (2) on each block and then the trace ideal property. In particular the series converges in the original wide trace norm. Its $n$th term is bounded by
$$
 A (4+|n|)^{-b}(C v_n)^{C(1+Y)}
       \exp(-c_1 D/v_n).
$$
For $p=C(1+Y)\ge1$, maximizing $p\log(Cv)-v$ for $v>0$ gives $(Cv)^p\le\exp(v+C'(1+Y)\log(2+Y))$. Choose $b=4$. Reserve $e^{-2v_n}$ for summation and use $v_n+c_1D/v_n\ge2\sqrt{c_1D}$. This proves (1). The proof estimates $PC_\phi Z$ before taking a trace, so every subsequent trace pairing with a wide-space contraction obeys the same bound. In particular the quotient trace of the spectral convolution composed with the compressed $Z$ is $\operatorname{Tr}_H(PC_\phi ZP)$.

## Scope for the next comparison

Equation (1) disposes of the observed auxiliary arithmetic correction on the rational principal channel for one fixed compact smooth observing test and the stated range of translations. The order of the operators matters. An ambient geometric expression $C_\phi PZ$ contains the additional term $(I-P)C_\phi PZ$, whose trace would require separate control if it occurs in the geometric comparison. The argument uses the Mellin decay of the observing test. A family of observers with growing support or unbounded seminorms needs its own constants. M04 must realize the translated finite sum and its continuum correction as profiles of a single admissible global probe, and account for both polar Mellin values with the required signs. Hecke characters beyond this rational component require their own zero-free and test estimates.
