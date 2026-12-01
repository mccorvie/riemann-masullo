# The intrinsic polar-free trace at positive polynomial order

The local band projection changes with the Hilbert norm. This note bounds the resulting signed trace defect uniformly as finite primes are added. The probe is fixed. Write $\langle t\rangle=(1+t^2)^{1/2}$, $F=L^2(dt)$, $w(t)=\langle t\rangle^s$ and $W=L^2(w\,dt)$, $s\ge0$. All statements use the normalized rational principal radial chart and the standard unramified finite-place additive character. Put
$$
 T=\log\Lambda,\quad b=-T/2,\quad
 e_b(y)=\mathbf1_{[b,\infty)}(y)\exp(-(y-b)/2),\quad Q_e=I-|e_b\rangle\langle e_b|.
$$
The spatial multiplier $\rho$ is bounded by one, supported on $[-T,T]$, and equals one on $[-T+1,T-1]$. The reflected profile $\gamma$ is real, takes values in $[0,1]$, vanishes below $b$, and has variation at most one. The square-root-path survival functions of the physical frequency radius satisfy these hypotheses, independently of their taper widths.

For a finite prime set $S\subseteq\{p:p\le Y\}$ let $U=U_S$ denote the rational Tate isometry in this chart. For a fixed $k\in C_c^\infty(\mathbb R)$ set $A=M_\rho C_k U^*M_\gamma U$. The finite-stage positive-order action is the same-representative restriction followed by the compact support lift. In the native statement $k$ is the fixed log convolution profile of the selected radial test and the two levels are identified with this chart using the same Haar normalization. Let $P_s$ be the *intrinsic* polar-free band projection of radius $\sqrt\Lambda$ in $W$. Write $t_{S,s}(T)$ for the trace of the compressed action.

**Proposition.** For $m=\lceil s/2\rceil+3$, there are constants $C_{s,k},T_k$ such that for $Y\ge2$, $T\ge T_k$, uniformly over the prime sets and the radius laws above,
$$
 |t_{S,s}(T)-t_{S,0}(T)|\le C_{s,k}(1+Y)^{2m}/T.                       \tag{1}
$$
The exponent permits a simple quantitative cofinal comparison. With the same laws, test and aperture at every insertion, the signed difference between the positive- and zero-order endpoint increments is at most twice (1). Summing the absolute differences of the individual increments costs at most $2\pi(Y)$ times (1). For example $T=(1+Y)^{2m+2}$ makes the latter $O_{s,k}(Y^{-1})$. Using $T=(1+Y)^{2m+3}$ makes the absolute sum $O_{s,k}(Y^{-2})$, summable over integer $Y$. The flat spatial-gate remainder from the prime-insertion theorem also decays on this path. The constants here depend on the support and smooth test seminorms. Uniformity for probes translated or replaced by arithmetic sums growing with $Y$ would need separate estimates.

## The native subspaces used in the proof

In $F$ the full band in the radial chart is $U^*L^2([b,\infty))$; removing the polar line removes $v=U^*e_b$. Two facts about $P_s$ suffice.

1. Its range maps into the order-zero polar-free band by the natural inclusion $J:W\to F$.
2. For $g\in C_c^\infty((b,\infty))$ with $\langle e_b,g\rangle=0$, the weighted representative of $U^*g$ lies in $\operatorname{ran}P_s$.

These are statements about the actual theta-defined local band. In particular no inverse weighted projection is assumed. When importing the adelic application, take the matched order-zero reflected coordinates, weighted lift and trivial angular type used in the cited lemmas. The full band and polar line come from the same finite-stage witness. The estimate below uses the chart identifications and these two subspace facts directly; it has no orbital sharp-mass hypothesis. [Inclusion at the two orders](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_PolarProjectionDefectLimit.lean#L1400) · [Weighted reflected smooth generators](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_PolarProjectionDefectLimit.lean#L1433) · [Finite-stage intertwining and polar witness](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_ActualAmbientAnnulusComparison.lean#L140) · [Reflected polar unit vector](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_ReflectedPolarVector.lean#L109).

## Polynomial moments after the phase

In the positive-exponent Fourier convention $U^*$ has symbol
$$
 m_S(\xi)=\pi^{-i\xi}
 \frac{\Gamma(1/4+i\xi/2)}{\Gamma(1/4-i\xi/2)}
 \prod_{p\in S}\frac{1-p^{-1/2+i\xi}}{1-p^{-1/2-i\xi}} .
$$
For each integer $j\ge1$, each finite prime contributes at most $C_j(\log p)^jp^{-1/2}$ to the $j$-th log derivative. This follows by expanding the two logarithms in the absolutely convergent series for $\log(1-z)$ and using $p^{-1/2}\le2^{-1/2}$. Their sum is at most $C_jY$, since $(\log p)^j/\sqrt p\le C_j$ for $p\ge2$. The log derivatives of the archimedean factor have size $O_j(1+\log(2+|\xi|))$ by the digamma asymptotics and their derivatives on the fixed vertical line. Repeated product differentiation and $|m_S|=1$ therefore give, uniformly in $S$,
$$
 |\partial_\xi^j m_S(\xi)|\le C_j(1+Y)^j(1+\log(2+|\xi|))^j.             \tag{2}
$$
The same bounds hold for its inverse. The phase derivative bound at each fixed $S$ also appears in the upstream reflected construction. [Reflected phase](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_ReflectedPhaseDecay.lean)

If $g$ is centered at $u$ and $z^\ell g(u+z)$ have $L^1$ norms and total variations at most $B$ for $0\le\ell\le m$, then
$$
 \|\langle t-u\rangle^m (U^*g)(t)\|_2\le C_m B(1+Y)^m .                 \tag{3}
$$
Indeed each centered Fourier derivative of order $\ell\le m$ is bounded by $C B/\langle\xi\rangle$, using its $L^1$ norm at low frequency and integration by parts against its variation measure at high frequency. Apply Leibniz and Plancherel to the Fourier transform of the translated $U^*g$; $(1+\log(2+|\xi|))^m/\langle\xi\rangle$ is square integrable. The estimate applies uniformly to translates of a fixed compact smooth function, to $\gamma(y)\overline{j(u-y)}$ with fixed compact smooth $j$, and to $e_b$ centered at $b$. The coefficient
$$
 |\langle e_b,\gamma(\cdot)\overline{j(u-\cdot)}\rangle|
 \le C_j e^{-(u-b)/2}\quad (u\ge b-K)
$$
when $\operatorname{supp}j\subseteq[-K,K]$. For $u<b-K$ the masked function vanishes. Thus (3) holds uniformly centered at $u$ for $Q_e(\gamma(\cdot)\overline{j(u-\cdot)})$. Translating the $e_b$ estimate to $u$ costs at most $C_m\langle u-b\rangle^m$, absorbed by the exponential coefficient. The same observation applies to $Q_e h(\cdot-u)$ for $u\ge b+K$ and $\operatorname{supp}h\subseteq[-K,K]$.

For these moment-null, band-supported profiles $g$, $U^*g\in\operatorname{ran}P_s$ in $W$. To justify the extension from smooth generators at fixed $S,b,u$, truncate the exponentially decreasing tail with a smooth cutoff at distance $N$ from $b$, then convolve with an approximate identity supported in $(1/N,2/N)$. The approximations are compact smooth with support strictly above $b$. Their polynomial-weighted $L^1$ norms and variations through order $m$ are uniformly bounded in $N$, by the product rule for variation, the finite moments of the original profiles, and convolution with the translated positive mollifier. Each polynomial-weighted profile converges in $L^1$. Subtract a multiple of a fixed compact smooth bump in $(b,\infty)$ of $e_b$-moment one to make the moment exactly zero. This coefficient tends to zero. Bound (2), the Fourier derivative bounds in the proof of (3), and dominated convergence give convergence of the $U^*$ images in $L^2(\langle t\rangle^{2m}dt)$, hence in $W$. Closedness and the smooth generator inclusion give the claim. The approximation concerns membership only and its convergence speed is unused.

## Exact trace difference as an integral

Let $Q_0=I-|v\rangle\langle v|$ on $F$. As $\gamma$ vanishes below $b$, $A$ kills the complement of the order-zero full band. Therefore
$$
 t_{S,0}(T)=\operatorname{Tr}_F(AQ_0),\qquad
 t_{S,s}(T)=\operatorname{Tr}_W(P_s(AQ_0)|_W P_s).
$$
The second identity uses $Q_0JP_s=JP_s$. The output of $AQ_0$ is supported on $[-T,T]$, so $\operatorname{Tr}_W((AQ_0)|_W)=\operatorname{Tr}_F(AQ_0)$ by rectangular trace cyclicity through the bounded compact output lift. Nuclearity needed here also follows from the factorization below, with the rows taken in flat norm for the rectangular version.

Fix a finite Dixmier–Malliavin factorization $k=\sum_i h_i*j_i$, with both factors compact smooth, and choose $K\ge1$ containing all their supports in $[-K,K]$. This factorization depends only on $k$. It is also the smoothing factorization used in the selected-type flat construction. [Flat factorization](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_ActualFlatFactorization.lean)

For one pair $h,j$, with inner product linear in its second argument, the columns and representing rows of the rank-one integral for $(AQ_0)|_W$ are
$$
 c_u=\rho\, U^*h(\cdot-u),\quad
 g_u=Q_e[\gamma(\cdot)\overline{j(u-\cdot)}],\quad
 r_u=w^{-1}U^*g_u .
$$
This follows by integrating the intermediate convolution coordinate $u$, using that $C_h$ commutes with $U^*$ and that $UQ_0=Q_e U$. For each fixed $T,Y$ the integral converges in trace norm. The rows are bounded in flat norm, hence also as functionals on $W$, and vanish below $b-K$. The columns are supported in the bounded output aperture and their norms decay integrably for $u>T+1$ by (3) and $m\ge3$. The integral gives the actual operator by the convolution formula on compact smooth inputs and extension by density. Taking the trace yields
$$
 t_{S,s}(T)-t_{S,0}(T)
   =-\sum_i\int_\mathbb R
   \langle (I-P_s)r_u,(I-P_s)c_u\rangle_W\,du.                         \tag{4}
$$

## The row and column estimates

For $u\ge b-K$, subtract the admissible vector $w(u)^{-1}U^*g_u$ from $r_u$. The elementary weight inequality
$$
 \sqrt{w(t)}\,|w(t)^{-1}-w(u)^{-1}|
 \le C_s\langle u\rangle^{-s/2-1}\langle t-u\rangle^{s/2+1}
$$
follows by the mean value theorem for $|t-u|\le\langle u\rangle/2$. On its complement $\langle t-u\rangle\gtrsim\langle u\rangle$ and $\langle t\rangle\lesssim\langle t-u\rangle$; bound the two terms separately. Equation (3) gives
$$
 \|(I-P_s)r_u\|_W\le C_{s,j}(1+Y)^m
       \langle u\rangle^{-s/2-1}\mathbf1_{u\ge b-K}.                   \tag{5}
$$

For $b-K\le u\le b+K$ use the zero approximant for $c_u$ and (3), giving $C(1+Y)^m\langle u\rangle^{s/2}$. For $b+K\le u\le T$, $U^*Q_e h(\cdot-u)$ is admissible. The norm of the column residual is at most
$$
 C(1+Y)^m\left[
 \langle u\rangle^{s/2}\langle T-|u|\rangle^{-2}
       +\langle b\rangle^{s/2}e^{-(u-b)/2}\right].                     \tag{6}
$$
For the first term use $|\rho-1|\le2$, spatial separation at least $\max(0,T-1-|u|)$, (3), $m\ge s/2+2$, and $\langle t\rangle^{s/2}\le C_s\langle u\rangle^{s/2}\langle t-u\rangle^{s/2}$. For the second use (3) on $e_b$ at its own center. For $u>T$ the zero approximant and support of $\rho$ give $C(1+Y)^m\langle u\rangle^{s/2}\langle u-T\rangle^{-2}$.

Finally multiply the row and column bounds and integrate in (4). The lower strip of length $2K$ is $O(1/T)$ after the common factor $(1+Y)^{2m}$ is removed. In the central interval the spatial term is bounded by integrating $\langle u\rangle^{-1}\langle T-|u|\rangle^{-2}$. On $|u|\le T/2$ this is $O(T^{-2}\log(2+T))$ in integral; on the upper half it is $O(T^{-1})$ by integrability of the shifted inverse-square weight. The polar term integrates to $O(1/T)$ by splitting at $b/2$: on $u\le b/2$ the polynomial weight is comparable to its value at $b$, and for $u>b/2$ the exponential absorbs every remaining polynomial. Above $T$, integrate $\langle u\rangle^{-1}\langle u-T\rangle^{-2}$ for another $O(1/T)$. Summing the fixed finite factorization proves (1).

For a fixed $S$, the qualitative limit also appears directly as the intrinsic weighted projection defect in the reviewed candidate revision. Its hypotheses are an eventual actual reflected factorization, smooth frequency survival of a probability law with the indicated support and the same-representative lifts, with no sharp orbital-mass estimate. The latter is a separate hypothesis in the theorem comparing with the sharp orbital sum. [Fixed-set polar-free projection defect](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_PolarProjectionDefectLimit.lean#L2174)
