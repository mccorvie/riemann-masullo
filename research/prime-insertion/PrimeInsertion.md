# Prime insertion at a reflected boundary

Consider the rational principal radial component of the annular trace in Masullo §12.4. Adding a finite prime changes the reflected Tate phase and both spectral band projections. We compute the resulting **signed trace increment**, with the spatial multiplier, the convolution and the reflected radius law in their physical order. The main term is the usual prime-power distribution. The estimate below controls the error from keeping the actual spatial aperture while the other primes vary.

## The local trace

On $F=L^2(\mathbb R,dt)$ let $\tau_u f(t)=f(t+u)$ and $C_k f(t)=\int k(v)f(t-v)\,dv$ with $k\in C_c^\infty(\mathbb R)$, possibly complex. Use the bilateral transform $K(z)=\int e^{zt}k(t)\,dt$. A translation has multiplier $e^{-zu}$. With self-dual measures, the standard rational character and the even real component, the adjoint $U_S^*$ of the reflected unitary for a finite set of primes $S$ has multiplier
$$
 m_S(z)=\pi^{-z}\frac{\Gamma(1/4+z/2)}{\Gamma(1/4-z/2)}
            \prod_{q\in S}\frac{1-q^{-1/2+z}}{1-q^{-1/2-z}},
 \qquad z=i\xi .
$$
Its inverse has multiplier $m_S(-z)$. These conventions fix the sign of the result. Use the probability normalization of the norm-one angular factor throughout, or equivalently identify the radial types by their isometric Haar-normalized lifts. [Local factor ratio](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch03_IdelicZeta/Sec3b.lean#L5585) · [Flat factorization](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_ActualFlatFactorization.lean)

Write $T=\log\Lambda$, $b=-T/2$. The spatial mask satisfies $|\rho|\le1$, equals one on $[-T+1,T-1]$, and vanishes outside $[-T,T]$. The reflected frequency mask is $\gamma(t)=\int 1_{[y,\infty)}(t)\,d\nu(y)$ for a probability measure supported on $[b,b+1]$. The square-root path with physical radii in $[\Lambda-\epsilon,\Lambda]$ and $[\sqrt{\Lambda}-\epsilon,\sqrt{\Lambda}]$, $\epsilon=(1+\Lambda)^{-1}$, has these properties for large $T$, after mapping the latter radius to minus its logarithm. Freeze both laws and the radial test during a prime insertion. The bounds also permit hard edges. Write $M_f$ for multiplication by $f$ and
$$
 A_S=M_\rho C_k U_S^* M_\gamma U_S.
$$
The operator is trace class. For example $M_\rho C_k$ is trace class by the cell estimate below, and the right gate is a contraction. This is the operator **before** any band compression. [Upstream radius laws and factor order](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_CofinalCompressedTraceSharpLimit.lean)

## Theorem 1. Effective prime insertion

Put $\delta=1/\log Y$ and $A_Y=\sqrt Y/\log Y$, for sufficiently large $Y$. For $p\le Y$ with $p\notin S\subset\{q:q\text{ prime},q\le Y\}$ define
$$
 \mathcal P_p k=(\log p)\sum_{m\ge1}p^{-m/2}
                  \{k(m\log p)+k(-m\log p)\}.
$$
With absolute implicit constants allowed to depend on $k$, one has
$$
 \left|\operatorname{Tr}(A_{S\cup\{p\}}-A_S)-\mathcal P_p k\right|
 \le C p^{-1/2}\delta^{-1}\exp(C A_Y-\delta(T/2-2)).
 \tag{1}
$$
This is a signed statement. Terms of order $p^{-1/2}$ can survive at primes that sample the support of $k$. For a fixed compact test the entire main term is zero when $\log p>\sup\{|v|:v\in\operatorname{supp} k\}$. At $T\ge D\sqrt Y$ for sufficiently large fixed $D$, the **sum of the absolute errors in (1)** over any sequence of distinct prime insertions is $O(e^{-c A_Y})$. The prime-power main term itself is finite on this fixed test. These conclusions hold for the raw trace transported to every polynomial order. For the full and polar-free band compressions at order zero the sum of absolute errors is again $O(e^{-c A_Y})$.

For positive order the changing polar-free projection requires another estimate. For a fixed compact smooth probe and fixed $s>0$ the companion argument gives an additional error $O_{s,k}(Y^{B_s}/T)$ at either endpoint of the comparison, with $B_s=2(\lceil s/2\rceil+3)$. In particular, taking $T=(1+Y)^{B_s+3}$ makes the sum of the absolute projection errors $O_{s,k}(Y^{-2})$, summable over integer $Y$. The two apertures and their estimates have different proofs. [Positive-order projection estimate](WeightedProjection.md)

### Proof of the fiber formula

Set $a=p^{-1/2}$ and $u=\log p$. Then $U_{S\cup\{p\}}^*=U_S^*V$, where
$$
 V=(I-a\tau_{-u})(I-a\tau_u)^{-1}
    =-a\tau_{-u}+(1-a^2)\sum_{n\ge0}a^n\tau_{nu}.
$$
The expansion converges in operator norm and the multiplier is unimodular on the flat line. For a single threshold $y$, disintegrate $t=y+x+ju$, with $0\le x<u$ and $j\in\mathbb Z$. In each fiber $\tau_u f_j=f_{j+1}$ and $P_y=M_{1_{[y,\infty)}}$ selects $j\ge0$. If $e=e_0$ and $g=\sqrt{1-a^2}\sum_{r\ge0}a^r e_{-1-r}$, then
$$
 D_y=VP_yV^*-P_y
     =-a^2ee^*+a\sqrt{1-a^2}(eg^*+ge^*)+a^2gg^*.
 \tag{2}
$$
Indeed the matrix of $V$ has entries $-a\,1_{i=j+1}+(1-a^2)a^{j-i}1_{j\ge i}$. Summing $V_{il}\overline{V_{jl}}$ over $l\ge0$ and subtracting the original projection gives (2). The two crossing operators have norm $a$ and rank one **on each fiber**, by the same entries. The nonzero eigenvalues of (2) are $\pm a$; its two diagonal entries in the displayed basis are $\pm a^2$.

Write $d_{ij}$ for the entries of (2) in the standard basis and $I_i=y+[iu,(i+1)u)$. On the whole line let $E_{ij}=M_{1_{I_i}}\tau_{(j-i)u}$. Then $D_y=\sum d_{ij}E_{ij}$ with absolutely summable coefficients. Directly from (2),
$$
 \sum_i d_{ii}=0,\qquad \sum_i d_{i,i+l}=a^{|l|}\quad(l\ne0).
 \tag{3}
$$
For $l>0$ the entry meeting $e_0$ contributes $(1-a^2)a^l$, and the negative-index block contributes $a^{l+2}$. Symmetry gives $l<0$. Thus the off-diagonal part survives in a calculable form.

### Trace and spatial error

For $v$ on the line set $\mathcal A(v)=\sum_{j\in\mathbb Z}\|v\|_{L^2[j,j+1)}$. In angular Fourier units,
$$
 \|M_f T_m\|_1\le e(2\pi)^{-1/2}\mathcal A(f)\mathcal A(m)
$$
for a Fourier multiplier $T_m$. On each unit position-frequency rectangle expand the mixed exponential after factoring out the two separate phases. Taylor term $n$ has rank at most one and nuclear norm bounded by the two cell norms times $(2\pi)^{-1/2}/n!$. Summing proves the inequality and the adjoint version. In particular $\|C_k E_{ij}\|_1\ll_k 1+u$. Its trace is $u\,k((j-i)u)$: the operator reads only the input on $I_j$, and cyclic compression onto $I_j$ gives the result by Fourier inversion on its diagonal. Equivalently, invert the symbol between the two interval multipliers, an absolutely convergent rank-one integral since $K(i\,\cdot)\in L^1$. Unitary conjugation commutes with $C_k$, so (3) gives
$$
 \operatorname{Tr}(C_k U_S^* D_y U_S)=\operatorname{Tr}(C_k D_y)=\mathcal P_p k.
 \tag{4}
$$
This is a relative trace. The two individual operators without the spatial mask need not have traces. The prime-power distribution is classical; the quantitative assertion concerns its recovery with the finite spatial mask and the varying previous Tate phases. [Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*](https://arxiv.org/abs/math/9811068)

For $x=\pm\delta$, the cell norm of $K(x+i\,\cdot)m_S(x+i\,\cdot)$ is at most $C_k e^{C A_Y}$. Stirling's formula bounds the archimedean ratio on this strip by $C\langle\xi\rangle^{1/4}$; the finite product and its reciprocal cost at most $\exp(C\sum_{q\le Y} q^{-1/2+\delta})\le e^{C A_Y}$ by Chebyshev and partial summation. The compact smooth test supplies rapid decay. Here and below $\langle t\rangle=(1+t^2)^{1/2}$. For $k(v-L)$ there is just the extra $e^{\delta |L|}$ in the two shifted bounds.

On the positive output tail $t>T-1$ use $x=\delta$, and on the negative tail use $x=-\delta$. Conjugate $C_kU_S^*$ by $e^{x(t-y)}$. On the output the cell norm of $(\rho-1)1_{\rm tail}e^{-x(t-y)}$ is $O(\delta^{-1}e^{-\delta(T/2-2)})$, as $b\le y\le b+1$. On $I_i$ the input weight costs at most $e^{\delta (|i|+1)u}$. The shifted kernel identity follows from Fourier contour shift on compactly supported inputs, then bounded extension after restriction to the indicated input cell and output tail. Both shifted symbols are holomorphic in the intervening strip and decay rapidly in height. The right translations and $U_S$ act unitarily on $F$. Consequently (including both tails)
$$
 \|(M_\rho-I)C_k U_S^* E_{ij} U_S\|_1
 \le C_k\delta^{-1} e^{C A_Y-\delta(T/2-2)}
           e^{\delta (|i|+1)u}.
$$
The sum $\sum_{ij}|d_{ij}| e^{\delta (|i|+1)u}$ is $O(a)$. In (2) the negative indices carry geometric powers of $a$, and $ae^{\delta u}=p^{-1/2+\delta}$ is bounded away from one, with $e^{\delta u}\le e$. This proves the bound for a hard frequency edge. For the law $\nu$, translate the hard-edge trace-class operator in $y$ and integrate in trace norm; translation is norm-continuous in the trace ideal. Equation (4) is independent of $y$. Finally $\sum_{p\le Y}p^{-1/2}\ll A_Y$, so the total error has the asserted rate.

### The actual band and its moving polar row

At finite aperture the raw trace in $W_s=L^2(\langle t\rangle^sdt)$ equals its flat value. Factor the operator through the same-representative inclusion $W_s\to F$ and the bounded output lift $1_{[-T,T]}F\to W_s$, and cycle the rectangular trace. Inserting an orthogonal band projection in $W_s$ is a separate operation.

At order zero the full band on this type is $U_S^*P_b U_S$. Since $\gamma$ vanishes below $b$, $A_S(U_S^*P_b U_S)=A_S$. Its full-band compressed trace is exactly its raw trace. For the polar-free band subtract the projection onto $v_S=U_S^*e_b$, where $e_b(t)=1_{t\ge b}e^{(b-t)/2}$ is a unit vector. Its contribution is
$$
 \langle v_S,M_\rho U_S^* C_k(\gamma e_b)\rangle_F .
$$
Replacing $M_\rho$ by $I$ gives $\langle e_b,C_k(\gamma e_b)\rangle_F$, the same scalar at both prime stages. The replacement error is at most $C_k e^{C A_Y-\delta(T/2-2)}$. Indeed $\|e^{\pm\delta(t-b)}\gamma e_b\|_2\le(1-2\delta)^{-1/2}$, and the two tilted smoothing multipliers above have operator norm at most their uniform symbol bound. Apply them on their respective output tails. Across a chain the signed polar corrections telescope at its endpoints; even summing the absolute replacement errors costs at most $2\pi(Y)$ times this bound, absorbed at $T\ge D\sqrt Y$. This completes the order-zero assertion. [Normalized polar vector](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_ReflectedPolarVector.lean) · [Polar trace correction](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_SmoothPolarTraceLimit.lean)

## Corollary. Keeping the sharp arithmetic sum and continuum correction together

The proof of (1) uses $k$ through its three symbol bounds on $\Re z=0,\pm\delta$. A finite linear combination of translated probes may have an enormous sum of absolute coefficients while these three bounds remain small. For the sharp coprime completion write $Q$ for its squarefree arithmetic modulus (prime factors at most $Y$), fixed throughout the reflected-phase chain. Let $k=(\partial+1/2)k_0$, $k_0\in C_c^\infty$, and write $k_L(v)=k(v-L)$. The finite convolution kernel is
$$
 G_M(t)=\sum_{\substack{n\le M\\(n,Q)=1}} n^{-1/2} k_L(t+\log n)
          -d_Q\sqrt M\, k_{0,L}(t+\log M),\qquad d_Q=\prod_{q\mid Q}(1-1/q).
$$
In the cited sharp-endpoint lemma the transform of $G_M$ is $e^{zL}K(z)H_M(1/2+z)$ and the limiting kernel $h_Q$ has $H_M$ replaced by $\zeta(1/2+z)\prod_{q\mid Q}(1-q^{-1/2-z})$. That lemma bounds their difference by $M^{-\delta}e^{C A_Y}$ times a fixed polynomial in frequency before multiplication by the rapidly decreasing test. On the three lines the resulting symbol bounds for $G_M$, including a fixed polynomial frequency weight, are $e^{C A_Y}$ for $|L|\le C_L\log Y$, uniformly in $M\ge1$. On the flat line Fourier inversion therefore also gives $\|G_M-h_Q\|_\infty\le M^{-\delta} e^{C A_Y}$. [Sharp-endpoint lemma and theta kernel, Lemmas 1 and 3](https://github.com/phi9t/riemann-masullo/blob/a2728a3b46e826b00230f58ef8dcd841202ff9f2/research/sharp-gated-dilations/SharpSpatialCompletion.tex)

With both $\log M,T\ge D\sqrt Y$, Theorem 1 applied to $G_M$ in the raw or order-zero polar-free trace gives, for the chain from $S_0$ to $S_1$,
$$
 \operatorname{Tr}_{S_1}(G_M)-\operatorname{Tr}_{S_0}(G_M)
 =\sum_{p\in S_1\setminus S_0} \mathcal P_p h_Q + O(e^{-c A_Y}).
$$
Here $\operatorname{Tr}_S(g)$ includes the actual common masks and the selected compression. To replace $G_M$ by $h_Q$ in the prime terms, sum the sup-norm error against $2\sum_{p\le Y}(\log p)p^{-1/2}/(1-p^{-1/2})\ll\sqrt Y$. This proves the displayed formula without an absolute-value loss of order $\sqrt M$ from the translated probes. The main term can also be written with the explicit theta column $h_Q(t)=\sum_{(n,Q)=1}n^{-1/2}k_L(t+\log n)$. Changing the arithmetic modulus at the same time would produce a separate arithmetic difference.

## Review boundaries

The prime-insertion result computes the boundary contribution on a fixed normalized rational radial channel. The signed prime-power coefficient and the moving projection are both essential. The global comparison still requires identifying the resulting local sum with the signed global spectral and polar expressions on a common path in the original wide metric. In particular (1) supplies no sign for the negative part of the global Abel trace. [Upstream #7353](https://github.com/mccorvie/riemann-masullo/issues/7353) · [Upstream #5571](https://github.com/mccorvie/riemann-masullo/issues/5571)
