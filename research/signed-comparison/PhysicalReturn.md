# The rational wide projection with the geometric operator ordering

In the principal radial component over $\mathbb Q$, the two physical cutoffs give a quantitative bound for the full projected arithmetic correction $PZ$ in the original wide Hilbert space. In particular the estimate controls the off-diagonal $(I-P)C_\phi PZ$ occurring when the ambient geometric convolution acts after the spectral projection. For the larger class of spatial masks in the M03 observation theorem, the same conclusion for $C_\phi PZ$ holds with a fixed smooth $\phi$.

## The estimates

Use $H=L^2(\mathbb R,w(t)\,dt)$, $w(t)=e^{|t|}\langle t\rangle^s$, $s\ge3$, and $H_\sigma=L^2(e^{2\sigma|t|}\langle t\rangle^sdt)$. Here $\langle t\rangle=(1+t^2)^{1/2}$ and $P$ is the $H$-orthogonal projection onto the complement of the closed global theta space. The projection includes all nontrivial zeta zeros with their multiplicities. Write $\tau_u f(t)=f(t+u)$, $C_h f=h*f$, and $k_L(t)=k(t-L)$. Fix $k_0\in C_c^\infty$, $k=(\partial+1/2)k_0$, and $|L|\le C_L\log Y$. For squarefree $Q$ and finite $S$ supported at primes $\le Y$, $Y\ge3$, put

$$
 B_M=\sum_{\substack{n\le M\\ \gcd(n,Q)=1}} n^{-1/2}\tau_{\log n}C_{k_L}
       -d_Q\sqrt M\,\tau_{\log M}C_{k_{0,L}},
 \qquad d_Q=\prod_{p\mid Q}(1-p^{-1}),\qquad
 V=B_M U_S^*M_g U_S,\qquad Z=M_rV.
$$

Here $U_S$ is the order-zero reflected Tate phase. We assume $|r|,|g|\le1$, $r=1$ on $[-T+1,T-1]$, $r=0$ outside $[-T,T]$, $g=1$ on $[-T/2+1,\infty)$, and $\operatorname{Var}(g)\le1$. Set $D=\min(T,\log M)\ge4$.

**Theorem.** For the physical spatial mask, more generally for $\operatorname{Var}(r)\le2$, there exist $A,B,c>0$ depending only on $s,k_0,C_L$ such that

$$
 \|PZ\|_{\mathcal S_1(H)}
 \le A\exp\!\big(B(1+Y)\log(2+Y+T)-c\sqrt D\big).                 \tag{1}
$$

For every bounded $C:H\to H$, the same right side times $\|C\|$ bounds $\|CPZ\|_1$ and $|\operatorname{Tr}_H((I-P)CPZ)|$. The physical mask at $e^t$ is the difference of the radius-law survival function and its inverse-radius-law survival function. Both are monotone and take values in $[0,1]$, so their difference has total variation at most two, including for point-mass radii. [Spatial mask formula, lines 93–96](https://github.com/mccorvie/riemann-masullo/blob/64d9855b821c6fe12ee1f357aeaca040637effbd/RiemannMasullo/Ch12_TraceGeometric/Sec4_CofinalCompressedTraceSharpLimit.lean#L93-L96)

For a general spatial mask with the listed support and plateau, every fixed $\phi\in C_c^\infty(\mathbb R)$ still satisfies

$$
 \|C_\phi PZ\|_{\mathcal S_1(H)}
 \le A_\phi\exp\!\big(B(1+Y)\log(2+Y+T)-c\sqrt D\big).          \tag{2}
$$

For $\phi_b(t)=\phi(t-b)$, multiply the bound by $C_s e^{|b|/2}\langle b\rangle^{s/2}$. Indeed $C_{\phi_b}=\tau_{-b}C_\phi$ and this factor bounds $\|\tau_{-b}\|_{H\to H}$. On $T=\log M=(1+Y)^a$ with fixed $a>2$, (1) and (2) decay as $O_a(e^{-c_a(1+Y)^{a/2}})$. The fixed-test M02 positive-order aperture is one such choice.

## Cost of approximating the identity in the M03 observation

Choose a fixed nonnegative $\chi\in C_c^\infty((-1,1))$ with integral one, and put $\chi_\epsilon(t)=\epsilon^{-1}\chi(t/\epsilon)$ for $0<\epsilon\le1$. The M03 contour proof gives fixed $K\in\mathbb N$, $A,B_0,c_0>0$ with

$$
 \|P C_{\chi_\epsilon} Z\|_1
 \le A\epsilon^{-K}\exp\!\big(B_0(1+Y)\log(2+Y)-c_0\sqrt D\big). \tag{3}
$$

In detail, the proof uses the contour lift with the single height exponent $b=4$. The reciprocal of the zero divisor and the wide norm of the contour column have fixed polynomial growth with height. The test enters that lift only through its bilateral transform on the contour. For each integer $N$, integration by parts and the unit support give

$$
  |\widehat{\chi_\epsilon}(x+i\xi)|
  \le C_N\epsilon^{-N}(1+|\xi|)^{-N},
  \qquad |x|\le\tfrac12 .
$$

Taking $N$ larger than the fixed growth exponents plus $4$ gives (3) with $K=N$. The estimates of the two arithmetic masks and the summation over height are independent of $\epsilon$. This uses the native quotient identity $PC_h=PC_hP$ and the M03 trace-ideal estimates for the sharply corrected sum with both masks. [M03 observation theorem, §§1–2](https://github.com/phi9t/riemann-masullo/blob/ff6de75ef5c9d21bd8a5eef78bfbaba1225520e0/research/global-wide-return/WideReturn.md) · [Contour interpolation and its polynomial constants](https://github.com/phi9t/riemann-masullo/blob/ff6de75ef5c9d21bd8a5eef78bfbaba1225520e0/research/global-wide-return/ContourLift.md)

## A localized wide trace-norm estimate

For bounded $v$ supported in $[-T-1,T+1]$ and $|u|\le1$ we have

$$
 \begin{aligned}
 \|M_v\tau_u V\|_1 &\le E\,\|v\|_{L^2(dt)},\\
 \|M_v(\tau_u-I)V\|_1 &\le |u|E\,\|v\|_{L^2(dt)},\qquad
 E=[C(2+T)]^{C(1+Y)}.
 \end{aligned}                                                     \tag{4}
$$

Both norms act from $H$ to $H$. In particular $\|Z\|_1\le E\sqrt{2T}$. The polynomial loss in $T$ at fixed $Y$ allows the sharp endpoint contribution in the ambient wide norm. For integer $M$, $Q=1$, $S=\varnothing$ and $T=\log M$, one can choose fixed smooth $k_0,f$ so that $\|(Z-B_\infty)f\|_H\gtrsim T^{s/2}$, where $B_\infty$ is the limiting theta convolution. Estimate (1) obtains decay after projecting the mollified output onto the zero rows.

Indeed choose nonnegative nonzero $k_0,f\in C_c^\infty((1,2))$, $L=0$, and write $h=k_0*f$, $j=h'+h/2$. For $u\in[2,4]$ the trapezoidal formula applied to the derivative of $\sqrt{x}\,h(u+\log x)$ gives $(B_M-B_\infty)f(u-\log M)=j(u)/(2\sqrt M)+O(M^{-3/2})$ uniformly. The spatial plateau covers this interval for large $M$. The pure real-place symbol of $U_S$ is holomorphic with polynomial growth on $-4\le\operatorname{Re}z\le0$. Shifting the transform of $f$ there gives $\|(g-1)U_S f\|_2=O(e^{-2T})$ on the reflected tail. Since $\|B_M\|_{L^2\to L^2}=O(\sqrt M)$, the reflected cutoff contributes $O(M^{-3/2})$ in flat norm. The wide weight on this interval multiplies the flat norm by a factor comparable to $\sqrt M\,T^{s/2}$, and $j$ is nonzero.

To prove (4), take $\eta=\min(1/16,1/(1+T))$, $a_\pm=\pm(1/2-\eta)$, and $d=1/2-\eta/2$. Let $b_M(z)$ be the bilateral convolution symbol of $B_M$, and $m(z)$ the symbol of $U_S^*$. On each line $a=a_\pm$, M03's arithmetic estimate and phase bound give

$$
 \sup_{\xi}(1+|\xi|)^j |b_M(a+i\xi)|\le (C_j/\eta)^{C_j(1+Y)},\qquad
 |m(a+i\xi)|\le (C/\eta)^{C(1+Y)}\langle\xi\rangle^d
$$

for fixed $j$, up to constants depending on $k_0,s,C_L,j$. Translating an output by $u$ puts $e^{-zu}$ in the symbol. Replacing that translation by $\tau_u-I$ puts $e^{-zu}-1$ there. On these lines the first factor is bounded by $e^{1/2}$ and the second by $C|u|\langle\xi\rangle$, by integration along the real $u$-segment.

Split $V=B_M+B_MU_S^*(M_g-I)U_S$. For its first term apply inverse Mellin transformation on $a_+$ at positive output and $a_-$ at negative output. The row $f\mapsto\int e^{(a+i\xi)y}f(y)\,dy$ has uniformly bounded norm on $H$ by Cauchy–Schwarz since $s>1$. Set

$$
 v_a(t)=\mathbf1_{\{\pm t\ge0\}}v(t)w(t)^{1/2}e^{-at}
$$

on the corresponding output half. The wide norm of the rank-one column $v(t)\mathbf1_{\{\pm t\ge0\}}e^{-(a+i\xi)t}$ is $\|v_a\|_2\le C_s(1+T)^{s/2}\|v\|_2$, because $\eta(T+1)\le1$. Integration of the absolute symbol on that line proves (4) for the first term, using one additional power of vertical decay for the difference.

For the second term the M03 bounded-variation estimate on the reflected mask gives

$$
 \| e^{a\,\cdot}(M_g-I)U_S\|_{H\to H^{-d}_{\mathrm{flat}}}
 \le (C/\eta)^{C(1+Y)}e^{-(a+d)(T/2-1)}\le (C/\eta)^{C(1+Y)}.
$$

The remaining tilted smoothing operator, after the isometry $H^{-d}_{\mathrm{flat}}\to L^2$, has symbol $\langle\xi\rangle^d b_M(a+i\xi)m(a+i\xi)$, with the same translation or difference factor. For $\mathcal A(f)=\sum_{j\in\mathbb Z}\|f\|_{L^2[j,j+1)}$, the flat trace-norm estimate for multiplication after this Fourier multiplier is $C\mathcal A(v_a)\mathcal A(\text{symbol})$. It follows by summing the rank-one exponential Taylor expansion on unit space and frequency cells. At most $2T+5$ unit cells meet the support of $v_a$, so $\mathcal A(v_a)\le(2T+5)^{1/2}\|v_a\|_2$. The symbol bounds control its cell sum, including the extra factor $\langle\xi\rangle$ for the difference. The contour calculation applies first to smooth compact input and extends to $H$ by the M03 identification of the tilted bounded-variation product. Multiplication by the bounded compact $v$ and translation do not alter that identification. These two half-line bounds prove (4). [Tilted symbol and reflected-input estimates (3) and (4)](https://github.com/phi9t/riemann-masullo/blob/ff6de75ef5c9d21bd8a5eef78bfbaba1225520e0/research/global-wide-return/WideReturn.md)

## Removing the observer for physical spatial masks

Write $r_u(t)=r(t+u)$. For any bounded function of bounded variation, $\|r_u-r\|_1\le |u|\operatorname{Var}r$ by integrating its variation measure and exchanging the integrals. Thus $\|r_u-r\|_2^2\le2\|r\|_\infty |u|\operatorname{Var}r\le4|u|$. The identity

$$
 \tau_u Z-Z=M_{r_u-r}\tau_u V+M_r(\tau_u-I)V
$$

and (4) now imply

$$
 \|\tau_uZ-Z\|_1\le E(2+\sqrt{2T})\sqrt{|u|},\qquad |u|\le1 .
$$

Averaging over the translates defining $C_{\chi_\epsilon}$ gives $\|(I-C_{\chi_\epsilon})Z\|_1\le [C(2+T)]^{C(1+Y)}\sqrt{\epsilon}$. The integral exists in trace norm since translations are strongly continuous and $Z$ is trace class. Use the elementary estimate

$$
 \|PZ\|_1\le \|P C_{\chi_\epsilon}Z\|_1+\|(I-C_{\chi_\epsilon})Z\|_1 .
$$

With $\epsilon=\exp(-c_0\sqrt D/(2(K+1)))$, both terms have the stated bound (1). The price of the spatial taper uses only its total variation and is uniform in its width.

## The geometric ordering for rough spatial masks

We give a second argument for (2), which permits arbitrary measurable $r$ satisfying the support and plateau conditions. Since the global theta space is invariant under every translation, $P\tau_u(I-P)=0$ and $(I-P)\tau_{-u}^*P=0$. In the native metric,

$$
 \tau_{-u}^*=M_{w(\cdot+u)/w(\cdot)}\tau_u,\qquad
 [\tau_u,P]=(I-P)(\tau_u-\tau_{-u}^*)P.
$$

The function $\log w=|t|+\tfrac{s}{2}\log(1+t^2)$ is Lipschitz with constant at most $1+s/2$. It follows that $\|[\tau_u,P]\|\le C_s|u|$ for $|u|\le1$, including translations across the origin. In addition, $\|C_\phi(I-\tau_u)\|\le C_{s,\phi}|u|$. Indeed this difference is convolution with $\phi-\tau_u\phi$, whose weighted translation integral is bounded by $|u|$ times a fixed compactly supported derivative norm. Commuting $P$ through $I-\tau_u$ once and averaging over $\chi_\epsilon$ gives

$$
 \|C_\phi P(I-C_{\chi_\epsilon})\|\le C_{s,\phi}\epsilon.
$$

Consequently

$$
 \|C_\phi PZ\|_1\le \|C_\phi\|\|PC_{\chi_\epsilon}Z\|_1+
                     C_{s,\phi}\epsilon\|Z\|_1 .
$$

Apply (3), (4) and the same choice of $\epsilon$. This proves (2) before taking any trace.

## A moving compensated convolution as observer

For the physical cutoffs, (1) permits left observers with known wide operator norm. The full moving signed convolution $B_M=C_{\beta_M}$ satisfies

$$
 \|B_M\|_{H\to H}\le
       [C(2+\log M+|L|)]^{C(1+Y)} .                              \tag{5}
$$

Indeed, if $k_0$ is supported on $[-K_0,K_0]$, the support of $\beta_M$ lies in $[-J,J]$, where $J=K_0+|L|+\log M$. Use the $b_M$ bound from (4) with $\eta=\min(1/16,1/(1+J))$. Inverse Mellin transformation on the appropriate half-line bounds $|\beta_M(t)|$ by $(C/\eta)^{C(1+Y)}e^{-(1/2-\eta)|t|}$. Integrating against $C_s e^{|t|/2}\langle t\rangle^{s/2}$ over $[-J,J]$ proves (5) by the translation bound. This step keeps the large translated sum and its continuum subtraction together. On the polynomial paths above, multiplying (1) by (5) preserves its decay.

These estimates control the arithmetic operator in its specified physical ordering. To deduce the geometric comparison in Masullo §12.3 one must still identify the other signed terms of the local trace with the same global test and its two polar Mellin values. [Upstream comparison problem](https://github.com/mccorvie/riemann-masullo/issues/7353)
