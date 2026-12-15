# Signed rational comparison for translated probes and their sharp completions

For the rational principal type, the original translated probe has an effective comparison between the actual flat polar-free local trace and the complete wide spectral trace. On its sharp coprime completion the same comparison leaves one explicit distribution supported at primes above the sieve endpoint. Its full leading term, including all powers of those primes, is computed in the [Buchstab tail theorem](BuchstabTail.md). The upper polar moment created by the finite continuum return agrees with the local polar row, including the reflected taper. The estimates concern the square-root aperture of Masullo §12.4. The global spectral comparator here uses half-width $1/2$ and all nontrivial zeta zeros with multiplicities. [Upstream comparison problem, §12.3 and p. 520](https://github.com/mccorvie/riemann-masullo/issues/7353) · [Native square-root path and local projection](https://github.com/mccorvie/riemann-masullo/pull/7884)

## One family in every radial chart

Use log norm $t$ and Haar measure $dt$. Let $V_F,V_S$ be the native global and local norm-one volumes. The single native global source is $\varphi_y(c)=V_F^{-1}k_y(\log|c|)$. For a compact $S$-idèle lift $f$ periodizing to this source, #7461 gives, for every continuous compact scalar weight $a$,
$$
 \frac{V_F}{V_S}\int_{I_S}f(g)a(\log |g|_S)d^\times g
 =\int_{C_F}\varphi_y(c)a(\log|c|)d^\times c
 =\int_\mathbb R k_y(t)a(t)dt.
$$
Thus the raw local log-norm pushforward of $f\,d^\times g$ is $(V_S/V_F)k_y(t)dt$. The native normalization of the trace by $V_F/V_S$ gives the same additive convolution profile $k_y$ in every selected trivial radial type. This identifies the angular average after periodization. The compact lift itself can vary with $S$ and need not be pointwise radial. Equivalently one may work throughout with probability angular measures and profile $k_y$, as below. The p. 520 outside-place support condition holds for the original detector at $S_Y$. The internally generated translated sum $G_M$ has a long negative tail in log norm and requires the separate omitted-prime calculation in (10). [Weighted pushforward of the $S$-idèle lift](https://github.com/mccorvie/riemann-masullo/pull/7461) · [Existence of a compact lift for the original wide test](https://github.com/mccorvie/riemann-masullo/pull/7616)

Fix $0<a<b$ and $g\in C_c^\infty((a,b))$, possibly complex. Write $g_y(t)=g(t-y)$ for $y\ge0$, $\partial=d/dt$, and set
$$
 k_y=(\partial^2-1/4)g_y,\qquad j_y=(\partial-1/2)g_y,\qquad k_y=(\partial+1/2)j_y.
$$
Write $H_f(z)=\int e^{zt}f(t)dt$ and $P_\pm(f)=H_f(\pm1/2)$. Both polar moments of $k_y$ vanish. Every smooth compact above-one profile with both moments zero has a unique compact primitive $g$ for $\partial^2-1/4$ in its containing interval. For example, invert the two first-order factors in turn from $-\infty$. The vanishing moments cancel the right-hand exponential tails. Multiplication by $e^{-i\eta t}$ inside a nonnegative bump $g$ makes $H_{g}(i\eta)\ne0$, so $k$ still detects the chosen critical frequency. [Compact polar-filter theorem](https://github.com/mccorvie/riemann-masullo/pull/7517) · [Translated criterion](https://github.com/mccorvie/riemann-masullo/pull/7489)

Take $Y$ large with $\log Y\ge y+b+1$, let $S_Y=\{p:p\le Y\}$, $Q=\prod_{p\le Y}p$, and $d_Q=\prod_{p\mid Q}(1-1/p)$. Fix this arithmetic $Q$ throughout the reflected-phase insertion chain. Form the compact smooth finite-stage kernel and the locally finite theta column
$$
 G_M(t)=\sum_{\substack{n\le M\\(n,Q)=1}}n^{-1/2} k_y(t+\log n)
             -d_Q\sqrt M\, j_y(t+\log M),\qquad
 h_Q(t)=\sum_{(n,Q)=1}n^{-1/2} k_y(t+\log n).
$$
Here $M\ge1$ is real and the finite sum is right-closed. Set $\delta=1/\log Y$ and $A_Y=\sqrt Y/\log Y$. We take $\log M>y+b+1$ and $\log M,T\ge D\sqrt Y$ for sufficiently large fixed $D$. The larger common path $T=\log M=(1+Y)^3$ is also available. The kernels $k_y,G_M,h_Q$ vanish for $|t|<\kappa$ with one fixed $\kappa=\min(a,1)/2>0$. For $n=1$ the test starts above $a+y$. For every remaining sieve survivor $n>Y$ one has $t+\log n>y+b$ on this interval. The return lies strictly below $-1$. Each kernel also vanishes for $t>y+b$.

## The polar pair and the local rank-one subtraction

For any squarefree $Q$ and every $M\ge1$ one has the exact scalar equations
$$
 P_+(G_M)=d_Q H_{g_y}(1/2),\qquad P_-(G_M)=0.                           \tag{1}
$$
Indeed every copy of $k_y$ has both moments zero. For the return, $H_{j_y}(z)=-(z+1/2)H_{g_y}(z)$, and the transform of $j_y(\cdot+\log M)$ has the factor $M^{-z}$. The coefficient $-d_Q\sqrt M$ therefore gives (1) for every $M$. For $h_Q$, the transform identity is
$$
 H_{h_Q}(z)=(z^2-1/4)H_{g_y}(z)\zeta(1/2+z)\prod_{p\mid Q}(1-p^{-1/2-z}).       \tag{2}
$$
The identity follows initially for $\Re z>1/2$ where the series is absolutely integrable termwise. Each $h_Q$ vanishes sufficiently far right and decays with all derivatives faster than every exponential to the left by Poisson summation and finite Möbius inversion. Thus (2) continues through both polar sites. At $z=1/2$ the simple zero in $z^2-1/4$ cancels the zeta pole of residue one. At $z=-1/2$ the test factor vanishes. This gives both values in (1) for $h_Q$. [Theta-column proof](https://github.com/phi9t/riemann-masullo/blob/a2728a3b46e826b00230f58ef8dcd841202ff9f2/research/sharp-gated-dilations/SharpSpatialCompletion.tex)

Write $b_T=-T/2$ and $e(t)=1_{t\ge b_T}\exp(-(t-b_T)/2)$. For a reflected threshold $b_T+d$, $0\le d\le1$, define the local polar row before the outer spatial multiplier by
$$
 D_d(f)=\langle e,C_f1_{[b_T+d,\infty)}e\rangle
       =e^{-d/2}\int f(t)e^{-|t+d|/2}dt.                                  \tag{3}
$$
The inner product is linear in its second argument. To get (3), the inner integral over the unshifted input is $e^{-t/2}\int_{\max(d,-t)}^\infty e^{-u}du$. The spatially unmasked row for an actual survival function is the probability average of (3). [Normalized reflected polar vector and mask](https://github.com/mccorvie/riemann-masullo/pull/7884)

For every $M\ge1$ the exact formula, including a continuum return straddling the seam, is
$$
 D_d(G_M)=d_Q\int_{-\infty}^{\log M-d}e^{u/2}g_y(u)du
  -e^{-d/2}\sum_{\substack{n\le M\\(n,Q)=1}}n^{-1/2}g_y(\log n-d).       \tag{4a}
$$
Indeed, after changing $u=t+\log M$ in the return, integrate $(\partial-1/2)g_y$ by parts. Below $u=\log M-d$ the derivative of the continuous weight is plus one half times the weight, and the resulting coefficient after the return is $+d_Q e^{u/2}$. Above this point the derivative is minus one half times the weight, and the resulting coefficient vanishes. The first sum follows from the derivative jump given below. When $\log M>y+b+1$, (4a) gives the **exact seam correction**
$$
 D_d(G_M)=P_+(G_M)-e^{-d/2}
       \sum_{\substack{n\le M\\(n,Q)=1}}n^{-1/2}g_y(\log n-d).               \tag{4}
$$
In distributions $(\partial^2-1/4)e^{-|t+d|/2}=-\delta_{-d}$, because the first derivative jumps from $+1/2$ to $-1/2$. This evaluates every first-sum term in (4). The support of the return lies in $t<-d$, where the weight in (3) is exactly $e^{t/2}$, so it contributes $+P_+(G_M)$. The sum in (4) vanishes under $\log Y\ge y+b+1$. The term $n=1$ has argument $-d\le0$ while each other surviving $n$ exceeds $Y$. In particular the unmasked local row equals the induced upper polar term for **every** threshold in the law. For the original detector $D_d(k_y)=0$ at each such $d$, by the same seam derivative. A general choice of $Q$ can have a nonzero seam correction.

For fixed $Q$, (4) extends to $h_Q$ with the sum over all survivors. On the flat Fourier line the sharp-endpoint bound gives $\|G_M-h_Q\|_\infty\to0$ as $M\to\infty$ at each fixed $Y,Q,y$. The integrable weight in (3) permits the limit, (1) is independent of $M$, and compact support stabilizes the finite seam sum. The nonzero contribution in (1) can grow like $e^{y/2}d_Q$ on a translated family.

On $F=L^2(\mathbb R,dt)$ put $A_S(f)=M_r C_fU_S^*M_\gamma U_S$, with spatial profile $r$, reflected survival function $\gamma$ and Tate isometry $U_S$. The flat full-band trace equals $\mathrm{Tr}(A_S(f))$, since $\gamma$ is supported at and above $b_T$. Its polar-free trace $t_S(f)$ subtracts the single scalar $\langle U_S^*e,A_S(f)U_S^*e\rangle$. Replacement of the outer $M_r$ by $I$ **in this scalar** costs at most
$$
 C\exp(C A_Y-\delta(T/2-2))                                             \tag{5}
$$
for $f=k_y,G_M,h_Q$, uniformly in the reflected stages $S\subseteq S_Y$. In detail, put $v=U_S^*e$ of norm one. The replacement error is bounded by $\|(M_r-I)C_f U_S^*(\gamma e)\|_2$. On the two output tails conjugate the smoothing multiplier $C_f U_S^*$ by $e^{\pm\delta(t-b_T)}$. Its operator norm there before the tail weights is at most $C e^{C A_Y}$, by the two vertical symbol bounds, the Tate factor estimate from prime insertion and $e^{\delta y}\le e$. Also $\|e^{\pm\delta(t-b_T)}\gamma e\|_2\le(1-2\delta)^{-1/2}$. The two output weights gain $e^{-\delta(T/2-2)}$. Thus (3) through (5) include both physical masks and the sign of the continuum. [Shifted-symbol and polar estimates](https://github.com/phi9t/riemann-masullo/blob/5dca0bb754e0af98f30fc961620e36ff0fc4a79b/research/prime-insertion/PrimeInsertion.md)

## The archimedean anchor on the moving tests

In the real even chart the unitary half-density map is $Jf(t)=e^{t/2}f(e^t)$ from $L^2(\mathbb R_+,dx)$ to $F$. In rational self-dual normalization the even Fourier transform is $(\mathcal F_c f)(\xi)=2\int_0^\infty \cos(2\pi x\xi)f(x)dx$. If $I$ reflects log norm, its Mellin relation is $J\mathcal F_cJ^{-1}=U_\infty^* I=I U_\infty$, with $U_\infty^*$ of multiplier $\pi^{-z}\Gamma(1/4+z/2)/\Gamma(1/4-z/2)$ on $z=i\xi$. To check it, integrate $2\cos(2\pi x\xi)\xi^{s-1}$ and use the gamma duplication and reflection identities at $s=1/2+z$. Thus the hard reflected threshold equals cosine bandlimiting to $0\le\xi\le B$ with $B=e^{T/2-d}$. A hard spatial radius $R$ imposes $R^{-1}\le x\le R$. Compact dilation by log shift $t$ acts as $a^{-1/2} f(x/a)$ for $a=e^t$. [Native rational factor and physical radius order](https://github.com/mccorvie/riemann-masullo/pull/7884)

The hard raw trace for $f$ supported away from $t=0$ is $\int f(t)W_{R,B}(t)dt$, where
$$
 W_{R,B}(t)=\frac{e^{-t/2}}{\pi}\sum_{c=1-e^{-t},\,1+e^{-t}}
   \frac{\mathrm{Si}(2\pi BRc)-\mathrm{Si}(2\pi Bc/R)}{c},\qquad
 \mathrm{Si}(x)=\int_0^x\frac{\sin u}{u}du.                          \tag{6}
$$
Indeed the diagonal integrand in $x$ is $4e^{-t/2}\int_0^B\cos(2\pi e^{-t}x\xi)\cos(2\pi x\xi)d\xi$. The cosine product gives the two denominators, integration in $\xi$ gives $\sin(2\pi Bxc)/(\pi x c)$ in each summand, and integration over $x\in[R^{-1},R]$ gives (6). At finite $M$ all dilation profiles are compact. For trace identification one can cyclically compress to $x\in[R^{-1},R]$, then factor the kernel through $\xi\in[0,B]$. The two bounded-rectangle Fourier kernels are Hilbert–Schmidt, and their trace pairing gives this diagonal formula. Bounds for general $r,\gamma$ follow by averaging the hard radii of the physical laws. For $f=G_M$ no limit in the trace formula for a noncompact test is needed.

Uniformly for all $|t|\ge\kappa$ and $B/R\le1\le BR$,
$$
 |W_{R,B}(t)-W_\infty(t)|\le C_\kappa[(B/R)^{1/2}+(BR)^{-1}],\qquad
 W_\infty(t)=\frac{e^{-|t|/2}}{1-e^{-2|t|}}.                          \tag{7}
$$
For the large endpoint replace $\mathrm{Si}(2\pi BRc)$ by $(\pi/2)\operatorname{sgn}c$ with error $O((BR|c|)^{-1})$ by an integration by parts. For both possible $c$, $|c|\ge c_\kappa(1+e^{-t})$. This bounds the large endpoint error by $C_\kappa (BR)^{-1}$. At the floor use $|\mathrm{Si}(x)|\le C\min(1,|x|)$. Writing $u=e^{-t}$ and $\lambda=B/R$, the summands are bounded by $C_\kappa \sqrt{u}\min((1+u)^{-1},\lambda)\le C_\kappa\sqrt\lambda$. The limit equals $e^{-t/2}(|1-e^{-t}|^{-1}+(1+e^{-t})^{-1})/2$, which simplifies to (7) on both half-lines. In particular the estimate covers arbitrarily distant negative translates of the arithmetic probe.

The M01 endpoint bound on $\Re z=\pm\delta$ gives $|G_M(t)|\le C e^{C A_Y}e^{-\delta |t|}$ by Fourier inversion, uniformly in $M,Q,y$. Hence $\|G_M\|_1\le C\delta^{-1}e^{C A_Y}$. The physical square-root laws have $R\asymp e^T$, $B\asymp e^{T/2}$ uniformly over their supports. For the printed taper condition on p. 519, write $\Lambda=e^T$ and choose smooth probability laws of physical width $\epsilon=(1+\Lambda)^{-2}$ below $\Lambda$ and $\sqrt\Lambda$. Then $\epsilon\Lambda\to0$. The larger width $(1+\Lambda)^{-1}$ used as a model in #7884 gives $\epsilon\Lambda\to1$. Both choices obey the same plateau, support and variation estimates used here. The lower spatial edge is the reciprocal of the same radius $R$. [Masullo, chapter 12, p. 519](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/transcription/chapters/chapter-12.md#L1315) The raw archimedean trace differs from $\int W_\infty G_M$ by $O(\delta^{-1} e^{C A_Y-T/4})$. Replacement of $G_M$ by $h_Q$ in this last integral costs $O_\kappa(e^{C A_Y}M^{-\delta})$, because both share the fixed gap, $W_\infty$ is integrable outside it and the uniform flat symbol difference bounds $\|G_M-h_Q\|_\infty$. For $k_y$ the same anchor estimate holds directly, with $\|k_y\|_1=\|k\|_1$.

## Two signed trace statements

Write $W(f)=\int f(t)W_\infty(t)dt$ for the above gap-supported tests and $\mathcal P_p(f)=(\log p)\sum_{l\ge1}p^{-l/2}[f(l\log p)+f(-l\log p)]$. The rational all-zero explicit formula in this convention is
$$
 \sum_\rho m_\rho H_f(\rho-1/2)
 =P_+(f)+P_-(f)-W(f)-\sum_p\mathcal P_p(f).                           \tag{8}
$$
This is the Guinand–Weil formula with the logarithmic-derivative gamma integral converted to physical log norm. For a test zero near $t=0$, the constant terms in $\operatorname{Re}\psi(1/4+i\xi/2)-\log\pi$ integrate to zero. The decaying exponential in the integral representation of the digamma function gives $-W_\infty$ after Fourier inversion and $u=2|t|$. Complex nonsymmetric profiles follow by linearity and even symmetrization, since the zero multiset is symmetric under $\rho\mapsto1-\rho$. At fixed $Q$, $h_Q$ and its derivatives have the rapid tails stated following (2), so its prime and zero sums converge absolutely. Equivalently one may pass to it through smooth compact truncations in every fixed exponential-weighted test seminorm. [Bombieri, *Remarks on Weil’s quadratic functional in the theory of prime numbers, I*, §2](https://www.bdim.eu/item?fmt=pdf&id=RLIN_2000_9_11_3_183_0) · [Guinand–Weil formula, Hejhal, vol. I, p. 35](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/weilexplicitformula.htm)

**Original global detector.** On the stated path, uniformly for $0\le y\le\log Y-b-1$,
$$
 \boxed{\ t_{S_Y}(k_y)=-\sum_\rho m_\rho H_{k_y}(\rho-1/2)
                  +O(e^{-cA_Y}).\ }                                    \tag{9}
$$
M02 prime insertion gives the sum $+\sum_{p\le Y}\mathcal P_p(k_y)$ relative to the archimedean anchor, with exponentially small aggregate error. The translation adds $e^{\delta y}\le e$ to the tilted symbol bounds in the proof. All $p>Y$ make zero contributions, for both orientations and all powers, since the support is positive and bounded above by $y+b<\log Y$. By (3) through (5) the polar row is exponentially small. Equations (7) and (8) now give (9). The sum in (9) is the rational principal wide quotient trace at half-width $1/2$ in the spectral convention. This corollary compares that full wide trace with the actual flat local compression. [Global wide trace and common kernel](https://github.com/mccorvie/riemann-masullo/pull/7607)

**Sharp arithmetic completion.** The finite translated test sum and its continuum return together satisfy
$$
 \boxed{\ t_{S_Y}(G_M)=-\mathcal E_Y(y)+O(e^{-cA_Y}),\qquad
  \mathcal E_Y(y)=\sum_{p>Y}(\log p)\sum_{l\ge1}p^{-l/2}h_Q(-l\log p).\ }       \tag{10}
$$
M02 prime insertion for the moving sharp symbol gives $+\sum_{p\le Y}\mathcal P_p(h_Q)$ relative to the anchor. The change $G_M\to h_Q$ in this prime distribution costs at most $C\sqrt Y\|G_M-h_Q\|_\infty$. Use (5) to subtract the scalar $P_+(h_Q)$ and (7) at the archimedean place. The resulting expression is $W(h_Q)+\sum_{p\le Y}\mathcal P_p(h_Q)-P_+(h_Q)$. Equation (2) makes each term in the all-zero sum of (8) equal to zero, with its full multiplicity, and $P_-(h_Q)=0$. Finally $h_Q(l\log p)=0$ for each $p>Y$ and every $l\ge1$, including a prime immediately beyond $Y$, because $l\log p>y+b$. This proves (10). Prime powers $p^l>Y$ with *base* $p\le Y$ were already retained in $\mathcal P_p(h_Q)$, including their negative samples.

The archimedean term and the activated pole admit a second useful exact computation. On $t\ge0$ one has $h_Q=k_y$. Since $P_+(k_y)=0$, the integral of $e^{t/2}h_Q$ on $t<0$ equals $P_+(h_Q)$. Subtracting the first exponential in $W_\infty$ on that half-line gives
$$
 W(h_Q)-P_+(h_Q)-W(k_y)=
 \sum_{j\ge1}H_{k_y}(2j+1/2)\left[\zeta(2j+1)\prod_{p\le Y}(1-p^{-2j-1})-1\right].       \tag{11}
$$
For $n>1$ coprime to $Q$, each translated summand is supported at $t\le y+b-\log n<-1$. There $W_\infty(t)-e^{t/2}=e^{5t/2}/(1-e^{2t})$. The integral of its absolute product with the $n$th summand is at most $C_g e^{5y/2}n^{-3}$. This proves absolute convergence of the expansion and identifies the Euler product. In particular the magnitude of (11) is at most $C_g e^{5y/2}Y^{-2}$. For $Y\ge e^{2y}$ this error already decays exponentially in the translation. The next obstruction to absolute control is a finite-place term. The companion calculation evaluates the first power of every retained prime on the negative half-line. [First-power asymptotic](FirstPower.md)

All errors in (5), (7), (9) and (10) are absorbed by the stated rates when $D$ is sufficiently large. For finite-stage decomposition (10) should be read with the outer prime sum taken **after** the locally finite signed theta sum defining each sample. This retains the cancellation of the upper polar moment. Exchanging absolute values through that inner sum would lose it. The M03 estimate on the same larger path controls the observed sharp completion in the wide global quotient. The [Buchstab tail theorem](BuchstabTail.md) evaluates $\mathcal E_Y(y)$ on power-law paths. Its growth rules out absorbing this whole term into a decaying Abel error for a probe with nonzero upper primitive moment. A signed comparison on the original detector at narrower widths remains open. [Wide return theorem](https://github.com/phi9t/riemann-masullo/blob/ff6de75ef5c9d21bd8a5eef78bfbaba1225520e0/research/global-wide-return/WideReturn.md) · [Observed physical cutoff ordering](PhysicalReturn.md) · [Unsigned operator and kernel sizes](UnsignedSize.md)

Upstream #7928 records the fixed-test full and polar-free wide-strip limits, #7929 identifies the fixed-test actual full-band correction, and #7930 expresses the p. 520 assembly. Equations (9) and (10) give estimates uniform in a growing rational prime set, a translated test and its signed arithmetic completion on one two-cutoff path. The fixed-test wide interpretation of (9) is already present upstream. [Level readings](https://github.com/mccorvie/riemann-masullo/pull/7928) · [Actual full-band comparison](https://github.com/mccorvie/riemann-masullo/pull/7929) · [Page 520 assembly](https://github.com/mccorvie/riemann-masullo/pull/7930)

The quadrature script tests (1), (3), (4) and the positive- and negative-$t$ cases of (6). For $g(t)=\exp(1-1/(1-v^2))$ on $|v|<1$, zero elsewhere, $v=(t-1.05)/0.20$, $y=0.31$, $Y=17$, $M=83$, the full sieve gives $P_+=0.086080178469$ and the same local row for $d=0,\log5-1.36,0.63,1$. With $Q=2$ and $d=\log5-1.36$ the omitted seam is $0.394775546446$ and the actual row is $-0.156359791724$. Direct two-variable cosine quadrature for $R=3.5,B=2.3$ agrees with (6) at $t=0.63,-0.88$ to better than $10^{-14}$. [Reproduce the checks](check_signed_local.py)
