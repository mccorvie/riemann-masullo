# Cancelling the signed completed observation at one sharp reflected cutoff

The diagonal rational detector admits a single-level calibration at the jump of the regular Buchstab derivative at two. For each large integer $b$ there is **one** sharp arithmetic sieve, **one** sharp reflected prime cutoff and a constant translation $s_b=O_H((\log b)/b^2)$ of the original compact probe for which the real finite completed local trace has Gamma average exactly zero. The translation changes the original first-prime observation by a summable amount. The arithmetic and reflected cutoffs have different sizes. The corresponding Gamma average of the absolute trace grows on the scale $b^2/(\log b)^{3/2}$, with the leading constant in (5) below.

Use the real compact seed $H=(\partial^2-1/4)g$ of the [original prime-moment criterion](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-moments/GammaMoments.md), with primitive $g=(e^v b_0(v))'$. Here $b_0$ is the smooth density of the translated infinite dyadic box convolution. Denote its support by $[A_0,B_0]\subset(A,B)\subset(0,\log2)$ and put $m=\int e^{v/2}g(v)dv<0$. Set
$$
 N=\lfloor b(\log b-B-1)\rfloor,\quad t=N/b,\quad h=t/\sqrt b,\quad
 L_b=t+3h,\quad Y=b^{3/2},\quad \ell=\log Y .
$$
Write $\Gamma$ for the Gamma probability law of shape $N$ and rate $b$. Fix one common aperture $T=\log M=(1+e^{2\ell-t-A+2})^3$ throughout the construction. For a fixed shift $s$, write $G_Y(y+s)$ for the continuum-corrected column with modulus $\prod_{p\le Y}p$, upper integer cutoff $M$ and input $H(\cdot-y-s)$. Write $t_X$ for the finite flat polar-free local trace with both physical masks and reflected primes $p\le X$ at this aperture. Define
$$
 U_b(X,s)=\int_0^{L_b}\Re\, t_X(G_Y(y+s))\,d\Gamma(y).
$$
Then for all sufficiently large $b$ one can select $X_b\asymp_H b^2$ and $s_b$ as above so that
$$
 U_b(X_b,s_b)=0,qquad
 \sum_b |\Pi_b(s_b)-\Pi_b(0)|<\infty .                              \tag{1}
$$
Here $\Pi_b(s)$ is the original finite first-prime Gamma observation with the same translation shift. In particular its averages through index $Z$ differ by $O_H(Z^{-1})$, and the shifted averages have the same one-sided growth exponent as the original. The two observations use only primes through $b$ in their original first-prime sums (the local reflected cutoff is larger).

## Transition at two

Put $q=2\ell-t-\log X$, and work on any compact range of $q$ containing $[A_0,B_0]$ in its interior. For bounded $s$ sufficiently small that the shifted primitive stays inside $(0,\log2)$, the normalized Gamma integral has the uniform limit
$$
 V_b(X,s):=\frac{\ell^2 e^{-(t+s)/2}}{X}U_b(X,s)
   =\Phi_g(q-s)+o_H(1),\qquad
 \Phi_g(z)=m(D_2-1/4)+\frac12\int_z^\infty e^{v/2}g(v)dv ,
                                                                    \tag{2}
$$
where $D_2=\sum_{n\ge2}\omega'(2/3+4n/3)$. Let $V_b^{\mathrm{ar}}$ be the same normalized integral with the limiting-column archimedean, retained-prime and polar functional in place of the finite local trace. The finite comparison gives $V_b-V_b^{\mathrm{ar}}=O_H(b^{-K})$ for every fixed $K$. This arithmetic functional also has the uniform derivative estimate
$$
 \partial_s V_b^{\mathrm{ar}}(X,s)=\tfrac12e^{(q-s)/2}g(q-s)+o_H(1).              \tag{3}
$$
Equivalently use the explicit shifted seed
$$
 g_s(v)=e^{-s/2}g(v-s),\qquad
 (\partial^2-1/4)g_s(v)=e^{-s/2}H(v-s).
$$
Its function $F_s(v)=e^{v/2}(g_s'(v)-g_s(v)/2)$ equals $F(v-s)$. The finite observation $U_b$ above uses the unscaled physical translate. Its factor $e^{-s/2}$ enters exactly in $V_b$. Keeping the normalization $e^{-t/2}$ and using $g_s$ gives the same value. These formulas apply to every fixed smooth compact primitive $g$. The sign and root below use the specified dyadic-box primitive.

For completeness we derive the limit from the [signed comparison](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/signed-comparison/SignedComparison.md) and the [smooth sifted-integer formula, (2)](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/signed-comparison/BuchstabTail.md). With $G_Y$'s arithmetic modulus held fixed, the [finite prime-insertion comparison](https://github.com/phi9t/riemann-masullo/blob/f5ad6d000f3a917f515fd88e6e7f7abb6961546b/research/prime-insertion/PrimeInsertion.md) permits changing the reflected set to any prefix through $X$. Use one majorant $Z=e^{2\ell-t-A+2}$ for all these primes (enlarge its fixed prefactor if the compact range requires it). The total physical-comparison error is smaller than $b^{-K}$ for every fixed $K$ on the common aperture. The positive prime samples total $O_H(e^{y/2})$ since all sieve survivors other than one exceed the support norm. The archimedean minus polar term is $O_H(e^{-y/2}+e^{5y/2}Y^{-2})$. For the remaining negative samples put $F(v)=e^{v/2}(g'(v)-g(v)/2)$ and let $y'=y+s$. Their regular contribution is
$$
 -\frac{e^{y'/2}}{\ell^2}\sum_{p\le X}\log p\sum_{n\ge1}
      \int F(v)\,\omega'_{\mathrm{reg}}((y'+n\log p+v)/\ell)dv .  \tag{4}
$$
The atom vanishes for $y'\ge0$ and also for small negative $y'$ with the support separated from zero. The jump at one costs $O_H(e^{y'/2}Ye^{-y'}/\ell)$ by the Chebyshev bound for prime powers. The regular approximation error is $O_H(e^{y'/2}X/\ell^3)$ by summing $e^{-n\log p/\ell}$ with prime weight $\log p$. For the bounded initial range where $y'$ is slightly negative one may regard $s$ instead as a shift of the fixed seed within its support margin. The uniform estimates then apply with nonnegative physical translation $y$. Fixed-order norms of these small shifts are uniformly bounded.

On $t-6h\le y\le t+3h$, $y-t=o(1)$ and $X\asymp b^2$. For $n\ge2$ the argument at $p=uX$ tends to $2/3+4n/3$ for fixed $u>0$. These are continuity points of $\omega'$ (including integers $\ge3$). The prime number theorem makes the normalized weights $X^{-1}\sum_{p\le X}\log p\,\delta_{p/X}$ tend weakly to Lebesgue measure on $[0,1]$. Small bases $p\le\sqrt X$ cost $O_H(\ell\pi(\sqrt X)/X)$ after this normalization. On $\sqrt X<p\le X$, exponential decay on the branches of $\omega'$ gives a summable majorant $C_H e^{-cn}$, so the limit of the $n\ge2$ part of (4) is $mD_2$ on the scale of (2), using $\int F=-m$.

For $n=1$ the argument is $2+[(y-t)+s-q+v+\log(p/X)]/\ell$. At two the left and right limits of $\omega'$ are $-1/4$ and $+1/4$. For each $v$, the limiting measure of the right branch is $(1-e^{q-s-v})_+$, interpreted as zero when $q-s\ge v$. Truncating the bases below $\varepsilon X$ and using the preceding prime-measure convergence gives the asserted limit, since each moving threshold converges to a Lebesgue continuity point on any parameter-convergent subsequence. Dominated convergence in $v$, followed by $\varepsilon\downarrow0$, proves uniformity on compact $q,s$ ranges. The identity
$$
 \int_{v>z}F(v)(1-e^{z-v})dv=-\int_z^\infty e^{v/2}g(v)dv
$$
follows by integrating by parts with $F=(e^{v/2}g)'-e^{v/2}g$. It gives (2) including its sign. The Gamma mass outside the central interval but inside $[0,L_b]$ is $O_H(b^{-18})$ on the lower side; the omitted upper tail has probability $o(1)$ by $h^2/\operatorname{Var}(\Gamma)=t$. Formula (4) and its error bounds give a polynomial bound $O_H((1+X+Y)e^{(t+s)/2})$ for the full trace on the lower side. Hence the same limit holds for the truncated Gamma average.

Differentiating the normalized arithmetic functional in $s$ replaces its primitive by $g_1=(-\partial-1/2)g$ exactly. At fixed levels the limiting column and every derivative decay to arbitrary exponential order at the negative end by Poisson summation, permitting termwise differentiation. The physical trace is continuous in this translation at each finite level by its distributional pairing with the translated smooth compact input. The preceding computation applies to $g_1$. Its upper moment is zero and $\int_z^\infty e^{v/2}g_1(v)dv=e^{z/2}g(z)$, proving (3). Differentiating an asymptotic error is unnecessary.

## A simple crossing for the existing detector

At $2/3+8/3=10/3$ the factorial derivative estimate in the cited Buchstab note gives $|\omega'|\le1/(2\cdot3!)$, and each $n\ge3$ contributes at most $1/(2n!)$. Consequently $|D_2|\le1/12+(e-5/2)/2<1/4$. For $z\le A_0$ and $z\ge B_0$ respectively the values of $\Phi_g$ are $m(D_2+1/4)<0$ and $m(D_2-1/4)>0$.

The box density $b_0$ is positive in the interior of its support and log-concave. Positivity follows by convolving the first box with the tail law, whose support is the entire remaining interval. Log-concavity follows from preservation under convolution of interval densities and passage to the limit. For example, after fixing the first two boxes their continuous convolution is uniformly continuous, and convolving with the remaining boxes converges uniformly as the tail support shrinks. The log-concavity inequalities therefore pass pointwise. The tilted density $e^v b_0(v)$ is also log-concave. Its logarithmic derivative is nonincreasing on the interior, so its derivative $g$ has positive sign up to its possible interval of maxima and strictly negative sign after that interval. Since $\Phi'_g=-e^{z/2}g(z)/2$, the crossing of $\Phi_g$ from negative to positive is unique, occurs after the maxima, and is simple. Denote it by $z_*$. The same argument works immediately for a primitive strictly positive on its support interior, with the endpoint signs reversed. [Prékopa, log-concave measures and marginals](https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf)

## Crossing discrete prime stages

Fix $s=0$ and scan increasing reflected prime cutoffs $X$ between $e^{2\ell-t-B_0}$ and $e^{2\ell-t-A_0}$. The actual real integral $U_b(X,0)$ has opposite signs at these endpoints by (2). It is constant between prime stages since the arithmetic modulus and both physical masks stay fixed. Choose a stage $X_b=p$ where the sign crosses, allowing either endpoint value to be zero.

Across this single prime, (4) before the prime summation, or the individual limiting-column sample plus the prime-insertion comparison, bounds the difference of the **unnormalized** averages by $O_H(e^{t/2}\log X_b/\ell^2)+O_H(b^{-10})$. Indeed $p\asymp b^2>Y$, so all the jump-at-one and positive samples vanish for this prime, and the summable regular majorants for $n\ge1$ cost $O_H(1)$. This reasoning also works at the lower end of the Gamma window. The common finite-aperture error is bounded independently for the two neighboring reflected sets. Thus
$$
 |V_b(X_b,0)|\ll_H \ell/X_b .
$$
This estimate normalizes both sides of the prime jump at the same $X_b$. It requires no bound on prime gaps. Uniform convergence in (2) and uniqueness of the crossing force $q_b=2\ell-t-\log X_b\to z_*$. Equation (3) gives the arithmetic functional a derivative of fixed sign bounded away from zero for all sufficiently small $|s|$, uniformly for large $b$. At opposite displacements $s=\pm C_H\ell/X_b$, for a sufficiently large fixed $C_H$, the arithmetic values have opposite signs with magnitudes $\gg_H\ell/X_b$. The uniform finite-level comparison preserves these signs. Continuity and the intermediate value theorem yield a root $s_b$ in this interval for the genuine signed finite observation. The complex finite trace, if retained, has imaginary part within the physical-comparison error for these real probes.

Finally the original translated first-prime row has derivative $O_H(e^{y/2})$ by Chebyshev and compact support. Its truncated Gamma expectation of $e^{y/2}$ is $O_H(\sqrt b)$ by the density tilt. Hence $|\Pi_b(s_b)-\Pi_b(0)|\ll_H \sqrt b\,\ell/X_b\ll_H b^{-3/2}\log b$, proving (1). The support margin for the economical prime bound remains positive since $B+L_b=\log b-1+o(1)$. The Mellin transform of the limiting coprime column still contains the factor $\zeta(1/2+z)$. Equality (1) calibrates the signed local trace at a sharp pair of levels. The signed comparison with the **uncompleted narrow quotient** is the remaining geometric step.

## Size of the absolute Gamma average

At the calibrated cutoff and shift define $R_b(y)=\Re\,t_{X_b}(G_Y(y+s_b))$, $A_b=X_b e^{t/2}/\ell^2$, and $\sigma_b=\sqrt{t/b}$. Then
$$
 \boxed{\displaystyle
 \int_0^{L_b}|R_b(y)|\,d\Gamma(y)
   \sim \frac{e^{z_*/2}|g(z_*)|}{2}\sqrt{\frac2\pi}\,
       A_b\sigma_b.}                                                   \tag{5}
$$
Here $A_b\sigma_b\asymp_H b^2/(\log b)^{3/2}$. The two physical masks, the modulus, the reflected cutoff and the shift in (5) are exactly the ones in (1).

To establish the slope without differentiating a comparison error, write $R_b^{\mathrm{ar}}(y)$ for the real limiting-column arithmetic functional at these same parameters. Uniformly on $0\le y\le L_b$ one has $R_b(y)-R_b^{\mathrm{ar}}(y)=O_{H,K}(b^{-K})$ for every fixed $K$, by the fixed-aperture comparison used above. At fixed $b$ the $y$ derivative of $R_b^{\mathrm{ar}}$ is its value on the primitive $-g'$ at the same translate, by the absolute convergence of its differentiated samples. Apply the *pointwise*, central-interval calculation leading to (2) to this fixed test. In the notation of (3), $-g'=g_1+g/2$. For $I_b=[t-6h,t+3h]$ one has $\sup_{I_b}|y+s_b-t|=o(1)$, $q_b\to z_*$, $\Phi_g(z_*)=0$ and $\Phi_{g_1}(z_*)=e^{z_*/2}g(z_*)/2$. Hence uniformly for $y\in I_b$,
$$
 \frac{(R_b^{\mathrm{ar}})'(y)}{A_b}=v_*+o(1),
 \qquad v_*:=\tfrac12e^{z_*/2}g(z_*)\ne0.
$$
After integrating this derivative from $t$ to $y$ and restoring the finite trace at both endpoints, there are numbers $\eta_b\to0$ such that
$$
 |R_b(y)-R_b(t)-A_bv_*(y-t)|
 \le A_b\eta_b|y-t|+O_{H,K}(b^{-K})\qquad(y\in I_b).                  \tag{6}
$$

For the tail estimates, let $Z$ have the full shape-$N$, rate-$b$ Gamma law. Its mean and standard deviation are $t$ and $\sigma_b$, and $h/\sigma_b=\sqrt t\to\infty$. The lower Chernoff bound used in the diagonal construction gives $\Pr(Z<t-6h)\le e^{-18t}\ll_H b^{-18}$ for large $b$. Chebyshev gives $\Pr(Z>t+3h)\le 1/(9t)=o(1)$. Thus $\Pr(Z\in I_b)=1-o(1)$, and Cauchy–Schwarz gives
$$
 \mathbb E[|Z-t|\mathbf1_{Z\notin I_b}]
 \le \sigma_b\sqrt{\Pr(Z\notin I_b)}=o(\sigma_b).
$$
The actual integral stops at $L_b$. On its excluded lower part $[0,t-6h)$ the polynomial bound following (4) bounds the absolute integral by $O_H((1+X_b+Y)e^{t/2}b^{-18})=o(A_b\sigma_b)$. No estimate for the finite trace above $L_b$ is needed. The full first centered Gamma moment is zero, so $\mathbb E[(Z-t)\mathbf1_{Z\in I_b}]=o(\sigma_b)$. Integrating (6), using $\mathbb E|Z-t|\le\sigma_b$ and (1), now gives $R_b(t)=o(A_b\sigma_b)$.

Finally, $Z$ is the sum of $N\to\infty$ independent rate-$b$ exponentials. The centered, variance-one normalization converges to a standard normal by the central limit theorem for rate-one exponentials. Its second moments equal one, so its absolute first moments converge to $\sqrt{2/\pi}$. Restriction to $I_b$ changes that first absolute moment by $o(1)$ according to the tail bound just proved. Equation (6), $R_b(t)=o(A_b\sigma_b)$ and the estimate for the lower tail give (5).

The [finite check](check_sharp_seam.py) evaluates the transition and its derivative for a compact polynomial primitive, locates a sharp sign jump over ordinary primes, and corrects it by a small constant shift in a model that retains the first-power transition and the limiting higher-power coefficient. It also tests the absolute Gamma asymptotic on the limiting profile. The two finite runs cross at $p=28{,}949$ and $p=90{,}481$, with $|s|p/\log p$ equal to $0.3440$ and $0.5559$. Rules of orders 16 and 24 give the same two stages and shifts agreeing within $8\cdot10^{-17}$. On the limiting profile, the ratio of the absolute Gamma mean to its prediction reaches $0.99999604$ at $b=10^9$. Equations (1) and (5) for the physical trace follow from the comparison above.
