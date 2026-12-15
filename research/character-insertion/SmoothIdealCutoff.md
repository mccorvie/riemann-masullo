# A smooth ideal-norm cutoff with a matched continuum return

Fix a number field $K$, a primitive finite-order Hecke character $\chi$, and a compact smooth convolution kernel $k_0$ on the log-norm line. Smoothing the upper endpoint of the ideal sum and averaging its continuum subtraction over the *same endpoints* gives an $O_A(M^{-A})$ arithmetic completion for every $A>0$. The estimate holds in operator norm on every fixed two-sided exponentially and polynomially weighted $L^2$ space. For the original fixed-input Gaussian counterexample it also holds after both of its physical masks. The taper changes the arithmetic cutoff over a fixed multiplicative interval.

## The cutoff and the pole

Write $a_\chi(n)=\sum_{N\mathfrak a=n}\chi(\mathfrak a)$, with the ideal character extended by zero to ideals not prime to its conductor. Write $L(q)=\sum_{n\ge1}a_\chi(n)n^{-q}$ for the finite-part Hecke $L$-function, meaning the Euler product over finite places. Let $\kappa=\operatorname{Res}_{q=1}L(q)$ for the principal character and $\kappa=0$ otherwise. In the principal case $L(q)=\zeta_K(q)$. Its only pole is the simple pole at one. In the nonprincipal case $L$ is entire. Away from this pole, $L$ and each fixed derivative have polynomial vertical growth on any fixed bounded real strip. These are the classical Hecke continuation and growth estimates, obtained from absolute convergence on a right-hand line, the functional equation and Stirling on a left-hand line, then the finite-order Phragmén–Lindelöf principle and Cauchy estimates. [Hecke's theorem and the gamma factors, §2.3](https://server.mcm.ac.cn/~zheng/ant2.pdf#page=50)

Take $0<u_0<1$ and a nonincreasing real $C^\infty$ function $\psi$ on $[0,\infty)$ equal to one on $[0,u_0]$ and zero on $[1,\infty)$. Let $\nu(u)=-\psi'(u)$. This is a compact smooth probability density away from zero. Define
$$
 S_M(q)=\sum_{n\le M}a_\chi(n)n^{-q}\psi(n/M),\qquad
 J(w)=\int_0^\infty \nu(u)u^w\,du,\qquad
 \widehat\psi(w)=J(w)/w.
 \tag{1}
$$
The last formula follows by integrating the Mellin integral for $\psi$ by parts on $\Re w>0$. The function $J$ is entire with $J(0)=1$ and is rapidly decreasing on every fixed vertical strip. Thus $\widehat\psi$ has the single pole $w=0$ of residue one, with constant term $J'(0)=\int\nu(u)\log u\,du$.

For any fixed real strip $\alpha\le\Re q\le\beta$, integer $j\ge0$, and $A>0$, there exist $C,P$ independent of $M\ge1$ and of $q$ in the strip, such that
$$
 \left|\partial_q^j\left(S_M(q)-L(q)
           -\kappa M^{1-q}\widehat\psi(1-q)\right)\right|
 \le CM^{-A}(1+|\Im q|)^P .
 \tag{2}
$$
At $q=1$ the pole terms in the parentheses are combined by continuation. To prove (2), invert on $\Re w=c>\max(0,1-\alpha)$ and shift to $\Re w=-D$ with $D>\max(A,\beta-1)+1$. The crossed poles are $w=0$ and, for the principal character, $w=1-q$. Their residues have the plus signs on the right of
$$
 S_M(q)=L(q)+\kappa M^{1-q}\widehat\psi(1-q)
 +\frac1{2\pi i}\int_{(-D)}M^w\widehat\psi(w)L(q+w)\,dw .
 \tag{3}
$$
Start at $q\ne1$ and continue the sum of residues through $q=1$. The left contour stays a positive distance from the possible pole of $L$. Its integrand has arbitrary vertical decay in $w$ times fixed polynomial growth in $\Im(q+w)$, so the horizontal integrals vanish and differentiation under the remaining integral gives (2). Each fixed $q$ permits the contour shift, and the integral on the final line gives the stated uniformity. In particular, writing $c_L=\operatorname{FP}_{q=1}L(q)$ in the principal case gives
$$
 S_M(1)=\kappa\log M+c_L+\kappa J'(0)+O_A(M^{-A}).
 \tag{4}
$$
The cancellation in (4) follows from the Laurent expansions of the two different residues. For nonprincipal $\chi$ there is no second residue and $S_M(1)=L(1)+O_A(M^{-A})$.

## Arithmetic convolution on the log line

Use $\widehat f(z)=\int e^{zt}f(t)\,dt$, $\tau_v f(t)=f(t+v)$, ordinary convolution $C_k$, and $q=1/2+z$. Put $k=(\partial_t+1/2)k_0$, so $\widehat k(z)=(1-q)\widehat k_0(z)$. Define
$$
 B_{M,\psi}=
 \sum_{n\le M}\frac{a_\chi(n)}{\sqrt n}\psi(n/M)\tau_{\log n}C_k
 -\kappa\int_0^\infty\nu(u)\sqrt{Mu}\,\tau_{\log(Mu)}C_{k_0}\,du.
 \tag{5}
$$
Indeed $\psi(n/M)=\int\nu(u)\mathbf1_{n\le Mu}\,du$, so (5) averages both parts of the sharp operator at the endpoint $Mu$. Their Mellin multipliers and the limiting multiplier are
$$
 b_M(z)=\widehat k_0(z)\big[(1-q)S_M(q)-\kappa M^{1-q}J(1-q)\big],
 \qquad b_\infty(z)=\widehat k_0(z)(1-q)L(q).
 \tag{6}
$$
Both are entire. At $q=1$ both equal $-\kappa\widehat k_0(1/2)$ exactly for every $M$. This checks the sign and the normalization of the continuum, including the collision in (3). Leaving the continuum at the endpoint $M$ instead would produce the extra multiplier $\kappa M^{1-q}(J(1-q)-1)\widehat k_0(z)$ in that operator relative to (5). For the Gaussian example at real $q=1/8$, $J(7/8)<1$, so the unwanted term has order $M^{7/8}$ whenever $\widehat k_0(-3/8)\ne0$.

**Weighted operator estimate.** Let $H_{a,s}=L^2(\mathbb R,e^{2a|t|}\langle t\rangle^sdt)$, where $a\ge0$, $s\in\mathbb R$, and $\langle t\rangle=(1+t^2)^{1/2}$. If $B_\infty$ denotes convolution with symbol $b_\infty$, then for every fixed $a,s$ and $A>0$,
$$
 \|B_{M,\psi}-B_\infty\|_{H_{a,s}\to H_{a,s}}\ll_{K,\chi,k_0,\psi,a,s,A} M^{-A}.
 \tag{7}
$$
In fact, for every $r,N,j,A$ with $r,N,A\ge0$ and $j$ a nonnegative integer, (2), (6), and rapid vertical decay of all derivatives of $\widehat k_0$ give
$$
 \sup_{|\Re z|\le r}(1+|\Im z|)^N
       |\partial_z^j(b_M-b_\infty)(z)|\ll M^{-A}.
 \tag{8}
$$
Mellin inversion on the lines $\Re z=\pm(a+1)$, choosing the sign of $t$, bounds the physical difference kernel $r_M(t)$ by $C_A M^{-A}e^{-(a+1)|t|}$. Multiplication by powers of $z$ gives this estimate for each physical derivative. Integration by parts in $\Im z$ can additionally give any fixed polynomial decay in $t$. The symbol $b_\infty$ alone has the same strip decay without the factor $M^{-A}$, so its kernel decays faster than every fixed exponential. Finally weighted Young's inequality gives
$$
 \|C_{r_M}\|_{H_{a,s}\to H_{a,s}}
 \le 2^{|s|/4}\int |r_M(u)|e^{a|u|}\langle u\rangle^{|s|/2}\,du.
$$
Here the ratio of the square roots of the weights at $t$ and $t-u$ is bounded by the displayed translation factor, also when $s<0$. This proves (7). On each compact interval of physical $t$, the kernel in (5) is eventually exactly $\sum_{n\ge1}a_\chi(n)n^{-1/2}k(t+\log n)$. Only finitely many $n$ contribute there, their taper is eventually one, and the continuum translate leaves the interval as $M\to\infty$. By the locally uniform convergence just proved, this locally finite ideal kernel is precisely the kernel of $B_\infty$. Formula (6) also preserves every zero jet of $L$ through its order of vanishing. Each field, conductor, kernel and weight is fixed.

## The two physical masks in the Gaussian example

Use the principal mode of $K=\mathbb Q(i)$ with no finite Tate insertion. Let $T=\log M$. Take the spatial mask $r_T$ uniformly bounded, supported on $|t|\le T+O(1)$ and equal to one on $|t|\le T-O(1)$. Let the uniformly bounded reflected mask $\gamma_T$ equal one on $t\ge-T/2+O(1)$. For each fixed $f\in C_c^\infty(\mathbb R)$, the unitary inverse complex Tate multiplier $U$ on this mode satisfies
$$
 \|(M_{\gamma_T}-I)Uf\|_2\ll_{c,f}e^{-cT/2}\qquad(c>0).
$$
Its symbol is a constant phase times a fixed real translation factor times $\Gamma_{\mathbb C}(1/2-z)/\Gamma_{\mathbb C}(1/2+z)$. It is holomorphic with polynomial vertical growth on every strip $-c\le\Re z\le0$. Shifting the inverse transform of $Uf$ to $\Re z=-c$ proves the bound on the negative tail. These are the masks and the archimedean factor of the [sharp Gaussian example](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/character-insertion/GaussianIdealCutoff.md).

With $Z_{M,\psi}=M_{r_T}B_{M,\psi}U^*M_{\gamma_T}U$, it follows for every fixed $a,s,A$ that
$$
 \|(Z_{M,\psi}-B_\infty)f\|_{H_{a,s}}\ll_{A,a,s,f}M^{-A}.
 \tag{9}
$$
To see this, $M_{r_T}(B_{M,\psi}-B_\infty)f$ is controlled by (7), and $(M_{r_T}-I)B_\infty f$ by the arbitrary exponential decay of $B_\infty f$ for compact $f$. The remaining term is $M_{r_T}B_{M,\psi}U^*(M_{\gamma_T}-I)Uf$. Estimate it first in flat $L^2$, where $U^*$ is unitary and (7) gives $\sup_M\|B_{M,\psi}\|_{2\to2}<\infty$. On the support of $r_T$, passing to $H_{a,s}$ costs $O(e^{aT}\langle T\rangle^{|s|/2})$. Choose $c$ large enough and the reflected-tail bound absorbs this factor with $M^{-A}$ to spare. In particular (9) repairs the preprojection failure for the fixed Gaussian example at $a=7/16$.

The full masked statement (9) has a fixed input. Indeed any finite spatial output mask already prevents norm convergence to nonzero $B_\infty$ on flat $L^2$. Translating a unit input arbitrarily far takes its $B_\infty$-output outside the support of that mask; on that complement the error equals $-B_\infty f$ translated. The supremum over inputs is at least $\|B_\infty\|_{2\to2}$. Extending (9) to other idelic operators requires the corresponding estimates for their physical masks and Tate factors. Establishing a signed comparison with a narrow spectral trace is a further problem.

## Comparison with finite logarithmic averaging

For an endpoint $u=e^{-V}$ where $V$ is uniform on $[0,1]$, the matching factor is $J(w)=(1-e^{-w})/w$, with $J(0)=1$. The Mellin integral then has only two powers of decay in the vertical variable. For $K=\mathbb Q(i)$ and $|\Re z|\le7/16$, shifting to $\Re(q+w)=\beta=1/16-\delta$ with $0<\delta<1/16$ gives $\Re w\le-\delta$. The degree-two convexity bound on this line is $O_\epsilon((1+|\Im(q+w)|)^{1-\beta+\epsilon})$. Its exponent is below one for sufficiently small $\epsilon$, so absolute integration gives $O(M^{-\delta})$ with polynomial vertical growth. Taking a slightly larger strip and a slightly larger intermediate exponent preserves the fixed-weight conclusion. This recovers the one-logarithmic-average repair for the Gaussian case. The smooth density in (1) permits every fixed left shift in every fixed field degree.

At the sharp exponent $q=1/8$, a transition confined to an absolute $o(1)$-neighborhood below $M$ cannot accomplish this averaging. Take $M=N+1/2$. All endpoints there give the same sharp ideal sum, and moving the matched continuum by $o(1)$ costs $o(M^{-1/8})$. The original unbounded sharp remainder remains unbounded on these half-integers, since moving any $x$ to $\lfloor x\rfloor+1/2$ preserves its ideal sum and changes the continuum by $O(x^{-1/8})$. Thus the fixed multiplicative transition in (5) changes precisely the arithmetic feature responsible for the counterexample.

## Gaussian numerical check

The [reproducible calculation](check_smooth_ideal_cutoff.py) counts one Gaussian integer $x+iy$, $x>0$, $y\ge0$, per ideal, and uses the independent factorization $\zeta_{\mathbb Q(i)}(q)=\zeta(q)L(q,\chi_{-4})$, with $\kappa=\pi/4$. Its taper equals one through $1/2$ and is flat at both transition endpoints. The two columns show the absolute errors in (3) at $q=1/8$ and in (4) at the colliding pole. Here $c_L=(\pi/4)\gamma+L'(1,\chi_{-4})$.

| $M$ | $q=1/8$ | Finite part at $q=1$ |
|---:|---:|---:|
| 64 | $5.05046\times10^{-2}$ | $1.60447\times10^{-3}$ |
| 256 | $6.11777\times10^{-3}$ | $4.80870\times10^{-5}$ |
| 1024 | $5.06318\times10^{-4}$ | $1.36968\times10^{-6}$ |
| 4096 | $9.06088\times10^{-6}$ | $6.77380\times10^{-9}$ |
| 16384 | $3.40023\times10^{-8}$ | $7.00101\times10^{-12}$ |
