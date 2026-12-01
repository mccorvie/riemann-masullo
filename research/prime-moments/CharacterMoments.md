# One signed first-prime average for a primitive Dirichlet character

For each primitive Dirichlet character $\chi$, one real sequence of finite prime sums detects the rightmost real part of the zeros of $L(s,\chi)$. Its negative excursions suffice even in the presence of a real exceptional zero. The same sequence determines the multiplicities for $\chi$ and its dual separately. The seed, the complex number used to take a real part, and the cutoff through the observation index are common to all conductors.

## The observable and the theorem

Fix $0<A<B<\log 2$, write $C=B+1$, and use the real seed $H\in C_c^\infty((A,B))$ constructed below. Set $h(z)=\int H(u)e^{zu}\,du$. Write $q$ for the conductor, extend $\chi$ by zero on nonunits, and put $\delta_2(\chi)=1$ if $\chi^2$ is principal on $(\mathbb Z/q\mathbb Z)^\times$, and $0$ otherwise. This includes the primitive principal character of conductor one. At integer $b\ge1024$ put
$$
 t_b=\log b-C,\qquad N_b=\lfloor bt_b\rfloor,\qquad
 L_b=\frac{N_b}{b}\left(1+\frac{3}{\sqrt b}\right),\qquad
 H_b(u)=\int_0^{L_b}\frac{b^{N_b}y^{N_b-1}e^{-by}}{(N_b-1)!}H(u-y)\,dy.
$$
The inequality $3\log b/\sqrt b<1$ holds throughout this range, so $B+L_b\le\log b$. Define the real numbers
$$
 D_{\chi,b}=\sum_{p\le b}\frac{\log p}{\sqrt p}
       \Re\big((1+i)\chi(p)\big)H_b(\log p)
       +\frac{\delta_2(\chi)}2h(0),\qquad
 D_\chi(X)=\frac1X\sum_{1024\le b\le X} D_{\chi,b}.
 \tag{1}
$$
Let $m_\chi(w)$ be the order of $L(s,\chi)$ at $s=1/2+w$ for nontrivial zeros and zero elsewhere. Define $\Theta_\chi=\sup_{m_\chi(w)>0}\Re w$. Conjugation and the functional equation preserve the multiplicity under $w\mapsto-\bar w$ for this same $\chi$, so $0\le\Theta_\chi\le1/2$.

**Theorem.** For every fixed primitive $\chi$, with $v_-=\max(0,-v)$,
$$
 \boxed{\displaystyle
 \limsup_{X\to\infty}\frac{\log(1+D_\chi(X)_-)}{\log X}=\Theta_\chi.}
 \tag{2}
$$
The same formula holds for integer $X$ and after deleting the fixed square correction in (1). Thus GRH for this individual $L$-function is equivalent to $D_\chi(X)\ge -C_{\chi,\epsilon}X^\epsilon$ for every $\epsilon>0$ and all sufficiently large integer $X$. It is also equivalent to a uniform lower bound on this one sequence. Under GRH the sequence is bounded in absolute value. The constants in the proof may depend on the conductor.

There is a multiplicity statement for the corrected sequence. The Laplace transform of $-D_\chi(e^t)$ on $t\ge0$ continues meromorphically to $\Re s>0$. At a site $w$ there its residue is
$$
 d_w=K(w)\frac{(1+i)m_\chi(w)+(1-i)m_\chi(\bar w)}2,\qquad
 K(w)=\frac{e^{-Cw}h(w)}{1+w}.
 \tag{3}
$$
Set $d_w=0$ at a regular point. Both oriented multiplicities can be read from the single complex residue of this *real* signal. The critical-line orders, including the central order, are given by (9) below.

## One seed for every character

Choose $a,\ell>0$ with $[a,a+\ell]\subset(A,B)$. Let $g$ be the probability density of $a+\sum_{j\ge1}U_j$, where the $U_j$ are independent uniforms on $[0,\ell 2^{-j}]$. Its transform is
$$
 G(z)=e^{az}\prod_{j\ge1}\frac{e^{\ell 2^{-j}z}-1}{\ell 2^{-j}z}.
$$
Each factor is one at zero, its other zeros are purely imaginary, and the deviations from one are locally summable. The product is nonzero for $\Re z>0$. On the imaginary axis any fixed number of factors gives that many powers of Fourier decay, since the other factors have absolute value at most one. Fourier inversion therefore gives a smooth compact density. Take
$$
 H=(1/4-\partial_u^2)(e^u g(u)),\qquad h(z)=(1/4-z^2)G(1+z).
 \tag{4}
$$
The two polar moments vanish. Throughout $|\Re z|<1/2$ the transform is nonzero, and $h(r)>0$ for every real $-1/2<r<1/2$. In particular $h(0)>0$ retains any central zero. Its cost on the arithmetic side is the explicitly evaluated square term in (1).

## The translated identity and its orientation

Let $\chi(-1)=(-1)^\kappa$ with $\kappa=0$ or $1$. On $y\ge0$ set
$$
 P_{k,\chi}(y)=\sum_p\frac{\chi(p)^k\log p}{p^{k/2}}H(k\log p-y),\qquad
 S_\chi(y)=\sum_w m_\chi(w)h(w)e^{wy}.
$$
The primitive Dirichlet explicit formula on this positive-support test gives
$$
 \sum_{k\ge1}P_{k,\chi}(y)=-S_\chi(y)-
 \int_0^\infty H(u-y)\frac{e^{-(1/2+\kappa)u}}{1-e^{-2u}}\,du.
 \tag{5}
$$
Indeed $h(z)e^{zy}$ is the centered transform of the translate. On the right integration line the Euler expansion of $-L'/L(1/2+z,\chi)$ pairs $\chi(p)^k$ with the *positive* position $k\log p$. A nontrivial zero contributes $-m_\chi(w)h(w)e^{wy}$. The term with $\bar\chi(p)^k$ pairs with the negative position, where this test is zero. Both principal polar evaluations vanish by (4). The log-conductor and other terms proportional to the value at norm one vanish because $H(-y)=0$. The geometric series for the gamma term has exponents $1/2+\kappa+2j$, $j\ge0$. In the zeta case its $j=0$ integral is zero by $h(-1/2)=0$, in agreement with the first actual trivial zero at $-2$. A prime dividing $q$ has local Euler factor one and gives zero at every positive power in (5). The classical ingredients are the [primitive explicit formula, Theorem 7](https://sites.unimi.it/molteni/research/papers-pdf/Explicit%20formulae%20for%20L-functions%20and%20generators%20of%20the%20class%20group.pdf#page=38) and the [Dirichlet functional equation](https://dlmf.nist.gov/25.15).

The integral in (5) is $O_H(e^{-(1/2+\kappa)y})$. For $k\ge3$ there are $O_H(1+y)$ possible exponents, $p\le e^{(y+B)/3}$, and each term is $O_H((1+y)e^{-y/2})$. Their total absolute contribution is $O_H((1+y)^2e^{-y/6})$. For the squares write $R=e^{y/2}$ and $f(v)=H(2\log v)/v$. The fixed-modulus prime number theorem and partial summation give
$$
 P_{2,\chi}(y)=R^{-1}\sum_p\chi(p)^2\log p\, f(p/R)
 \longrightarrow \delta_2(\chi)\int f(v)\,dv
 =\frac{\delta_2(\chi)}2 h(0).
$$
The principal case has density one after summing over all reduced classes. Deleting the finitely many ramified primes preserves that density. In the nonprincipal case the reduced-class character sum is zero. Chebyshev's estimate bounds these square rows uniformly in $y$. The required asymptotic is pointwise for fixed $q$, including when a real character has an exceptional zero. [Prime number theorem in progressions, Theorem 1.2](https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf#page=5)

Consequently $P_{1,\chi}(y)=-S_\chi(y)-\delta_2(\chi)h(0)/2+r_\chi(y)$ with $r_\chi$ bounded and tending to zero. Chebyshev also gives $|P_{1,\chi}(y)|\ll_H e^{y/2}$. Rapid vertical decay and the classical local zero count give $\sum_w m_\chi(w)|h(w)|(1+|w|)^j<\infty$ for every fixed $j$. Thus $|S_\chi^{(j)}(y)|\ll_{H,\chi,j}e^{y/2}$ on $y\ge0$. [Koukoulopoulos, *The Distribution of Prime Numbers*, Lemma 11.4](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=125)

## Compact sampling through $X$

Let $Y$ have Gamma distribution of shape $N_b$ and rate $b$. Then $\mathbb E Y=t_b+O(b^{-1})$ and $\operatorname{Var}Y=O((1+t_b)/b)$. Taylor expansion of $S_\chi$ about $t_b$ has a remainder bounded by a constant times $(Y-t_b)^2(e^{Y/2}+e^{t_b/2})$. Weighting the density by $e^{Y/2}$ gives rate $d=b-1/2$ and multiplier $(b/d)^{N_b}=O(\sqrt b)$. At this rate the mean is $t_b+O((1+t_b)/b)$ and the variance is $O((1+t_b)/b)$. The linear term and this remainder give
$$
 \mathbb E S_\chi(Y)=S_\chi(t_b)+O_{H,\chi}((1+\log b)/\sqrt b).
$$
The bounded $r_\chi(Y)$ tends to zero in expectation because $Y\to\infty$ in probability. For the discarded tail put $u=dL_b/N_b-1$. Eventually $5/(2\sqrt b)\le u\le1/2$, so the Gamma Chernoff bound and $u-\log(1+u)\ge u^2/(2(1+u))$ give $\Pr_d(Y>L_b)\le e^{-2N_b/b}=O_B(b^{-2})$. Thus $\mathbb E_b[|P_{1,\chi}(Y)|\mathbf1_{Y>L_b}]=O_H(b^{-3/2})$. This proves $D_{\chi,b}=-\Re((1+i)S_\chi(t_b))+o_{H,\chi}(1)$.

For $|\Re w|\le1/2$, comparison with $\int_1^X x^w\,dx$ gives
$$
 X^{-1}\sum_{1\le b\le X} b^w=\frac{X^w}{1+w}
       +O((1+|w|)X^{-1/2}).
$$
The integral of $|w|x^{\Re w-1}$ on $[1,X]$ is at most $2|w|\sqrt X$, and the last partial interval costs at most $\sqrt X$. Finite initial indices contribute $O_{H,\chi}(X^{-1})$ after summation over the zeros. Averaging the sampled identity gives
$$
 -D_\chi(e^t)=F_\chi(t)+o_{H,\chi}(1),\qquad
 F_\chi(t)=\sum_{w\in\mathcal Z}d_w e^{wt},\qquad
 \mathcal Z=\{w:m_\chi(w)+m_\chi(\bar w)>0\}.
 \tag{6}
$$
Formula (3) follows by taking the real part and collecting conjugate exponents, using $K(\bar w)=\overline{K(w)}$. Every coefficient in (6) survives, since the real part of $d_w/K(w)$ equals the positive half-sum of the two orders. At a real site $r$ one has $d_r=m_\chi(r)K(r)>0$. The supremum of the real parts in $\mathcal Z$ is $\Theta_\chi$.

## Why one sign detects exceptional zeros

The bound $|F_\chi(t)|\ll_{H,\chi} e^{\Theta_\chi t}$ gives the upper bound in (2) and settles $\Theta_\chi=0$. For $\Theta_\chi>0$, suppose the exponent of the positive part of $F_\chi$ were strictly smaller. Choose $0<\sigma<\Theta_\chi$ above that exponent. For a sufficiently large $M$, $G(t)=Me^{\sigma t}-F_\chi(t)$ is nonnegative on $[0,\infty)$. Its Laplace transform initially agrees on $\Re s>\Theta_\chi$ with
$$
 \frac{M}{s-\sigma}-\sum_{w\in\mathcal Z}\frac{d_w}{s-w}.
 \tag{7}
$$
This sum is locally normally convergent off its discrete poles. At every real pole $r>\sigma$ the residue in (7) is strictly negative, including at an exceptional real zero with arbitrary multiplicity.

Let $a$ be the real convergence abscissa of this nonnegative Laplace integral. If $a>\sigma$, then $a\le\Theta_\chi$ and the transform must be singular at the real point $a$. Indeed, an analytic continuation across $a$ would give, on Taylor expansion at $a+\eta$ with radius greater than $2\eta$, a finite Laplace integral at $a-\eta$ by monotone convergence of the nonnegative Taylor terms. Hence (7) must have a pole at $a$. Its negative residue forces (7) to tend to $-\infty$ as $s\downarrow a$ on the real axis, contradicting the nonnegative integral. Therefore $a\le\sigma$, including the possibility $a=-\infty$. The integral would then be holomorphic in $\Re s>\sigma$, contradicting an actual pole of (7) there. Such a pole exists by the definition of $\Theta_\chi$, whether or not that supremum is attained. This proves the lower bound through (6). For $m\le X<m+1$, $D_\chi(X)=(m/X)D_\chi(m)$, so the integer and continuous exponents coincide. A bounded additive change leaves (2) unchanged.

If every real site has real part strictly below $\Theta_\chi>0$, there are only finitely many real sites and one may choose $\sigma$ above them. Applying the same proof to $-F_\chi$ then gives the positive arithmetic excursion exponent $\Theta_\chi$ as well. If the real site $r=\Theta_\chi>0$ is the only site on its boundary line, (6) yields $D_\chi(X)\sim-d_rX^r$. Indeed every other normalized exponential tends to zero, and $\sum_w|d_w|<\infty$ allows dominated convergence even when their real parts approach $r$. In the presence of ties on the boundary, (2) still gives the asserted negative excursion.

## Recovering the oriented divisor

For $\Re s>\Theta_\chi$, (6) gives
$$
 \int_0^\infty -D_\chi(e^t)e^{-st}\,dt
 =\sum_{w\in\mathcal Z}\frac{d_w}{s-w}+E(s).
 \tag{8}
$$
On $\Re s>1/2$ the integral in (8) is also the arithmetic Dirichlet series $-(1+s)^{-1}\sum_{b\ge1024}D_{\chi,b}b^{-1-s}$, by summing the integrals over $t\ge\log b$. Here $E$ is holomorphic on $\Re s>0$ since the difference in (6) is locally bounded and $o(1)$ at infinity. This proves the claimed meromorphic continuation and residue formula in the open right half-plane. At a site set $u_w=d_w/K(w)$. Then
$$
 m_\chi(w)=\Re u_w+\Im u_w,\qquad m_\chi(\bar w)=\Re u_w-\Im u_w.
$$
The second integer is also $m_{\bar\chi}(w)$. For a self-dual character $u_w=m_\chi(w)$; for a nonreal character its imaginary part records the difference of orders. For example, at $p=2$ the positive-position coefficient $\Re((1+i)\chi(2))$ is $-1$ for the quartic character modulo five with $\chi(2)=i$, and $+1$ for its dual.

Use the positive-real-part residues of (8) to form $F_>(t)=\sum_{\Re w>0}d_w e^{wt}$, absolutely convergent at each fixed $t$. Then for every real $\gamma$,
$$
 d_{i\gamma}=\lim_{T\to\infty}\frac1T\int_0^T
       [-D_\chi(e^t)-F_>(t)]e^{-i\gamma t}\,dt.
 \tag{9}
$$
Each remaining exponential has modulus at most one. Its mean vanishes except at $w=i\gamma$, so absolute summability and (6) justify termwise limits. Formula (9) gives zero when there is no such site, and also works at $\gamma=0$ because (1) removed the square bias and $h(0)>0$. The left half of the centered strip follows from $m_\chi(w)=m_\chi(-\bar w)$. These are uniqueness and asymptotic reconstruction statements. A signed arithmetic lower bound independent of the explicit formula is still needed to deduce GRH.

## Numerical normalization checks

The [reproducible check](check_character_moments.py) uses the seed (4) with box support $[0.1,0.6]$. For the primitive quartic character modulo five and the compact Gamma probe $N=4$, $b=8$, $L=6$, the sum through $p\le735$ is $-0.02234849706889+31.5637693863i$. It agrees to $1.3\times10^{-14}$ with the independently computed untruncated moment from the derivative of $h(z)Q_\chi(1/2+z)$, where $Q_\chi(s)=\sum_{k\ge1}\mu(k)(-L'/L)(ks,\chi^k)$. The computations include the omitted Euler factor at five even for imprimitive powers of $\chi$. Projecting the sample gives $-31.5861178834$ for $\chi$ and $31.5414208892$ for its dual. This finite probe tests the prime normalization outside the asymptotic sampling regime of (1).

For the compact mass-one density $g$ and $R=10^6$, the square rows are $0.500606777$ for the quadratic character modulo five and $0.000565451$ for the quartic character, with respective limits $1/2$ and $0$. A separate nine-site finite exponential model includes a positive real pole, a central pole, an asymmetric pair, and a missing dual site. Fitting its real samples recovers the oriented orders within $4.2\times10^{-40}$. The model tests the residue algebra in (3).
