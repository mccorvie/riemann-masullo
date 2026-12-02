# Excursions in prescribed windows around arbitrary scales

Suppose $w_*=a+i\gamma$ is a centered zeta zero with $a>0$, of multiplicity $m$. Let $P$ be a translated compact prime detector and $A$ its economical diagonal average from the [diagonal theorem](https://github.com/phi9t/riemann-masullo/blob/5fbc9db7849ae98a8d3f9375857cb226cdfc50ff/research/prime-moments/DiagonalMoments.md). For every sufficiently large $X$, put $T=\log X$, $L=\tfrac12\log(1+T)$. There exist integers
$$
 \lfloor Xe^{-L}\rfloor\le n_+,n_-\le \lfloor Xe^{L}\rfloor,
 \qquad A(n_+)\ge c_A n_+^a,\quad A(n_-)\le-c_A n_-^a.             \tag{1}
$$
There are real $t_\pm\in[T-L,T+L]$ with $\pm P(t_\pm)\ge c_P e^{a t_\pm}$. Each observation uses the original test. The zero need not be rightmost or simple. The constants and the starting scale may depend on the chosen zero and detector.

With the faster-decaying test and the finite Gauss rules of [SparseObservation.md](SparseObservation.md), each sufficiently large $T$ also has integers $n$ of each sign with
$$
 \lfloor T-L\rfloor\le n<\lceil T+L\rceil,\qquad
 D_n^\pm\ge c\,e^{a n}.                                             \tag{2}
$$
The two signs may use different blocks. The integer inequalities in (2) apply to the block labels. All Gauss nodes used lie in the outward-rounded interval $[\lfloor T-L\rfloor,\lceil T+L\rceil]$, which can extend by less than one at either end. In particular, if the prime-row support is $(A,B)$, the largest prime that any of these samples can use is below $\exp(\lceil T+L\rceil+B)$. If the observing budget must contain all these complete blocks, a log-window of half-width $L+1$ about $T$ suffices. Consequently one may preassign **any** centers $T_k\to\infty$. It suffices for rational RH to prove $D_n^-\ll_\epsilon e^{\epsilon n}$ for all blocks in these windows and all sufficiently large $k$, for each $\epsilon>0$. This asks only for finitely many signed prime observations per window and allows unbounded gaps between windows. The independent estimate itself remains open.

## Two convolution identities

Write $D(t)=P(t)$ or $A(e^t)$. For $t\ge2$, $D(t)=-F(t)+O(1)$, where $F(t)=\sum_w d_we^{wt}$, $\sum_w|d_w|<\infty$, $d_{w_*}\ne0$ and $F$ is real on $\mathbb R$. This exponential series defines $F$ on the entire **real** axis and satisfies $|F(t)|\le S e^{|t|/2}$ there for $S=\sum|d_w|$. For (2) use the tail bound of (3) of the sparse observation note.

Put $\Xi(z)=\xi(1/2+z)$. Its even bilateral Laplace kernel is
$$
 K(v)=e^{v/2}\sum_{n\ge1}(4q_n^2-6q_n)e^{-q_n},\quad q_n=\pi n^2e^{2v},
 \qquad \Xi(z)=\int_{\mathbb R} e^{zv}K(v)\,dv .
$$
Indeed $q\mapsto(4q^2-6q)e^{-q}$ arises by applying $\partial_v^2+\partial_v$ to $e^{-\pi n^2 e^{2v}}$. Integration by parts for $\Re(1/2+z)>1$ gives the factor $s(s-1)$ in $\xi(s)$, and theta reflection gives the even extension. Thus $K>0$. For $v\ge0$, its first summand bounds $K$ below by $2\pi^2 e^{9v/2-\pi e^{2v}}$ and all summands bound it above by $8\pi^2 e^{9v/2-\pi e^{2v}}$. In particular $K(v+r)\le 4e^{-3r/2}K(v)$ for $r,v\ge0$, since $2\pi-9/2>3/2$. The theta series extends holomorphically to $|\Im v|<\pi/4$, and on every smaller closed strip its absolute value is uniformly bounded with double-exponential decay at both real ends by reflection. [Classical xi Fourier representation, Rodgers and Tao, §1](https://arxiv.org/abs/1801.05914)

Define
$$
 G(v)=\int_0^\infty \frac{r^{m-1}}{(m-1)!} e^{w_*r}K(v+r)\,dr .
$$
Multiplying out $(u-v)^{m-1}$ after setting $u=v+r$ shows that the integral over the full $r$-line is zero, since $\Xi^{(j)}(w_*)=0$ for $0\le j<m$. For $v<0$ we can therefore use the negative integral over $r<0$. On $v\ge0$ use $r\ge0$ and the ratio bound for $K$. On $v<0$ use reflection and the same ratio bound on the other half-line. Since $a<1/2$, these estimates give $|G(v)|\le4K(v)$ on the real axis. Fubini for $\Re z>a$, followed by continuation, gives
$$
 \widehat G(z)=\frac{\Xi(z)}{(z-w_*)^m}.
$$
The value at $w_*$ is nonzero. All other centered nontrivial zeros are zeros of $\widehat G$.

Set $f(t)=-e^{-at}F(t)$, $K_a(v)=e^{av}K(v)$ and $G_a(v)=e^{av}G(v)$. Termwise integration gives
$$
 \int_{\mathbb R} f(T+v)K_a(v)\,dv=0,\qquad
 \left|\int_{\mathbb R} f(T+v)G_a(v)\,dv\right|
 =Z:=|d_{w_*}\Xi^{(m)}(w_*)|/m!>0.
$$
The double-exponential kernel bounds justify absolute interchange. Since $|G_a|\le4K_a$, the positive and negative parts of $f(T+v)$ have equal $K_a$-integrals, each at least $Z/8$. The integral of $K_a|f(T+v)|$ over $|v|>L$ is
$$
 \ll S\exp[(1/2-a)T-(\pi/2)e^{2L}]=o(1).
$$
This follows from $e^{-aT}|F(T+v)|K(v)\le S e^{(1/2-a)T}e^{|v|/2}K(v)$ and the upper bound on $K$. Hence inside $|v|\le L$ the normalized signal takes both signs with magnitude bounded below, since $\int K_a=\Xi(a)<\infty$. On this window $e^{-at}(D(t)+F(t))=o(1)$ uniformly. For $A$ one can round $e^t$ down, using $A(x)=\lfloor x\rfloor A(\lfloor x\rfloor)/x$. This proves (1).

## Preserving the two identities on finitely many nodes

Take the union of complete unit cells from $N_0=\lfloor T-L\rfloor$ through $N_1-1=\lceil T+L\rceil-1$. Their union is $[N_0,N_1]$, which contains $[T-L,T+L]$ and is contained in $[T-L-1,T+L+1]$. Hence the omitted tails are bounded by the previous $o(1)$ estimate on $|v|>L$. The bound $|n-T|\le L+1$ across the retained cells absorbs the extra unit into the constants below. In each cell $[n,n+1]$ replace the integrals of $f(t)J(t-T)$ by Gauss quadrature for $J=K_a,G_a$. The total error tends to zero.

Here are uniform estimates for this replacement. Take a fixed closed Bernstein ellipse around $[0,1]$, with parameter $r>1$ and imaginary semiaxis $b_0<\pi/4$. For $x$ on the ellipse and $N_0\le n<N_1$, both kernels $J(n+x-T)$ are holomorphic on and inside the ellipse and bounded by $\exp(O(1+L))(1+L)^m$. For $G$, use its positive half-line representation on this strip. Integrating $r'^{m-1}e^{ar'}$ up to $2L+O(1)$ costs at most the stated exponential and polynomial; beyond that split use the double-exponential decay of $K(n+x-T+r')$. The same bounds justify holomorphy under the integral.

For modes $|\Im w|\le\delta m_n$, bound $e^{(w-a)x}J(n+x-T)$ on the ellipse by this bound times $C\exp(b_0\delta m_n)$. A holomorphic function bounded by $M$ on this ellipse has a polynomial approximant of degree $2m_n-1$ with error $O_r(Mr^{-2m_n})$. Indeed its pullback to the circle under the scaled Joukowski map has Laurent coefficients bounded by $Mr^{-|j|}$, and its symmetric truncated Laurent series is a polynomial in $x$. Choose $\delta>0$ with $b_0\delta<\log r$. Positivity and polynomial exactness of the Gauss rule bound the quadrature error by twice the uniform approximation error. Restore the factor $e^{(w-a)n}$ and sum using $\sum|d_w|<\infty$. The error from these modes is $O(\exp[O(L)+(1/2-a)n-cm_n](1+L)^m)$ per cell. On the remaining modes bound directly on the real cell and use the coefficient tail:
$$
 \ll \exp[O(L)+(1/2-a)n-c' m_n/(\log m_n)^{1+\eta}](1+L)^m.
$$
Since $n\sim T$ throughout $O(1+L)$ cells and $m_n/(\log m_n)^{1+\eta}\gg n(\log n)^\eta$, the summed errors tend to zero. The two signed quadratures therefore have values $o(1)$ and a complex number of modulus $Z+o(1)$, respectively. This uses quadrature only on the signed modes.

On the nodes $K_a$ is positive and $|G_a|\le4K_a$, so the discrete $K_a$-weighted sums of $f_+$ and $f_-$ on this union are each at least $Z/8-o(1)$. One has $\sum_{n\in\mathbb Z}\sup_{t\in[n,n+1]}K_a(t-T)\le C_a$ uniformly in $T$, by the double-exponential tails. Hence for each sign some cell has $\sum_j q_{nj}f(n+x_{nj})_\pm\ge c'>0$. Replacing $f(t)$ by $e^{-at}P(t)$ changes this sum by $o(1)$. Removing the normalization gives (2). Under RH all $D_n^\pm$ are bounded. Conversely an off-axis zero supplies a positive $a$ by symmetry and contradicts the proposed estimate along the prescribed windows, for example with $\epsilon=a/2$.

The [finite numerical check](check_xi_kernel.py) compares the bilateral kernel transform to $\xi$ directly, verifies both integral orientations at the first critical-line zero, and checks the divided transform. The [Lean file](SignedMass.lean) proves the finite two-sign mass inequality and the block-envelope inequality used after quadrature. The analytic kernel identities and limits above are written proofs.
