# Excesses and deficits in ordinary prime intervals of prescribed length

Put $\vartheta(x)=\sum_{p\le x}\log p$. Suppose $\rho_*=1/2+a+i\gamma$ is a nontrivial rational zeta zero with $a,\gamma>0$. Fix $0<\delta<1$. There are $C>1,c>0,X_0$ depending on $\rho_*,\delta$ such that, for every real $X\ge X_0$ and **every** integer $1\le H\le X^{1-\delta}$, there are integers $n_+,n_-\in[\lfloor X\rfloor,\lfloor CX\rfloor]$ with
$$
 \begin{aligned}
 \vartheta(n_++H)-\vartheta(n_+)-H &\ge cH X^{a-1/2},\\
 \vartheta(n_-+H)-\vartheta(n_-)-H &\le-cH X^{a-1/2}.
 \end{aligned}                                                        \tag{1}
$$
The same $H$ is used for both observations, and the constants are uniform in $H$. In particular one may prescribe $H=\lfloor X^\kappa\rfloor$ at each starting scale, for any fixed $0<\kappa<1$. The magnitude in (1) grows when $\kappa>1/2-a$. The conclusion concerns the literal first-prime counts with their standard logarithmic weights.

There is a second uniform statement for intervals of given relative length. With constants depending only on $\rho_*$, for every sufficiently large $X$ and every $0<\lambda\le1$, there are real $y_+,y_-\in[X,CX]$ with
$$
 \pm\left[\vartheta(e^\lambda y_\pm)-\vartheta(y_\pm)-
                 (e^\lambda-1)y_\pm\right]\ge c\lambda X^{1/2+a}.   \tag{2}
$$
In particular $\lambda$ may approach zero at an arbitrary rate. The endpoints in (2) are real. The integer-endpoint conclusion (1) covers the stated additive lengths. The proof uses a positive compact filter from [CompactZeroFilter.md](CompactZeroFilter.md).

## Additive lengths

Let $w=\rho-1/2$ and choose a positive integer $J$ with $J\delta>1/2-a$. Form the sites $w-j$ for every $w$ with $\Re w\ge a$, $\Im w>0$, and $0\le j<J$, omitting only $w_*$ at $j=0$. This set excludes $w_*$, since $\Re(w-j)<0$ for $j\ge1$. Its sum of reciprocal positive ordinates is finite by the density estimate, even after the $J$ shifts. Use the cited filter construction to get a nonnegative $g\in C_c^\infty(\mathbb R)$, of integral one, supported on $[0,S]$, with $\widehat g(w_*)\ne0$ and zero transform at the specified sites and their conjugates.

Set $t=\log x$, $q=H/x$ and define
$$
 D_H(t)=\frac{e^{t/2}}H\left[\vartheta(e^t+H)-\vartheta(e^t)-H\right],
 \quad k(v)=v^{-1/2}g(\log v),\quad
 k_q(v)=\frac1q\int_0^q k(v-r)\,dr .
$$
The smooth function $k$ is extended by zero for $v\le0$. For $0<q\le1$, $k_q$ has support in $[1,e^S+1]$, and all its fixed derivative norms are bounded independently of $q$. Fubini with $y=xe^u$ gives the exact arithmetic identity
$$
 \int g(u)D_H(t+u)\,du =
 x^{-1/2}\int_0^\infty k_q(v/x)\,[d\vartheta(v)-dv].                 \tag{3}
$$
For example, the contribution of an atom at $v$ on the left integrates $y^{-1/2}g(\log(y/x))/H$ over $v-H\le y<v$, giving $x^{-1/2}k_q(v/x)$. Lebesgue measure gives the continuum term by the same calculation.

Let $M_q(s)=\int k_q(v)v^{s-1}dv$. The smooth explicit formula, with multiplicities $m_\rho$, yields uniformly in $0<q\le1$,
$$
 \int g(u)D_H(t+u)du=-\sum_\rho m_\rho x^{w}M_q(\rho)+O_g(1).        \tag{4}
$$
Indeed replacing $d\vartheta$ by the von Mangoldt measure costs $O_g(1)$ after division by $\sqrt x$. Squares have mass $O_g(\sqrt x)$ by Chebyshev, and powers of exponent at least three have mass $O_g(x^{1/3}\log x)$. The trivial zeros contribute $O_g(x^{-5/2})$ after normalization because the tests are uniformly bounded and supported in $[1,e^S+1]$. The compact smooth tests give absolute summability of the nontrivial zero terms by Mellin integration by parts. [Green, *Prime Numbers*, Theorem 7.1](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf#page=44)

On $0\le\Re s\le1$, for each $N\ge0$,
$$
 M_q(s)=\sum_{j=0}^{J-1}\frac{q^j}{j+1}\binom{s-1}{j}\,
                   \widehat g(s-1/2-j)
          + O_{g,J,N}\!\big(q^J(1+|\Im s|)^{-N}\big).                 \tag{5}
$$
Taylor's integral remainder for $k(v-r)$ and each fixed derivative gives
$k_q(v)=\sum_{j<J}(-q)^jk^{(j)}(v)/(j+1)!+R_q(v)$, with $\|R_q\|_{C^m}\ll_{g,J,m}q^J$ and fixed compact support for every $m$. Repeated integration by parts after $v=e^u$ gives the rapidly decreasing Mellin bound for $R_q$. Integration by parts $j$ times for $k^{(j)}$ gives (5), including the sign.

For $H\le x^{1-\delta}$, the total remainder of (5) in (4) is $O(\sqrt x\,q^J)=o(x^a)$, using $N>2$ and the classical $O(U\log(2U))$ zero count. All terms with $\Re w\ge a$ vanish apart from the selected conjugate pair at $j=0$. Every term with $\Re w<a$, divided by $x^a$, tends to zero uniformly for $0<q\le1$. An absolutely summable dominating sequence follows from compact smoothness of $g$, even after the polynomial factor $\binom{\rho-1}{j}$. Consequently
$$
 e^{-at}\int g(u)D_H(t+u)du
  =-2m_{\rho_*}\Re\!\left(\widehat g(w_*)e^{i\gamma t}\right)+o(1),  \tag{6}
$$
uniformly for $0<H\le x^{1-\delta}$. The phase in the main term is the same for all $H$.

Given $X$ and $H\le X^{1-\delta}$, choose the log center $t\in[\log X,\log X+2\pi/\gamma]$ at a separate extremum for each sign. Since $g$ is a probability density supported in $[0,S]$, (6) forces a raw value of the indicated sign with magnitude $\gg X^a$ at some $\log y\in[t,t+S]$. For $C=\exp(S+2\pi/\gamma)$ this gives $\pm[\vartheta(y+H)-\vartheta(y)-H]\gg H X^{a-1/2}$. For integral $H$ the difference of the two prime counts is identical after rounding $y$ down to an integer. This proves (1). Positivity and $\|g\|_\infty<\infty$ also give a uniform positive lower bound for each $\int_{\log X}^{\log(CX)}e^{-as}D_H(s)_\pm ds$.

There are many distinct integer starts in (1). With a possibly smaller $c$, the number of deficit witnesses in the indicated range is $\gg X^{1/2+a}$, and the number of surplus witnesses is $\gg X^{1/2+a}/\log(2X)$, uniformly in $H$. Indeed the integral lower bounds give
$$
 \int_X^{CX} [\vartheta(y+H)-\vartheta(y)-H]_\pm\,dy
       \gg H X^{1/2+a}.
$$
Starts with signed excess below $cH X^{a-1/2}$ contribute at most $(C-1)cH X^{1/2+a}$ to the corresponding integral. Each unit interval of starting points contributes at most $H$ to the deficit and at most $H\log((C+1)X)$ to the surplus, since it has a fixed integer start after rounding and contains at most $H$ integers in its prime interval. These bounds give the stated counts.

## Relative lengths

For (2) take the same filter with $J=1$ and let
$$
 B_\lambda(t)=\frac{e^{-t/2}}\lambda
  [\vartheta(e^{t+\lambda})-\vartheta(e^t)-(e^\lambda-1)e^t].
$$
The analogue of (3) has the physical weight
$$
 h_\lambda(v)=v^{-1/2}\frac1\lambda\int_0^\lambda
                 e^{r/2}g(\log v-r)\,dr .
$$
This follows by averaging the possible logarithmic starting points $u$ in $[\log v-\lambda,\log v]$. The weights have uniform smooth norms and support in $[1,e^{S+1}]$. Their Mellin transform is
$$
 M h_\lambda(s)=\widehat g(s-1/2)\,b_\lambda(s),\qquad
 b_\lambda(s)=\int_0^1 e^{\lambda s r}dr.
$$
Thus $|b_\lambda(s)|\le e$ on $0\le\Re s\le1$, $0\le\lambda\le1$. Also $b_0(\rho_*)=1$ and for $\lambda>0$ its numerator $e^{\lambda\rho_*}-1$ is nonzero since $\Re\rho_*>0$. Continuity on $[0,1]$ gives $\min|b_\lambda(\rho_*)|>0$. Applying (4) with $h_\lambda$ and dominated convergence to the strictly left sites now gives
$$
 e^{-at}\int g(u)B_\lambda(t+u)du=
 -2m_{\rho_*}\Re\!\left(\widehat g(w_*)b_\lambda(\rho_*)e^{i\gamma t}\right)+o(1)
$$
uniformly in $0<\lambda\le1$. The two extremal phases may depend on $\lambda$ and both occur within one fixed period. The transfer through the positive density gives (2).

## A one-sided criterion with fixed positive weights

Averaging each observed short interval before taking its negative part makes the upper implication under RH available. Fix once and for all a smooth compact nonnegative probability density $b$ supported in $[0,d]$ with $\widehat b(w)\ne0$ for $0<\Re w<1/2$. For example, take the density of $\sum_{j\ge1}U_j$ for independent $U_j$ uniform on $[0,d2^{-j}]$. Its transform is a normally convergent product of interval transforms, nonzero off the imaginary axis. Using any fixed finite number of factors bounds the Fourier transform by the corresponding inverse power of frequency, hence the density is smooth. Define
$$
 U_H(t)=\int b(u)D_H(t+u)du .
$$
By (3) this is a finite sum over ordinary primes with nonnegative weights and an explicitly subtracted continuum term. For any preassigned $T_k\to\infty$, $L_k\to\infty$ and integers $1\le H_k\le e^{(1-\delta)T_k}$, rational RH is equivalent to
$$
 \int_{T_k}^{T_k+L_k} e^{-\epsilon t}U_{H_k}(t)_-\,dt=O_\epsilon(1)
 \quad\text{for every }\epsilon>0.                                    \tag{7}
$$
Under RH use (3) and (4) for the fixed $b$. The rapid decrease of $M_q(1/2+i\gamma)$ is uniform for $q\le1$, so $|U_H(t)|=O_b(1)$ for $0<H\le e^t$. Conversely, repeat (6) after convolution with the fixed $b$. The density $g*b$ has all required zeros and its surviving value is $\widehat g(w_*)\widehat b(w_*)\ne0$. This gives an integral lower bound on $e^{-at}U_{H_k}(t)_-$ over a fixed initial length of each chosen window, exactly as after (6) using $g$ as the nonnegative outer kernel. Choosing $0<\epsilon<a$ contradicts (7). The length $H_k$ is held fixed across its own window. The lower estimate (7) for ordinary primes is open. The conditional inequalities (1) and (2) give consequences for the raw short counts.

The [finite check](check_compact_prime_intervals.py) compares the arithmetic integrals in both orders on actual ordinary primes, including one-integer windows. It also checks the resonant filter on a prescribed finite spectrum and the cubic order of the Mellin remainder after three terms.
