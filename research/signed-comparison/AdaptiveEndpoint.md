# The full prime tail on every growing admissible sieve path

Fix $0<a<b$, $g\in C_c^\infty((a,b))$ and $k=g''-g/4$. Assume $H_g(1/2)=\int e^{v/2}g(v)dv\ne0$. Let $y\to\infty$, set $\ell=\log Y$ and allow any real sieve bound $Y$ satisfying $y+b+1\le\ell$. No limiting value of $y/\ell$ is required. Let $\mathcal E_Y(y)$ be the entire omitted-prime distribution in the [signed comparison](SignedComparison.md), and let $B(x)=\sum_{m\ge1}\omega'(m+x)$ for $0<x<1$.

Then, uniformly over all such $Y$ as $y\to\infty$,
$$
 \boxed{\displaystyle
 \frac{\ell^2}{Ye^{y/2}}\mathcal E_Y(y)
   =-H_g(1/2) B(y/\ell)+o_g(1).}                                    \tag{1}
$$
The continuous extension of $B$ to $[0,1]$ uses $B(0+)$ at zero and $B(1-)$ at one. Both are strictly negative, and the absolute value of $B$ is bounded below throughout the closed interval. Consequently for all sufficiently large $y$ and every admissible $Y$,
$$
 |\mathcal E_Y(y)|\ge c_g\frac{Y e^{y/2}}{(\log Y)^2}
                  \ge c'_g\frac{e^{3y/2}}{(1+y)^2}.                 \tag{2}
$$
For real $g$ with $H_g(1/2)>0$ the tail is eventually positive on every such path. The growing bound thus remains even when the prime cutoff is chosen as a function of the translation. The theorem concerns the auxiliary sharp completion, in the case of a nonzero upper moment of its compact primitive. Both polar moments of the original detector $k_y$ vanish.

## Cancellation of the sieve jump

Put $F(v)=e^{v/2}(g'(v)-g(v)/2)$ as in the [smooth sifted-sum estimate](BuchstabTail.md). The jump term in the retained negative samples is exactly
$$
 -\frac{e^{y/2}}{\ell}\sum_{n\ge1}\Lambda(n)F(\log(X/n)),\qquad X=Y e^{-y}.
$$
Indeed the support requires $n\in(Xe^{-b},Xe^{-a})$, so every prime base of a nonzero term is at most $Y$. All powers are included. The continuous main term is zero because
$$
 \int_0^\infty F(\log(X/u))du=X\int e^{-v}F(v)dv
   =X\int (e^{-v/2}g(v))'dv=0.
$$
Partial summation of the classical bound $\psi(u)=u+O(u e^{-c\sqrt{\log u}})$ on this fixed log-length interval gives $|\sum_n\Lambda(n)F(\log(X/n))|\le C_g X e^{-c'\sqrt{\log X}}$. To see the uniformity, the weight and its derivative are $O_g(1)$ and $O_g(X^{-1})$ on $u\asymp_g X$. The bounded range of $X\ge e^{b+1}$ is absorbed in $C_g$. After the normalization in (1), the jump is bounded by $C_g\ell\exp(-y-c'\sqrt{\ell-y})$. For $y\le\ell/2$, this is $O_g(\ell e^{-c'\sqrt{\ell/2}})$, and for $y>\ell/2$ it is $O_g(\ell e^{-\ell/2})$. [Prime number theorem remainder, Appendix A](https://jep.centre-mersenne.org/item/10.5802/jep.317.pdf#page=36)

The atom of the rough-number measure is absent since $y+m\log p>0$ and $F$ is supported in $(a,b)$. The error $O_g(\ell^{-3}e^{-(y+m\log p)/\ell})$ from (2) of the [Buchstab calculation](BuchstabTail.md) sums to $O_g(1/\ell)$ after normalization, uniformly in $y$. The positive samples contribute $O_g(e^{y/2})$ before normalization. Likewise, the nonpolar real-place term has size $O_g(e^{-y/2}+e^{5y/2}Y^{-2})$ by (11) of the [signed comparison](SignedComparison.md). All these normalized errors vanish uniformly under the given support margin.

## Which side of each derivative is sampled

It remains to evaluate the regular derivative sum. Take any sequence of admissible pairs with $y\to\infty$ and pass to a subsequence with $y/\ell\to\lambda\in[0,1]$. Fix $0<d<1$ and a positive integer $m$. On $dY\le p\le Y$ and $v\in\operatorname{supp}F$, the derivative argument is
$$
 u=m+\frac{y+v+m\log(p/Y)}{\ell}.
$$
If $0<\lambda<1$, it converges uniformly on these sets to the smooth point $m+\lambda$. If $\lambda=0$, the numerator is at least $y+a+m\log d$, eventually strictly positive. Hence $u$ approaches $m$ from the right, and the limiting derivative is $\omega'(m+)$. If $\lambda=1$, the support margin gives $u-(m+1)\le-1/\ell$ for every $p\le Y$. For the fixed $m$ under consideration it thus approaches $m+1$ from the left, giving $\omega'((m+1)-)$.

For $p>\sqrt Y$ the derivative is bounded by a common $O_g(e^{-m/2})$ by the factorial interval bounds for $\omega'$. For $p\le\sqrt Y$ the sum of the bounds $O_g(e^{-m\log p/\ell})$, weighted by $\log p$, costs $O_g(\ell\pi(\sqrt Y))=o(Y)$. The portion $\sqrt Y<p<dY$ costs $O_g(dY)$. Dominated convergence in $m,v$, the prime number theorem on $[dY,Y]$ and then $d\downarrow0$ give the extended coefficient $B(\lambda)$ for the regular derivative. Its factor is $-\int F=H_g(1/2)$ in the retained sum. The all-zero formula in [the local comparison](SignedComparison.md) gives the opposite sign in $\mathcal E_Y$. Since every sequence admits the foregoing subsequence and $B$ has both finite one-sided limits, this proves the uniform assertion (1).

The elementary sign bounds in the [Buchstab coefficient calculation](BuchstabTail.md) are bounded strictly below zero independently of $0<x<1$, and therefore persist at both endpoints. As a check on the one-sided conventions, $B(0+)-B(1-)=-1/2$. The $m=1$ derivative starts at $-1$, the jump of $\omega'$ at $2$ is $1/2$, and $\omega'$ is continuous at every later integer. Finally, $e^\ell/\ell^2$ increases for $\ell>2$, so $\ell\ge y+b+1$ gives the second inequality in (2). The comparison (1) also gives the opposite normalized sign for the local flat polar-free trace on its admissible physical aperture path. The endpoint argument here treats $r=0$. The [higher-moment theorem](BuchstabTail.md) covers each fixed positive order on compact interior ranges of $y/\ell$.
