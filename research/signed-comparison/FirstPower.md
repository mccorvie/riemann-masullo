# The reflected first-power sum of the sharp completion

There is a large, explicitly signed contribution inside the retained finite-place distribution in (10) of the [signed trace comparison](SignedComparison.md). Its size rules out estimating the individual first-power contribution by a small Abel error. The theorem computes this one part unconditionally. Higher prime powers and primes above the sieve bound can still cancel it in the combined trace.

Let $g\in C_c^\infty((a,b))$ for fixed $0<a<b$, put $k=g''-g/4$ and $k_y(t)=k(t-y)$. Write $S_Y=\{p:p\le Y\}$, $Q=\prod_{p\le Y}p$ and
$$
 h_Q(t)=\sum_{(n,Q)=1}n^{-1/2}k_y(t+\log n),\qquad
 C_1(Y,y)=\sum_{p\le Y}\frac{\log p}{\sqrt p}\,h_Q(-\log p).
$$
Here $p$ always denotes a prime. Fix $0<\eta<1$. Uniformly for $0\le y\le(1-\eta)\log Y-b$ and sufficiently large $Y$,
$$
 \boxed{\quad C_1(Y,y)=-Y e^{y/2}\int_a^b\frac{e^{x/2}g(x)}{(\log Y+y+x)^2}dx
             +O_{g,\eta}\big(Y e^{y/2}e^{-c_\eta\sqrt{\log Y}}\big).\quad}       \tag{1}
$$
In particular for a fixed nonnegative nonzero $g$, the sum is negative for large $Y$ and is asymptotic to $-Y e^{y/2}H_g(1/2)/(\log Y+y)^2$ uniformly on the indicated range. A narrow nonnegative smooth bump also has $H_g(w)\ne0$ at any one prescribed nontrivial spectral site $w$. For a fixed nonreal site this follows by restricting the support to an interval where the argument of $e^{wx}$ varies by less than $\pi/2$.

**Proof.** A term of $h_Q(-\log p)$ has $n\in(p e^{y+a},p e^{y+b})$. Its upper endpoint is less than $Y^2$. The sieve and the lower support bound therefore force $n$ to be a prime $q>Y$. Thus $C_1$ is exactly
$$
 \sum_{Y<q\le Y e^{y+b}}q^{-1/2}
   \sum_{p\le Y}(\log p)p^{-1/2}k\big(\log(q/p)-y\big),                         \tag{2}
$$
where both sums run over primes. No independence assumption about prime pairs is used. Let $L=\log Y$. For fixed $q$ write $X=q e^{-y}$. The inner summand without $\log p$ extends to a smooth function of $u$ supported on $X e^{-b}<u<X e^{-a}$ with absolute supremum $O_g(X^{-1/2})$ and derivative $O_g(X^{-3/2})$. Throughout the effective support $u\ge Y e^{-y-b}\ge Y^\eta$. The classical prime number theorem with de la Vallée Poussin error gives $|\vartheta(u)-u|\ll u\exp(-c\sqrt{\log u})$ and hence, by integration by parts up to $Y$, an error $O_{g,\eta}(X^{1/2}e^{-c_\eta\sqrt L})$ in replacing the inner prime sum by its $du$ integral. The same estimate includes the sharp upper endpoint $Y$. Summing against $q^{-1/2}$ and using at most $Y e^{y+b}$ possible $q$ gives a total error $O_{g,\eta}(Y e^{y/2}e^{-c_\eta\sqrt L})$. [Classical remainder for both Chebyshev functions, Appendix A](https://dms.umontreal.ca/~koukoulo/documents/publications/coupling.pdf#page=32)

Changing variables $v=\log(q/u)-y$ in the integral leaves, after the outer weight $q^{-1/2}$, the expression $e^{-y/2}J(\log(q/Y)-y)$, where
$$
 J(x)=\int_x^\infty e^{-v/2}k(v)dv=-e^{-x/2}\big(g'(x)+g(x)/2\big).
$$
Thus $J$ has support in $(a,b)$. The surviving outer range lies in $Y e^{y+a}\le q\le Y e^{y+b}$, strictly above $Y$. A second partial summation, using $d\pi(q)=dq/\log q$ with the prime number theorem remainder on this interval, gives an error $O_g(Y e^{y/2}e^{-c\sqrt L})$. To see the uniformity, the sup norm of the new weight is $O_g(e^{-y/2})$ and its derivative is $O_g(e^{-y/2}/q)$ on this interval of fixed log length. We obtain
$$
 C_1(Y,y)=Y e^{y/2}\int_a^b\frac{e^x J(x)}{L+y+x}dx
             +O_{g,\eta}(Y e^{y/2}e^{-c_\eta\sqrt L}).
$$
Since $e^xJ(x)=-(e^{x/2}g(x))'$, one last integration by parts proves (1), including its minus sign. The asymptotic follows by replacing the fixed $x$ in its denominator at relative cost $O_g(1/(L+y))$.

By (11) in the companion note, the archimedean and continuum discrepancy is $O_g(e^{5y/2}Y^{-2})$. For example $Y=e^{2y}$ is admissible at every fixed $\eta<1/2$ for large $y$ and gives an archimedean discrepancy $O_g(e^{-3y/2})$. In the same normalization (1) has magnitude asymptotic to $e^{5y/2}H_g(1/2)/(9y^2)$. The [full-tail theorem](BuchstabTail.md) evaluates the combined remainder in (10) by summing the higher powers with Buchstab’s function. [Direct numerical check of the prime-pair sum](check_first_power.py)

For a finite numerical check, take $g(x)=\exp(1-1/(1-v^2))$ on $|v|<1$, zero elsewhere, where $v=x-1.25$, and $y=0.2$. Direct enumeration in (2) gives $C_1=-328.56990396$ at $Y=16{,}000$ and $C_1=-824.81303202$ at $Y=50{,}000$. The respective negative integrals in (1) are $-324.87257653$ and $-835.95758688$. At $Y=47$ and $y=0.23$, summing the original coprime theta entries and independently summing the prime pairs agreed to $5.8\times10^{-14}$. Integrating the twice-smoothed prime density and the signed main term in (1) agreed to $7.2\times10^{-15}$. The proof supplies the asymptotic error.
