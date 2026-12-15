# The size lost on taking absolute values in the primorial theta completion

Let $Q=\prod_{p\le Y}p$, $A_Y=\sqrt Y/\log Y$ and $k=(\partial+1/2)k_0$ for a fixed nonzero $k_0\in C_c^\infty(\mathbb R)$. Translate the test by any real $y$. Write $h_Q$ for the limiting coprime theta convolution kernel, with bilateral transform
$$
 \widehat h_Q(z)=e^{yz}K(z)\zeta(1/2+z)\prod_{p\le Y}(1-p^{-1/2-z}).
$$
Then, uniformly in $y$,
$$
 \log\|C_{h_Q}\|_{L^2\to L^2}\sim 2A_Y,
 \qquad
 \log\|h_Q\|_{L^1(dt)}\sim 2A_Y.
$$
Thus even an optimally sharp bound on the unsigned spatial mass grows exponentially in $\sqrt Y/\log Y$. Control of the signed complementary-prime sum in [the local comparison](SignedComparison.md) needs cancellation that this mass discards.

**Proof.** Finite Möbius inversion gives $h_Q=\sum_{d\mid Q}\mu(d)d^{-1/2}\tau_{\log d}h_1$ where $h_1$ includes the translation. The polar cancellation makes $h_1$ integrable, by the theta-column argument in the [sharp completion](https://github.com/phi9t/riemann-masullo/blob/a2728a3b46e826b00230f58ef8dcd841202ff9f2/research/sharp-gated-dilations/SharpSpatialCompletion.tex). Therefore
$$
 \|C_{h_Q}\|_{2\to2}\le\|h_Q\|_1\le\|h_1\|_1\prod_{p\le Y}(1+p^{-1/2}).
$$
The prime number theorem and partial summation give $\sum_{p\le Y}p^{-1/2}\sim 2A_Y$. The error in replacing the logarithm of the product by this sum is $O(\sum_{p\le Y}p^{-1})=O(\log Y)=o(A_Y)$.

For the reverse bound evaluate the continuous multiplier at $z=i\pi/\log Y$. Uniformly for $p\ge2$, $\log|1-p^{-1/2-z}|=-p^{-1/2}\cos(\pi\log p/\log Y)+O(p^{-1})$. For every fixed $0<r<1$ the cosine is $-1+o_r(1)$ uniformly on $rY\le p\le Y$. Below $rY$, the absolute contribution is at most $(2\sqrt r+o_r(1))A_Y$. Applying the preceding prime asymptotic on the two ranges, then sending $r$ to zero, shows that the logarithm of the Euler product at this frequency is $(2+o(1))A_Y$.

$K(z)\zeta(1/2+z)$ is analytic near zero and has a finite vanishing order there, since it is not identically zero. At $i\pi/\log Y$ the logarithm of its modulus is $O(1+\log\log Y)$, which is $o(A_Y)$. Translation has modulus one at this point. By Plancherel and continuity, the operator norm is at least this multiplier modulus, proving both asymptotics.

The argument concerns the norm on the flat space before applying the spatial cutoffs or projecting onto zero rows. It is compatible with the small projected wide norm of the finite corrected operator. It supplies no lower bound on the signed prime sum itself.
