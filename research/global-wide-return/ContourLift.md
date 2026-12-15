# Lifting smoothed zeta jets to the wide strip

Work in the rational principal radial component. Write $H_\alpha=L^2(\mathbb R,e^{2\alpha|t|}\langle t\rangle^s\,dt)$, $H=H_{1/2}$, $s\ge3$, and $\langle t\rangle=(1+t^2)^{1/2}$. Write $\widehat f(z)=\int e^{zt}f(t)\,dt$. Let $P$ be the orthogonal projection in $H$ onto the orthogonal complement of the closed global theta image. For a fixed $\phi\in C_c^\infty(\mathbb R)$ put $C_\phi f=\phi*f$ and $\Phi=\widehat\phi$. Then $P C_\phi$ is the native lift of the spectral quotient convolution. With arbitrary Haar mass $V$ on the compact norm-one group, the radial test $V^{-1}\phi(\log |g|)$ gives this normalization. The exponential Sobolev density and bilinear pairing in this chart are precisely the upstream ones. [Density](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch09_HardySobolev/Sec2.lean#L3066-L3071) · [Pairing](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec2.lean#L413-L416) · [Native quotient lift](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec4a.lean#L1123-L1145)

Use centered coordinates $z=\rho-1/2$ and the entire function $D(z)=(z-1/2)\zeta(1/2+z)$, with its pole removed by continuation. The zeros of $D$ in $|\Re z|\le1/2$ are precisely the nontrivial zeta zeros, with the same multiplicities as the completed zeta function. Neither edge contains a zero, by the classical zero-free line and functional equation. Upstream's common-kernel theorem says that $P f=0$ exactly when $\widehat f^{(j)}(z)=0$ for every such zero and $0\le j<\operatorname{ord}_zD$. Indeed its multiplicity is uncapped in the strip interior, and all nonprincipal angular rows vanish on radial functions by orthogonality on the compact norm-one group. We use both inclusions of that theorem. The corresponding trace-class construction by zero clusters on upstream motivates the rectangular interpolation below. [Common kernel](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec2.lean#L6596-L6611) · [Multiplicity and centered index](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec2.lean#L2088-L2119) · [Cluster construction](https://github.com/mccorvie/riemann-masullo/blob/ac4d0aebe8d5e7e30ec1129e1c8c1f22981d7594/RiemannMasullo/Ch10_TraceSpectral/Sec3_TraceClass.lean#L13-L42)

## Contours with polynomial reciprocal bounds

Set $\eta_n=c_0/\log(4+|n|)$, $\sigma_n=1/2-2\eta_n$ for $n\in\mathbb Z$. Choose once and for all $c_0>0$ sufficiently small. There are heights $h_n\in[n,n+1/2]$ so that the positively oriented rectangles $\Gamma_n$ with heights $h_n,h_{n+1}$ and real parts $\pm(1/2-3\eta_n)$ put every strip zero in exactly one interior and satisfy
$$
 |\Gamma_n|\le5,\qquad \sup_{w\in\Gamma_n}|D(w)|^{-1}\le C(2+|n|)^A. \tag{1}
$$
Here $|\Gamma_n|$ denotes perimeter. The right vertical side in uncentered coordinates is $1-3\eta_n$. The classical de la Vallée Poussin zero-free region and reflection place all zeros in this height range strictly between the two sides, with horizontal clearance at least $\eta_n$ even for ordinates within one unit of the range. Decrease $c_0$ for the finitely many small heights. For $|n|$ large, let $L_n=\log(4+|n|)$. The local logarithmic derivative expansion and the $O(L_n)$ count of zeros in a fixed height interval give $|\zeta'/\zeta|=O(L_n^2)$ between the right side and $1+1/L_n$. At the latter line the Euler product gives $|1/\zeta|\le\zeta(1+1/L_n)=O(L_n)$. Integration across the gap of length $O(1/L_n)$ gives a polynomial bound for the reciprocal. The functional equation and Stirling's formula give a polynomial bound on the left side.

For the horizontal sides use the local logarithm formula, uniformly in $0\le\Re s\le1$, to bound $\log^+|1/\zeta(s)|$ above by $C L_n+\sum_{|\Im\rho-\Im s|\le1}\log^+(1/|\Im s-\Im\rho|)$. On $[n,n+1/2]$ the integral of each summand is bounded by an absolute constant, and only $O(L_n)$ terms occur, with multiplicities. Choose $h_n$ where the sum is $O(L_n)$ and away from every zero ordinate. This yields (1), including the common horizontal heights of rectangles with different widths. The finitely many remaining heights can be chosen off all ordinates, using compactness on the resulting contours. The analytic inputs are the classical zero-free region, local zero count, local formulas for $\zeta'/\zeta$ and $\log\zeta$, and the zeta functional equation. The horizontal selection is also Titchmarsh's good-height theorem. [Titchmarsh, *The Theory of the Riemann Zeta-Function*, §§3.8, 9.2, 9.6–9.7](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)

## Nuclear lift and its decay

For every $b>0$ there are operators $J_n:H_{\sigma_n}\to H$ with
$$
  \|J_n\|_{\mathcal S_1(H_{\sigma_n},H)}\le C_{b,s,\phi}(2+|n|)^{-b},
  \qquad P C_\phi=P\sum_{n\in\mathbb Z} J_n|_H. \tag{2}
$$
The restriction uses the norm-one bound on $H\hookrightarrow H_{\sigma_n}$. For $f\in H_{\sigma_n}$, the jets of $\widehat{J_n f}$ at the zeros inside $\Gamma_n$ are the jets of $\Phi\widehat f$ through their full multiplicities. At every strip zero outside the rectangle they vanish through the full multiplicity.

To construct the physical columns, put
$$
  K(z,w)=e^{(z-w)^2}\frac{D(z)-D(w)}{z-w}
$$
with the removable diagonal filled by $D'(w)$. For each $w\in\Gamma_n$, $K(\cdot,w)$ is entire. Its inverse bilateral Fourier transform on the imaginary axis is denoted by $v_w$. Shift the inversion line to $\Re z=3/4$ for $t\ge0$ and $-3/4$ for $t<0$. On either line the denominator is bounded away from zero. Polynomial growth of $D$ on this fixed strip, and the factor $e^{-(\Im z-\Im w)^2}$, give
$$ |v_w(t)|\le C(2+|n|)^{A'}e^{-3|t|/4},\qquad \|v_w\|_H\le C_s(2+|n|)^{A'}. $$
The same Gaussian bound on horizontal lines justifies the contour shift at each fixed $w$. The column depends continuously on $w$ in $H$ by dominated convergence. Its bilateral transform agrees with $K$ throughout $|\Re z|<3/4$ by Fourier inversion and analytic continuation. For $w\in\Gamma_n$ the row $\ell_w(f)=\widehat f(w)$ has norm at most $\|\langle t\rangle^{-s/2}\|_2$ on $H_{\sigma_n}$ and varies continuously there. Integration by parts gives $|\Phi(w)|\le C_{b,\phi}(2+|n|)^{-b}$ on $\Gamma_n$ for every $b$, uniformly in the real part. Thus
$$
 J_n=\frac1{2\pi i}\int_{\Gamma_n}\frac{\Phi(w)}{D(w)}\, v_w\otimes\ell_w\,dw
$$
is a Bochner integral in trace norm. The product of the row and column norms, (1), and the rapid decay give the first part of (2).

To verify interpolation, take $z$ inside the rectangle. Cauchy's formula for the term with $-D(w)$ gives
$$
 \widehat{J_n f}(z)=\Phi(z)\widehat f(z)+D(z)\frac1{2\pi i}
   \int_{\Gamma_n}\frac{e^{(z-w)^2}\Phi(w)\widehat f(w)}{D(w)(z-w)}\,dw .
$$
The integral is holomorphic throughout the interior. For $z$ outside the closed rectangle, the same identity holds with the first term omitted, because the integrand contributing it is then holomorphic in $w$. These identities give all the stated jets. In particular, if the input jets vanish inside this rectangle to the orders of $D$, then $J_n f=0$ exactly. Indeed the input factor $\widehat f(w)/D(w)$ is holomorphic inside, so the original entire-kernel integral vanishes. For $f\in H$, the series in (2) converges in trace norm as operators $H\to H$. Subtract it from $C_\phi$ on one input $f$. Every interior jet is a continuous functional on $H$, and exactly one rectangle contributes to each jet. The difference therefore lies in the closed theta image by the common-kernel theorem. Applying $P$ gives the operator equality in (2).
