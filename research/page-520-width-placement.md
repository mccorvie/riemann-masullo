# A width-average test for the page 520 comparison

For a number field \(F\), fix one admissible smoothing sequence \(U\) on its idele class group \(C_F\). Write \(H_t(\varphi)\) for the Haar integral of the smoothed geometric diagonal at half-width \(t>0\), Sobolev order three, and twist \(1/2\). For a compact Bruhat test vanishing on the norm-one classes, this integral is the negative of the corresponding quotient convolution trace. Use the projective nuclear representatives at both widths.

The remaining geometric question can be stated at **one fixed cap**, for instance \(R=1/4\). Does
\[
 \int_0^R \bigl(H_t(\varphi)-H_{1/2}(\varphi)\bigr)\,dt=0
\]
hold for every admissible test satisfying \(\varphi(g^{-1})=\varphi(g)\)? The point \(t=0\) has measure zero. This area is `placedHaarArea`. Its vanishing is a hypothesis in `exteriorZeroSum_of_placedHaarArea`. Issue #5571 remains open.

## Why one cap suffices

The inversion-odd part of an admissible test gives an exterior sum of zero at every width. The completed functional equation pairs a character with its inverse and a centered zero \(p=\rho-1/2\) with \(-p\). The multiplicities agree and the Mellin values negate each other. The order-two Ramanujan decomposition reconstructs the test as its even and odd components. The scalar observable therefore depends only on the even component. [Inversion and summation](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthInversion.lean)

Place a zero's contribution at its radius \(r=|\Re\rho-1/2|\). Its term occurs in the exterior sum at every positive width \(t\le r\). Integration up to \(R\) assigns it the weight \(\min(r,R)\). Absolute summability justifies the interchange; strip-edge multiplicities affect only a countable set of widths. Masullo's translated-test uniqueness argument recovers each weight if the area vanishes for all even tests. Every off-line label has positive weight. [Placement and return to the geometric area](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthPlacement.lean)

## Where the curve calculation enters

Write \(P_t\) for geometric projection, \(Q_t=1-P_t\), \(i:X_\gamma\to X_t\) for width inclusion, and \(C_t\) for ambient convolution. The change in geometric kernel acts on a finite source cell \(V\) by \(C_t P_t i Q_\gamma 1_V\). Both its input and its output may be addressed by pairs of curve indices. Averaging the output on the same cell computes the smoothing-square numerator under product integrability. The shared finite packet retains the unresolved function while each accounted row changes the array by one separated product. [Cell update](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthCurveCells.lean) · [Orbital square](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthOrbitalResponse.lean) · [Relative-translation trace limit](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthSquareLimit.lean)

## Match the order cut to the annular correction

At each label put the derivative order on a separate coordinate. If \(m_t\) and \(m_{1/2}\) are the retained multiplicities at the narrow and reference widths, keep orders in \([0,m_t)\) and place orders in \([m_t,m_{1/2})\) in the discarded contribution. `stripOrderCut_sum` proves that summing the original Mellin value once per discarded order gives exactly \((m_{1/2}-m_t)M_\varphi\). This is the coefficient in the annular correction of #7929, including at strip edges. The support condition of p. 520 removes the additional outside-\(S\) orbital term. The cut matches the coefficient of the retained pairing; its vanishing for even tests is still the open comparison. [Order-cut proof](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthPlacement.lean) · [Annular correction](https://github.com/mccorvie/riemann-masullo/pull/7929)

## A fixed displacement after the cap reduction

Give each arm of the smoothing square equal weight at log-norm addresses \(0,d\) on the norm section. At centered exponent \(p=\rho-1/2\), the four pairs multiply the classical observation by
\[
B_d(p)=\frac{(1+e^{dp})(1+e^{-dp})}{4}.
\]
If \(d\ne0\) and \(\Re p\ne0\), both factors are nonzero since \(|e^{dp}|=e^{d\Re p}\ne1\). Thus the weighted-uniqueness argument still works at **one finite displacement**, with weight \(\min(R,|\Re p|) B_d(p)\), provided its sum vanishes for every admissible test. This uses the normalized test characters on the chosen norm section. A related upstream calculation uses a centered second difference with multiplier \(2(\cosh(dp)-1)\). [Four offset pairs](../RiemannMasullo/Ch12_TraceGeometric/Sec5_WidthOffsetPair.lean) · [Related issue calculation](https://github.com/mccorvie/riemann-masullo/issues/5571#issuecomment-7394436772)

Shrinking \(d\) gives **uniform convergence over the width cuts** after Haar center integration for a fixed test. To see why, write \(a_z=m_z M_\varphi(z)\). The complete sum \(\sum_z|a_z|\) is finite. For \(|d|\le1\) the strip bound on \(\Re p\) bounds \(|B_d(p)-1|\) independently of the ordinate; each factor tends to zero after subtracting one. Every exterior-cut error is bounded by the same quantity \(\sum_z |a_z|\,|B_d(p_z)-1|\), which tends to zero. This controls the finite-offset error, including after integration over the cap. It leaves the value at displacement zero to determine.

At \(d=\log 2\), applying these four pairs to the even rational probe preserves admissibility (\(k(0)=k(\pm d)=0\)). Its positive support ends at \(7\log 2/4\). The surviving discrete mass is just the ideal \(n=3\), contributing \(0.0610623804\); the continuum term is \(0.0638043340\). Their difference is \(-0.0027419536\). The two signed decaying-pole crossings remain equal and opposite. This rules out automatic cancellation of the flat arithmetic crossing at that scale. To settle the cap area one still needs the global projected response in the same normalization. The executable checks the discrete support and integrates separately across the support edges. [Worked probe](hilbert-orbital-crossing.mjs)
