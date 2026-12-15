"""Check the reflected xi kernel, zero division and tail ratio on real inputs."""
import mpmath as mp

mp.mp.dps = 36


def kernel(v):
    x = abs(v)
    return mp.exp(x / 2) * mp.fsum(
        (4*q*q - 6*q)*mp.exp(-q)
        for q in (mp.pi*n*n*mp.exp(2*x) for n in range(1, 10))
    )


def xi(z):
    s = mp.mpf("0.5") + z
    return s*(s-1)*mp.power(mp.pi, -s/2)*mp.gamma(s/2)*mp.zeta(s)/2


def integrate(fn, lo, hi):
    return mp.quad(fn, sorted({lo, hi} | {j/2 for j in range(-9, 10) if lo < j/2 < hi}))


def main():
    w = 1j * mp.im(mp.zetazero(1))
    for z in (mp.mpf("0.23"), mp.mpc(".31", "3.7"), w):
        assert abs(integrate(lambda t: mp.exp(z*t)*kernel(t), -4, 4)-xi(z)) < mp.mpf("1e-31")
    # On each side use the direct integral and the independent complementary
    # integral. This also tests the sign and the polynomially divided transform.
    for v in (mp.mpf("-0.6"), mp.mpf("0.0"), mp.mpf("0.4")):
        g = integrate(lambda t: mp.exp(w*(t-v))*kernel(t), v, 4)
        alt = -integrate(lambda t: mp.exp(w*(t-v))*kernel(t), -4, v)
        assert abs(g-alt) < mp.mpf("1e-31")
        assert abs(g) <= 4*kernel(v)
    # Integrating the defining kernel over the triangular domain in the
    # opposite order gives this finite-interval Fubini check.
    z = mp.mpc(".3", "2.1")
    lhs = integrate(lambda t: kernel(t)*mp.exp(w*t)
                    * (mp.exp((z-w)*t)-mp.exp(-4*(z-w)))/(z-w), -4, 4)
    error = abs(lhs-xi(z)/(z-w))
    assert error < mp.mpf("1e-31")
    print("xi transform, both division orientations and the divided transform passed")
    print("absolute error in the divided transform", mp.nstr(error, 4))


if __name__ == "__main__":
    main()
