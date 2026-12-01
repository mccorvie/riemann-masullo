"""Quadrature checks of the signed polar row and the even real-place kernel."""
from math import exp, gcd, log, pi, prod, sqrt, cos
from scipy.integrate import quad
from scipy.special import sici

CENTER, RADIUS, SHIFT = 1.05, 0.20, 0.31


def quad1(function, left, right, points=()):
    internal = sorted(x for x in points if left < x < right)
    return quad(function, left, right, points=internal,
                epsabs=3e-12, epsrel=3e-12, limit=250)[0]


def jet(t):
    v = (t - CENTER) / RADIUS
    if abs(v) >= 1:
        return 0.0, 0.0, 0.0
    d = 1 - v*v
    h = exp(1 - 1/d)
    lin = -2*v / (RADIUS*d*d)
    quadlog = -2*(1+3*v*v) / (RADIUS*RADIUS*d**3)
    return h, h*lin, h*(lin*lin+quadlog)


def polar_check(primes, lag, cutoff=83):
    modulus = prod(primes)
    density = prod(1 - 1/p for p in primes)
    coprime = [n for n in range(1, cutoff+1) if gcd(n, modulus) == 1]
    lo, hi = CENTER - RADIUS, CENTER + RADIUS
    val = lambda t: jet(t)[0]
    k = lambda t: jet(t)[2] - val(t)/4
    k0 = lambda t: jet(t)[1] - val(t)/2
    upper = density * exp(SHIFT/2) * quad1(lambda s: exp(s/2)*val(s), lo, hi)
    wall = max(lo, min(hi, log(cutoff)-lag-SHIFT))
    truncated = density * exp(SHIFT/2) * quad1(lambda s: exp(s/2)*val(s), lo, wall)
    seam = exp(-lag/2) * sum(val(log(n)-lag-SHIFT)/sqrt(n) for n in coprime)

    def integrate_profile(weight):
        def one(kernel, n):
            offset = SHIFT - log(n)
            return quad1(lambda s: kernel(s)*weight(s+offset), lo, hi,
                         [-lag-offset])
        return (sum(one(k, n)/sqrt(n) for n in coprime)
                - density*sqrt(cutoff)*one(k0, cutoff))

    positive = integrate_profile(lambda t: exp(t/2))
    negative = integrate_profile(lambda t: exp(-t/2))
    row = integrate_profile(lambda t: exp(-lag/2-abs(t+lag)/2))
    discrepancy = max(abs(positive-upper), abs(negative), abs(row-truncated+seam))
    print(f"Q={modulus} M={cutoff} d={lag:.9f} P+={positive:.12f} P-={negative:.3g} "
          f"D={row:.12f} seam={seam:.12f} max_err={discrepancy:.3g}")
    assert discrepancy < 3e-11
    return upper, row, seam


def real_place_check(t, radial, bandwidth):
    a = exp(-t)
    def diagonal(x):
        return 4 * exp(-t/2) * quad1(
            lambda freq: cos(2*pi*a*x*freq)*cos(2*pi*x*freq), 0, bandwidth)
    physical = quad1(diagonal, 1/radial, radial)
    analytic = exp(-t/2)/pi * sum(
        (sici(2*pi*bandwidth*radial*c)[0]
         - sici(2*pi*bandwidth*c/radial)[0])/c
        for c in (1-a, 1+a))
    print(f"t={t:g} R={radial:g} B={bandwidth:g} cos={physical:.12f} "
          f"Si={analytic:.12f} error={abs(physical-analytic):.3g}")
    assert abs(physical-analytic) < 2e-11


if __name__ == '__main__':
    tests = [0.0, log(5) - (SHIFT + CENTER), 0.63, 1.0]
    for lag in tests:
        polar_check([2, 3, 5, 7, 11, 13, 17], lag)
    upper, row, seam = polar_check([2, 3, 5, 7, 11, 13, 17], tests[1], cutoff=5)
    assert 0 < row < upper and seam == 0
    upper, row, seam = polar_check([2], tests[1])
    assert seam > 0.39 and row < upper
    for t in (0.63, -0.88):
        real_place_check(t, radial=3.5, bandwidth=2.3)
