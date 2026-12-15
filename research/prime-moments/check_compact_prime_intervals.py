"""Check the positive filters, literal prime-interval identities and Mellin expansion."""

from bisect import bisect_right
from math import comb, isqrt

import mpmath as mp


mp.mp.dps = 60
A = mp.mpf("0.23")
TARGET = mp.mpc(A, 9)
DEGREE = 7


def integral_exp(z, length):
    return length if z == 0 else mp.expm1(z * length) / z


def notch(site, target):
    """Return the normalized tilted probability transform and its raw density."""
    b, tau = site.real, site.imag
    length = 2 * mp.pi / tau
    ratio = target.imag / tau
    harmonic = int(ratio) if b == target.real and ratio == int(ratio) else 0
    assert harmonic != 1

    def unnormalized(z):
        value = integral_exp(z - b, length)
        if harmonic:
            frequency = 1j * harmonic * tau
            value += (integral_exp(z - b + frequency, length)
                      + integral_exp(z - b - frequency, length)) / 4
        return value

    def raw_density(u):
        return mp.exp(-b * u) * (1 + mp.cos(harmonic * tau * u) / 2 if harmonic else 1)

    norm = unnormalized(0)
    return lambda z: unnormalized(z) / norm, raw_density, length, norm


def check_filters():
    spectrum = [
        TARGET,
        mp.mpc(A, 3),             # target is the third harmonic
        mp.mpc(A, "6.4"),
        mp.mpc(".37", 9),        # same ordinate at a larger real part
        mp.mpc(".31", "6.1"),
        mp.mpc("-.10", 5),      # lies strictly to the left
    ]
    sites = [w - j for w in spectrum if w.real >= A for j in range(2)
             if not (w == TARGET and j == 0)]
    factors = [notch(site, TARGET) for site in sites]
    for site, (transform, density, length, norm) in zip(sites, factors):
        for z in (0, site, site.conjugate(), TARGET):
            direct = mp.quad(lambda u: density(u) * mp.exp(z * u), [0, length]) / norm
            assert abs(direct - transform(z)) < mp.mpf("1e-55")
        assert abs(transform(site)) < mp.mpf("1e-55")
        assert abs(transform(TARGET)) > mp.mpf("1e-5")
    transfer = lambda z: mp.fprod(factor[0](z) for factor in factors)
    assert abs(transfer(TARGET)) > mp.mpf("1e-15")
    for z in sites:
        assert abs(transfer(z)) < mp.mpf("1e-55")
    left_site = spectrum[-1]
    checked_error = 0
    for t in (70, 99, 150):
        total = -2 * mp.re(mp.fsum(transfer(w) * mp.exp((w - A) * t) for w in spectrum))
        sine = -2 * mp.re(transfer(TARGET) * mp.exp(1j * TARGET.imag * t))
        expected_left = -2 * mp.re(transfer(left_site) * mp.exp((left_site - A) * t))
        checked_error = max(checked_error, abs(total - sine - expected_left))
    assert checked_error < mp.mpf("1e-45")
    print("positive notch factors, resonant target and conjugate isolation:",
          mp.nstr(abs(transfer(TARGET)), 7), "surviving transform modulus")


def prime_list(limit):
    flags = [True] * (limit + 1)
    flags[:2] = [False, False]
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            for multiple in range(p * p, limit + 1, p):
                flags[multiple] = False
    return [p for p, prime in enumerate(flags) if prime]


def k(value):
    return (value - 1)**DEGREE * (2 - value)**DEGREE if 1 < value < 2 else 0


def primitive(value):
    t = max(0, min(1, value - 1))
    return mp.fsum((-1)**j * comb(DEGREE, j) * t**(DEGREE + j + 1)
                   / mp.mpf(DEGREE + j + 1) for j in range(DEGREE + 1))


def log_primitive(value):
    """Integral of k(v)/v between 1 and the clamped argument."""
    t = max(0, min(1, value - 1))
    integrals = [mp.log1p(t)]
    for n in range(1, 2 * DEGREE + 1):
        integrals.append(t**n / mp.mpf(n) - integrals[-1])
    return mp.fsum((-1)**j * comb(DEGREE, j) * integrals[DEGREE + j]
                   for j in range(DEGREE + 1))


def check_prime_intervals():
    x = 173
    primes = prime_list(3 * x)
    theta_sums = [mp.mpf(0)]
    for p in primes:
        theta_sums.append(theta_sums[-1] + mp.log(p))
    theta = lambda n: theta_sums[bisect_right(primes, n)]
    one = mp.mpf(1)
    errors = []
    for h in (1, 8, 44, 137):
        q = mp.mpf(h) / x
        start_average = mp.sqrt(x) / h * mp.fsum(
            (theta(n + h) - theta(n) - h)
            * (primitive(mp.mpf(n + 1) / x) - primitive(mp.mpf(n) / x))
            for n in range(x, 2 * x)
        )
        prime_average = mp.fsum(
            mp.log(p) * (primitive(mp.mpf(p) / x) - primitive(mp.mpf(p - h) / x)) / q
            for p in primes
        ) / mp.sqrt(x) - mp.sqrt(x) * primitive(2 * one)
        errors.append(abs(start_average - prime_average))
        for n in range(x, 2 * x):
            y = n + mp.mpf("0.8")
            assert theta(y + h) - theta(y) == theta(n + h) - theta(n)

    for ratio in (mp.mpf(5) / 4, mp.mpf(10003) / 10000):
        lam = mp.log(ratio)
        cuts = {one, 2 * one}
        for p in primes:
            for boundary in (mp.mpf(p) / x, p / (ratio * x)):
                if 1 < boundary < 2:
                    cuts.add(boundary)
        cuts = sorted(cuts)
        intervals = []
        for left, right in zip(cuts, cuts[1:]):
            mid = (left + right) * x / 2
            count = theta(ratio * mid) - theta(mid)
            intervals.append(count * (log_primitive(right) - log_primitive(left))
                             - (ratio - 1) * x * (primitive(right) - primitive(left)))
        start_average = mp.fsum(intervals) / (mp.sqrt(x) * lam)
        prime_average = mp.fsum(
            mp.log(p) * (log_primitive(mp.mpf(p) / x) - log_primitive(p / (ratio * x)))
            for p in primes
        ) / (mp.sqrt(x) * lam) - mp.sqrt(x) * (ratio - 1) * primitive(2 * one) / lam
        errors.append(abs(start_average - prime_average))
    assert max(errors) < mp.mpf("1e-51")
    print("four integer lengths and two relative lengths, maximum Fubini error:",
          mp.nstr(max(errors), 5))


def check_mellin():
    s = mp.mpc(".79", "13.6")
    coeff = [mp.binomial(s - 1, j) / (j + 1)
             * mp.quad(lambda v: k(v) * v**(s - 1 - j), [1, 2])
             for j in range(3)]
    errors = []
    for q in (mp.mpf(".01"), mp.mpf(".005"), mp.mpf(".0025"), mp.mpf(".00125")):
        true = mp.quad(lambda v: k(v) * v**s * mp.expm1(s * mp.log1p(q / v))
                       / (q * s), [1, 2])
        approx = mp.fsum(c * q**j for j, c in enumerate(coeff))
        errors.append(abs(true - approx))
    ratios = [older / newer for older, newer in zip(errors, errors[1:])]
    assert all(mp.mpf("7.8") < ratio < mp.mpf("8.2") for ratio in ratios)
    for lam in (mp.mpf("1e-20"), mp.mpf(".36"), 1):
        coefficient = integral_exp(s * lam, 1)
        reference = mp.quad(lambda r: mp.exp(s * lam * r), [0, 1])
        assert abs(coefficient - reference) < mp.mpf("1e-55")
    print("third-order additive Mellin errors, successive ratios:",
          ", ".join(mp.nstr(r, 7) for r in ratios))


if __name__ == "__main__":
    check_filters()
    check_prime_intervals()
    check_mellin()
