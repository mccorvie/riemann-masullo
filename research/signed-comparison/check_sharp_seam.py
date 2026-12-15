"""Check the limiting Buchstab seam on ordinary prime stages and Gamma translates."""

from fractions import Fraction
from math import ceil, exp, factorial, floor, isqrt, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import beta, betaincc, gammainc, gammaln, roots_legendre

from check_common_modulus import buchstab_pieces


A, B = 0.10, 0.65
WIDTH = B - A
DEGREE = 4
MOMENT = -0.5
NORM = 1 / (WIDTH * beta(DEGREE + 1, DEGREE + 1))


def buchstab_tail():
    terms = 15
    pieces = buchstab_pieces(ceil((2 + 4 * terms) / 3), 0.22)
    result = 0.0
    for n in range(2, terms + 1):
        site = Fraction(2 + 4 * n, 3)
        cell, u = floor(site), float(site)
        result += (pieces[cell - 1](u - 1) - pieces[cell](u)) / u
    tail_bound = 0.5 / factorial(terms + 2) / (1 - 1 / (terms + 3))
    assert abs(result) + tail_bound < 0.25 and tail_bound < 2e-15
    return result


def profile(z):
    """Use g=(e^(-v/2)P)' for a normalized, compact beta polynomial P."""
    u = np.clip((np.asarray(z) - A) / WIDTH, 0, 1)
    r = u * (1 - u)
    polynomial = NORM * r**DEGREE
    dp = NORM * DEGREE * (1 - 2 * u) * r**(DEGREE - 1) / WIDTH
    ddp = NORM * DEGREE * ((DEGREE - 1) * (1 - 2 * u)**2 * r**(DEGREE - 2)
                           - 2 * r**(DEGREE - 1)) / WIDTH**2
    # U=e^(v/2)g, I=integral from z to infinity of U, and F=U'-U.
    u_value = dp - 0.5 * polynomial
    integral = -polynomial - 0.5 * betaincc(DEGREE + 1, DEGREE + 1, u)
    f_value = ddp - 0.5 * dp - u_value
    return u_value, integral, f_value


def phi(z, offset):
    return offset + 0.5 * profile(z)[1]


def prime_list(limit):
    is_prime = np.ones(limit + 1, dtype=bool)
    is_prime[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = False
    return np.flatnonzero(is_prime)


def check_continuum(offset):
    root = brentq(lambda q: phi(q, offset), A, B, xtol=2e-15)
    errors = []
    for q in (A - 0.04, A, 0.27, root, 0.63, B + 0.04):
        points = sorted({q, B + 0.1} | {p for p in (A, B) if q < p < B + 0.1})
        for index in (0, 1):
            def integrand(v):
                u_value, integral, f_value = profile(v)
                quantity = offset + 0.5 * (u_value + integral) if index == 0 else -0.5 * f_value
                return exp(q - v) * quantity
            value = sum(quad(integrand, left, right, epsabs=1e-12)[0]
                        for left, right in zip(points, points[1:]))
            if index == 0:
                value += offset * exp(q - points[-1])
            target = phi(q, offset) if index == 0 else 0.5 * profile(q)[0]
            errors.append(abs(value - target))
    assert max(errors) < 3e-12 and 0.5 * profile(root)[0] < 0
    print(f"D2={offset/MOMENT+0.25:.11f}, continuum root={root:.9f}, "
          f"maximum profile/derivative error={max(errors):.2e}")
    return root


def check_prime_stages(offset, b, order=20):
    shape = floor(b * (log(b) - B - 1))
    t = shape / b
    sigma = sqrt(shape) / b
    cutoff = t * (1 + 3 / sqrt(b))
    common = b**3 * exp(-t)  # exactly Y^2 exp(-t) at Y=b^(3/2)
    # The broad Gamma law at these moderate b needs a wider search bracket.
    lower, upper = common * exp(-B - 3 * sigma), common * exp(-A)
    primes = prime_list(floor(upper))
    logarithms = np.log(primes)
    shifts = log(common) - logarithms
    nodes, weights = roots_legendre(order)
    rate = b - 0.5
    tilt_mass = exp(-t / 2 - shape * np.log1p(-0.5 / b))
    tilted_cdf = gammainc(shape, rate * cutoff)
    gamma_constant = shape * log(rate) - gammaln(shape)

    def stage_values(z, derivative=False):
        # The absolute factor exp((y-t)/2) changes Gamma's rate to b-1/2.
        # Integrate on each prime's own polynomial branch and use the CDF for
        # the two constant branches, keeping the exact truncation [0,L_b].
        left = np.clip(t + z - B, 0, cutoff)
        right = np.clip(t + z - A, 0, cutoff)
        mid = (left + right) / 2
        radius = (right - left) / 2
        integral = np.zeros_like(z)
        for node, weight in zip(nodes, weights):
            y = np.maximum(np.finfo(float).tiny, mid + radius * node)
            density = np.exp(gamma_constant + (shape - 1) * np.log(y) - rate * y)
            u_value, tail, f_value = profile(t + z - y)
            integrand = -f_value if derivative else u_value + tail
            integral += weight * density * integrand
        integral *= radius
        if not derivative:
            integral += MOMENT * (tilted_cdf - gammainc(shape, rate * right))
            integral += 2 * offset * tilted_cdf
        return 0.5 * tilt_mass * integral

    # Scan actual sharp prime stages, with a common Gamma law and arithmetic
    # cutoff. Check both raw signs and the size of the single-prime jump.
    increments = logarithms * stage_values(shifts)
    raw = np.cumsum(increments)
    start = int(np.searchsorted(primes, lower))
    assert raw[start - 1] > 0 and raw[-1] < 0
    cross = start + int(np.flatnonzero(raw[start:] <= 0)[0])
    p = int(primes[cross])
    prev = raw[cross - 1]
    assert prev > 0 and abs(raw[cross]) <= abs(increments[cross]) + 1e-8
    # Normalize the two adjacent raw values by the SAME prime p.
    residual = raw[cross] / p
    jump = (raw[cross] - prev) / p
    assert abs(residual) <= abs(jump) + 1e-13
    cache = shifts[:cross+1]
    logs = logarithms[:cross+1]

    def value(s):
        return np.sum(logs * stage_values(cache - s)) / p

    radius = 4 * log(p) / p
    assert value(-radius) > 0 and value(radius) < 0
    correction = brentq(value, -radius, radius, xtol=2e-15)
    assert abs(value(correction)) < 2e-12
    # Independent scalar derivative of the same prime weights.
    deriv = np.sum(logs * stage_values(cache - correction, derivative=True)) / p
    step = 1e-6
    fd = (value(correction + step) - value(correction - step)) / (2*step)
    assert deriv < 0 and abs(fd-deriv) < 5e-7
    return p, correction, jump



def check_absolute_mean(offset, root):
    coefficient = abs(0.5 * profile(root)[0]) * sqrt(2/pi)
    errors = []
    for b in (100_000, 10_000_000, 1_000_000_000):
        shape = floor(b * (log(b) - B - 1))
        t, sigma = shape / b, sqrt(shape) / b
        root_shape = sqrt(shape)
        prefactor = -0.5*log(2*pi) - 1/(12*shape) + 1/(360*shape**3)
        lo, hi = -12.0, min(12.0, 3*sqrt(t))

        def kernel(z, s):
            d = sigma * z
            logpdf = prefactor + (shape-1)*np.log1p(z/root_shape) - root_shape*z
            return exp(logpdf + d/2)*phi(root-s-d, offset)

        def signed(s):
            return quad(lambda z: kernel(z, s), lo, hi, epsabs=3e-12)[0]

        shift = brentq(signed, -4*sigma, 4*sigma, xtol=2e-15)
        # The only crossing is at delta=-shift. Split there for |trace|.
        absolute = quad(lambda z: abs(kernel(z, shift)), lo, hi,
                        points=[-shift/sigma], epsabs=2e-12)[0]
        ratio = absolute / (sigma * coefficient)
        errors.append(abs(ratio-1))
        print(f"b={b}, normalized limiting-profile absolute Gamma mean={ratio:.8f}")
    assert errors[2] < errors[1] < errors[0] and errors[2] < 2e-5


if __name__ == "__main__":
    offset = MOMENT * (buchstab_tail() - 0.25)
    root = check_continuum(offset)
    for b in (110, 190):
        coarse_p, coarse_s, _ = check_prime_stages(offset, b, 16)
        p, shift, jump = check_prime_stages(offset, b, 24)
        assert coarse_p == p and abs(coarse_s - shift) < 2e-11
        print(f"b={b}, crossing p={p}, normalized jump={jump:+.6g}, "
              f"small shift={shift:+.5g}, |shift| p/log(p)={abs(shift)*p/log(p):.4f}, "
              f"quadrature shift difference={abs(coarse_s-shift):.1e}")
    check_absolute_mean(offset, root)
