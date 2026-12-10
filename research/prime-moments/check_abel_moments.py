"""Check the finite first-prime moment and a finite spectral extraction."""

from math import comb, exp, factorial, isqrt, log, sqrt

import mpmath as mp
import numpy as np


def primes_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def mobius(k):
    sign = 1
    for p in primes_through(k):
        if k % p == 0:
            if k % (p * p) == 0:
                return 0
            sign = -sign
    return sign


def check_prime_derivative():
    mp.mp.dps = 43
    b, order = 8, 4
    degree = order - 1
    center, step, radius = map(mp.mpf, ("0.12", "0.12", "0.04"))
    # The shift polynomial vanishes at exp(step*z) for z = 0 and ±1/2.
    middle = 1 + 2 * mp.cosh(step / 2)
    weights = [-1, middle, -middle, 1]
    centers = [center + j * step for j in range(len(weights))]

    def phase_moment(t, j):
        return t**j * mp.exp(b * t)

    def smooth_base(x):
        return mp.exp(-1 / (1 - x*x)) if abs(x) < 1 else 0

    h_derivatives = [
        sum(weight * radius * mp.quad(
            lambda x: smooth_base(x) * phase_moment(location + radius*x, j),
            [-1, 0, 1],
        ) for weight, location in zip(weights, centers))
        for j in range(order)
    ]

    def prime_log_series(s):
        # Möbius inversion of the absolutely convergent logarithmic derivative.
        return sum(-mu * mp.zeta(k*s, derivative=1) / mp.zeta(k*s)
                   for k, mu in mobius_terms)

    mobius_terms = [(k, mobius(k)) for k in range(1, 19) if mobius(k)]
    s = b + mp.mpf("0.5")
    q_derivatives = [mp.diff(prime_log_series, s, j) for j in range(order)]
    derivative = sum(comb(degree, j) * h_derivatives[j] * q_derivatives[degree-j]
                     for j in range(order))
    from_euler = (-1)**degree * b**order * derivative / factorial(degree)

    nodes, gauss_weights = np.polynomial.legendre.leggauss(96)
    cutoff = 12 * order / b
    prime_bound = int(exp(float(centers[-1] + radius) + cutoff))
    direct = 0.0
    for p in primes_through(prime_bound):
        log_p = log(p)
        for coefficient, location in zip(weights, centers):
            t0, width = float(location), float(radius)
            left = max(t0-width, log_p-cutoff)
            right = min(t0+width, log_p)
            if right <= left:
                continue
            halfwidth = (right-left) / 2
            t = (right+left)/2 + halfwidth*nodes
            bump = np.exp(-1 / (1-((t-t0)/width)**2))
            delay = log_p-t
            density = b**order * delay**degree * np.exp(-b*delay) / factorial(degree)
            direct += (log_p/sqrt(p) * float(coefficient) * halfwidth
                       * np.dot(gauss_weights, bump*density))
    error = abs(direct - float(from_euler))
    print(f"first-prime sample N={order} b={b} max_prime_bound={prime_bound} "
          f"compact={direct:.13g} Euler_derivative={float(from_euler):.13g} "
          f"abs_error={error:.3g}")
    assert abs(direct) > 1e-4 and error < 2e-12


def check_site_extraction():
    mp.mp.dps = 55
    target = mp.mpc("0.15", "1.2")
    rival = mp.mpc("0.40", "1.25")
    remote = mp.mpc("-0.25", "0.3")
    sites = [target, rival, remote]
    coefficients = [mp.mpc("2.4", "0.6"), mp.mpc("0.7", "-0.9"), mp.mpc("0.3", "0.1")]
    sites += [mp.conj(w) for w in sites]
    coefficients += [mp.conj(value) for value in coefficients]
    center = mp.mpc("1", "1.2")
    radius = mp.re(center-target)
    ratios = [radius/(center-w) for w in sites]
    inside = [r for w, r in zip(sites, ratios) if w != target and abs(r) >= 1]
    assert len(inside) == 1
    eta = inside[0]

    def moment(n):
        return sum(c*r**n for c, r in zip(coefficients, ratios))

    order = 100
    extracted = (moment(order+1) - eta*moment(order)) / (1-eta)
    error = abs(extracted - coefficients[0])
    root_bound = max(abs(r) for r in ratios if abs(r) < 1)
    print(f"finite divisor N={order} nearer_sites={len(inside)} "
          f"remaining_ratio={float(root_bound):.8f} abs_error={float(error):.3g}")
    assert error < mp.mpf("1e-19")


if __name__ == "__main__":
    check_prime_derivative()
    check_site_extraction()
