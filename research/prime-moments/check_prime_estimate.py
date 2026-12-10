"""Finite kernel, square-row, and rounded-integer checks for PrimeEstimate.md."""

from math import ceil, cosh, exp, floor, isqrt, log, pi

import numpy as np
from scipy.integrate import quad
from scipy.special import expi


# Four disjoint compact bumps. The shift polynomial vanishes at 0 and ±1/2
# in transform coordinates. Set H = K - K' so K is known independently.
RADIUS = 0.038
STEP = 0.12
CENTERS = np.array([0.12 + STEP * j for j in range(4)])
MIDDLE = 1 + 2 * cosh(STEP / 2)
COEFFICIENTS = np.array([-1.0, MIDDLE, -MIDDLE, 1.0])
SHIFT = 1.55
SUPPORT_END = CENTERS[-1] + RADIUS


def bump_sum(values, derivative=False):
    values = np.asarray(values, dtype=float)
    result = np.zeros_like(values)
    for center, coefficient in zip(CENTERS, COEFFICIENTS):
        u = (values - center) / RADIUS
        inside = np.abs(u) < 1
        arg = u[inside]
        gap = 1 - arg * arg
        bump = np.exp(-1 / gap)
        if derivative:
            bump = -2 * arg / (RADIUS * gap * gap) * bump
        result[inside] += coefficient * bump
    return result


def profile(values):
    return bump_sum(values) - bump_sum(values, derivative=True)


def kernel_transform(z):
    integral = quad(lambda v: np.exp(-1 / (1 - v * v) + RADIUS * z * v),
                    -1, 1, complex_func=True, epsabs=1e-13)[0]
    return RADIUS * integral * np.dot(COEFFICIENTS, np.exp(CENTERS * z))


def first_primes(limit):
    flags = np.ones(limit + 1, dtype=bool)
    flags[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = False
    return np.flatnonzero(flags)


def check_kernel():
    error = 0.0
    for v in (-0.7, 0.099, 0.19, 0.233, 0.41, 0.487, 0.55):
        direct = 0.0
        for center in CENTERS:
            left, right = max(v, center - RADIUS), center + RADIUS
            if left < right:
                direct += quad(lambda t: exp(v-t) * float(profile(t)), left, right,
                               epsabs=2e-13)[0]
        error = max(error, abs(float(bump_sum(v)) - direct))
    assert error < 5e-12
    assert max(abs(kernel_transform(z)) for z in [-0.5, 0, 0.5]) < 2e-15
    print(f"kernel inversion max_error={error:.3g}")


def sign_masses(primes):
    # The bumps are disjoint. This gives the two limiting sign masses
    # without using any sample of primes.
    base = RADIUS * quad(lambda v: exp(-1/(1-v*v) + RADIUS * v/2), -1, 1)[0]
    predicted = exp(-SHIFT/2) * base * np.sum(
        np.maximum(COEFFICIENTS, 0) * np.exp(CENTERS / 2))
    x = 2_000_000
    v = np.log(primes / x) + SHIFT
    weights = np.log(primes) / np.sqrt(primes) * bump_sum(v)
    measured = np.array([np.maximum(sign * weights, 0).sum() / np.sqrt(x)
                         for sign in [1, -1]])
    assert np.max(abs(measured / predicted - 1)) < 0.02
    print(f"kernel sign masses at X={x}: {measured[0]:.8f}, {measured[1]:.8f}; "
          f"common limit={predicted:.8f}")


def square_reduction(primes):
    log_p = np.log(primes)
    error = 0.0
    for y in (8.7, 12.1, 15.6):
        u = log_p - y / 2
        direct = np.sum(log_p / primes * profile(2 * log_p - y))
        first = np.sum(log_p / np.sqrt(primes) * np.exp(-u/2) * profile(2*u))
        error = max(error, abs(direct - exp(-y/4) * first))
    assert error < 2e-12
    print(f"square to first-row reduction max_error={error:.3g}")


def rounded_model():
    sigma, tau, eta = 0.30, 10.0, 0.50
    w = sigma + 1j * tau
    coefficient = eta * np.exp(-SHIFT * w) * kernel_transform(w)
    period = floor((tau * log(2_000_000) + np.angle(coefficient)) / (2*pi))
    x_plus = round(exp((2*pi * period - np.angle(coefficient)) / tau))
    x_minus = round(exp((2*pi * period + pi - np.angle(coefficient)) / tau))
    high = ceil(exp(SUPPORT_END - SHIFT) * x_minus) + 1
    integers = np.arange(75, high + 1)
    log_n = np.log(integers)
    # Derivative of Ei(a log u) is u^(a-1)/log u.
    primitive = expi(log_n) + eta * expi((0.5 + w) * log_n).real
    floor_mass = np.floor(primitive - primitive[0])
    increments = np.diff(floor_mass)
    assert np.all((increments == 0) | (increments == 1))
    atoms = integers[1:][increments == 1]
    for sign, x in ((1, x_plus), (-1, x_minus)):
        weights = np.log(atoms) / np.sqrt(atoms) * bump_sum(np.log(atoms / x) + SHIFT)
        measured = np.sum(weights)
        predicted = (coefficient * np.exp(w * log(x))).real
        assert sign * predicted > 0.1 and abs(measured / predicted - 1) < 0.03
        print(f"rounded effective-kernel sum X={x} observed={measured:.8f} "
              f"predicted={predicted:.8f}")


if __name__ == "__main__":
    check_kernel()
    sample = first_primes(ceil(2_000_000 * exp(SUPPORT_END - SHIFT)))
    sign_masses(sample)
    square_reduction(sample)
    rounded_model()
