"""Check the Buchstab endpoint and the finite b-only prime bands."""

from math import exp, floor, fsum, log, sqrt

import numpy as np
from scipy.integrate import cumulative_simpson

from check_buchstab import stieltjes_value


def branch_derivatives(last, cells, max_order):
    mesh = np.linspace(0, 1, cells + 1)
    tables = np.zeros((last + 1, max_order + 1, cells + 1))
    tables[1, 0] = 1 / (1 + mesh)
    for k in range(1, last + 1):
        u = k + mesh
        if k > 1:
            previous = tables[k - 1, 0]
            tables[k, 0] = (k * previous[-1] + cumulative_simpson(
                previous, x=mesh, initial=0)) / u
        for r in range(1, max_order + 1):
            tables[k, r] = (tables[k - 1, r - 1] - r * tables[k, r - 1]) / u
    return mesh, tables


def primes_through(b):
    sieve = np.ones(b + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(sqrt(b)) + 1):
        if sieve[p]:
            sieve[p*p::p] = False
    return np.flatnonzero(sieve)


def evaluate(sites, order, mesh, tables):
    branches = np.floor(sites).astype(int)
    values = np.empty_like(sites)
    for k in np.unique(branches):
        active = branches == k
        values[active] = np.interp(sites[active] - k, mesh, tables[k, order])
    return values


def check_prime_bands(mesh, tables, last):
    # One fixed v in the compact spatial integral of the regular term.
    lower, upper, v = 0.1, 0.6, 0.35
    kappa = exp(lower / 2 - upper - 1)
    expected = (1 - kappa) * stieltjes_value(1, 0)
    errors = []
    for b in (10_000, 100_000, 1_000_000):
        ell = log(b)
        t = floor(b * (ell - upper - 1)) / b
        primes = primes_through(b)
        primes = primes[primes > exp(t + lower / 2)]
        weights = np.log(primes) / b
        moments = np.zeros(len(primes))
        for n in range(1, last + 1):
            sites = (t + n * np.log(primes) + v) / ell
            assert np.max(sites) < n + 1
            moments += evaluate(sites, 1, mesh, tables)
        finite = float(weights @ moments)
        errors.append(abs(finite - expected))
        print(f'b={b:>7}: prime mass {sum(weights):.7f}, '
              f'finite derivative sum {finite:+.8f}, limit {expected:+.8f}')
    assert errors[2] < errors[1] < errors[0]
    print(f'limiting band mass 1-kappa={1-kappa:.8f}')


if __name__ == '__main__':
    last = 18
    mesh, tables = branch_derivatives(last, 2048, 4)
    for r in range(4):
        left = fsum(tables[n, r + 1, -1] for n in range(1, last + 1))
        expected = stieltjes_value(1, r)
        assert abs(left - expected) < 2e-11
        print(f'r={r}: left derivative {left:+.12f}, '
              f'Stieltjes difference {abs(left-expected):.2e}')
    check_prime_bands(mesh, tables, last)
