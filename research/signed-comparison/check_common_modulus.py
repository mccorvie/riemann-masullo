"""Replay the finite cutoff transports and the common-band Buchstab coefficient."""

from fractions import Fraction
from itertools import combinations
from math import exp, factorial, floor, fsum, gcd, log, prod

from scipy.integrate import solve_ivp


def subsets(primes):
    for size in range(len(primes) + 1):
        yield from combinations(primes, size)


def density(primes):
    return prod((Fraction(p - 1, p) for p in primes), start=Fraction(1))


def support(primes, cutoff):
    modulus = prod(primes)
    return [n for n in range(1, floor(cutoff) + 1) if gcd(n, modulus) == 1]


def smooth_part(n, primes):
    part = 1
    for prime in primes:
        while n % prime == 0:
            n //= prime
            part *= prime
    return part


def reciprocal_tail(primes, cutoff):
    """Sum weights of smooth integers above cutoff by the first prime exponent."""
    if not primes:
        return Fraction(1 if cutoff < 1 else 0)
    p, rest = primes[0], primes[1:]
    power = 1
    tail = Fraction(0)
    while power <= cutoff:
        tail += reciprocal_tail(rest, cutoff / power) / power
        power *= p
    return tail + Fraction(p, (p - 1) * power) / density(rest)


def check_transports():
    # Integer coefficients below have the common factor n^(-1/2) removed.
    # For the return, remove the common factor -sqrt(M) and its fixed shift.
    checks = 0
    nonzero_returns = 0
    for low, band in [((2, 3), (5, 7)), ((3,), (2, 5, 11)), ((), (2, 3))]:
        high = low + band
        for cutoff in map(Fraction, ('210', '210.5', '211', '719.75')):
            upper = floor(cutoff)
            forward = [0] * (upper + 1)
            forward_return = Fraction(0)
            for selected in subsets(band):
                d = prod(selected)
                sign = (-1) ** len(selected)
                for u in support(low, cutoff / d):
                    forward[d * u] += sign
                forward_return += density(low) * Fraction(sign, d)
            high_support = set(support(high, cutoff))
            assert forward == [int(n in high_support) for n in range(upper + 1)]
            assert forward_return == density(high)

            inverse = [0] * (upper + 1)
            inverse_return = Fraction(0)
            for d in range(1, upper + 1):
                if smooth_part(d, band) != d:
                    continue
                for u in support(high, cutoff / d):
                    inverse[d * u] += 1
                inverse_return += density(high) / d
            low_support = set(support(low, cutoff))
            assert inverse == [int(n in low_support) for n in range(upper + 1)]
            missing_return = density(low) - inverse_return
            assert missing_return > 0
            assert missing_return == density(high) * reciprocal_tail(band, cutoff)
            nonzero_returns += int(missing_return != 0)
            checks += 1
    print(f'finite transports: {checks} exact coefficient comparisons in each direction; '
          f'{nonzero_returns} strictly positive inverse return corrections')


def buchstab_pieces(last, max_step):
    # On [k,k+1], integrate (u omega(u))' = omega(u-1). Store the smooth
    # extensions of the individual branches, including both endpoints.
    pieces = [lambda u: 0.0, lambda u: 1 / u]
    for k in range(2, last + 1):
        previous = pieces[k - 1]
        result = solve_ivp(lambda u, _: [previous(u - 1)], (k, k + 1),
                           [k * previous(k)], method='DOP853', dense_output=True,
                           max_step=max_step, rtol=3e-14, atol=2e-14)
        assert result.success
        pieces.append(lambda u, solution=result.sol: float(solution(u)[0]) / u)
    return pieces


def coefficient(spacing, terms, pieces):
    values = []
    for n in range(1, terms + 1):
        # Exact rational sites check the integer crossing of the n=2 term.
        site = Fraction(2, 3) + n * spacing
        k = floor(site)
        u = float(site)
        derivative = (pieces[k - 1](u - 1) - pieces[k](u)) / u
        if n == 1:
            assert abs(derivative + 1 / u**2) < 2e-14
        if 2 <= u < 3:
            closed_form = (1 / (u - 1) - log(u - 1)) / u**2
            assert abs(derivative - closed_form) < 4e-14
        values.append(derivative)
    return fsum(values)


def check_coefficients():
    spacings = list(map(Fraction, ('1', '13/12', '7/6', '5/4', '133/100')))
    terms = 15
    last = floor(Fraction(2, 3) + terms * max(spacings))
    coarse = buchstab_pieces(last, 0.2)
    fine = buchstab_pieces(last, 0.05)
    tail = 0.5 / factorial(terms + 1) / (1 - 1 / (terms + 2))
    upper_bound = -0.25 + 27 / 320 + (exp(1) - 2.5) / 2
    for r in spacings:
        value = coefficient(r, terms, fine)
        discrepancy = abs(value - coefficient(r, terms, coarse))
        assert discrepancy < 5e-13 and value + tail < upper_bound
        print(f'r={str(r):>7s}  D={value:+.12f}  mesh_delta={discrepancy:.2e}  '
              f'series_tail<={tail:.2e}')
    print(f'analytic upper bound throughout the interval: {upper_bound:.12f}')


if __name__ == '__main__':
    check_transports()
    check_coefficients()
