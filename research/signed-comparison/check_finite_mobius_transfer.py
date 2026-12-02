"""Exact coefficient and negative prime-power support checks for the finite inverse."""

from math import gcd, isqrt, prod


def primes_through(limit):
    return [n for n in range(2, limit + 1)
            if all(n % f for f in range(2, isqrt(n) + 1))]


def mobius(n):
    parity = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            parity = -parity
        p += 1
    return -parity if n > 1 else parity


def check(y_sieve, cutoff, limit):
    bases = primes_through(y_sieve)
    modulus = prod(bases)
    # Count the exact integer coefficients, removing the common factor 1/sqrt(m).
    direct = [0] * (limit + 1)
    for d in range(1, cutoff + 1):
        if gcd(d, modulus) == 1:
            for n in range(1, limit // d + 1):
                if gcd(n, modulus) == 1:
                    direct[d * n] += mobius(d)
    direct[1] -= 1
    divisors = [0] * (limit + 1)
    for m in range(cutoff + 1, limit + 1):
        if gcd(m, modulus) == 1:
            divisors[m] = sum(mobius(d) for d in range(1, cutoff + 1) if m % d == 0)
    assert direct == divisors
    assert direct[:cutoff + 1] == [0] * (cutoff + 1)
    assert any(direct[cutoff + 1:])

    # Model exp(y+B) by the integer outer radius 2. A negative sample at p^j
    # involves m < 2*p^j. Check also 2*p^j = D, where the endpoint stays closed.
    outer_radius = 2
    checked = 0
    endpoints = 0
    for p in bases:
        power = p
        while outer_radius * power <= cutoff:
            assert all(v == 0 for v in direct[1:outer_radius * power + 1])
            checked += 1
            endpoints += int(outer_radius * power == cutoff)
            power *= p
    return checked, endpoints


if __name__ == '__main__':
    cases = ((3, 54), (5, 50), (7, 98), (11, 128), (13, 197))
    sample_count = boundary_count = 0
    for y, d in cases:
        samples, boundaries = check(y, d, 7 * d)
        sample_count += samples
        boundary_count += boundaries
    assert boundary_count >= 4
    print(f'{len(cases)} exact convolutions; {sample_count} vanishing prime-power '
          f'samples, including {boundary_count} right-closed boundaries')
