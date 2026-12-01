"""Verify RationalSpline.md with exact coefficients and an 85-digit residue check."""

from fractions import Fraction
from math import comb, factorial, prod

import mpmath as mp


A = Fraction(33, 32)
ORDER = 15
KNOTS = [A**r for r in range(-ORDER, 1)]


def q(s):
    return s**2 * (s - Fraction(1, 2)) * (s - 1)**2


def spline_pieces():
    # shift[d] is the coefficient of S^d in the dilation polynomial.
    shift = [Fraction(1)]
    for j in range(1, ORDER + 1):
        shifted = [Fraction(0)] + [-A**j * x for x in shift]
        shift = [x + y for x, y in zip(shift + [Fraction(0)], shifted)]

    monomials = [Fraction(0)] + [
        Fraction((-1)**(ORDER-k) * comb(ORDER-1, k-1), factorial(ORDER-1)) * q(-k)
        for k in range(1, ORDER + 1)
    ]
    running = [Fraction(0)] * (ORDER + 1)
    pieces = []
    for d, coefficient in enumerate(shift):
        running = [
            value + coefficient * monomials[k] * A**((ORDER-d)*k)
            for k, value in enumerate(running)
        ]
        if d < ORDER:
            pieces.append(running)
    assert not any(running), "polynomial on the upper exterior interval"
    return pieces


def derivative_value(coefficients, x, order):
    return sum(coefficient * (factorial(k) // factorial(k-order)) * x**(k-order)
               for k, coefficient in enumerate(coefficients) if k >= order)


def check_knots(pieces):
    zero = [Fraction(0)] * (ORDER + 1)
    for x, left, right in zip(KNOTS, [zero] + pieces, pieces + [zero]):
        for j in range(9):
            assert derivative_value(left, x, j) == derivative_value(right, x, j)
    assert A**16 < 2


def exact_moment(pieces, twice_s):
    # A real half-integer exponent at a knot belongs to Q(sqrt(A)).
    # Keep the rational and sqrt(A) coefficients separately.
    out = [Fraction(0), Fraction(0)]
    for i, coefficients in enumerate(pieces):
        for k in range(1, ORDER + 1):
            exponent = Fraction(twice_s, 2) + k
            for power, sign in ((i-ORDER, -1), (i+1-ORDER, 1)):
                whole, parity = divmod(power * (twice_s + 2*k), 2)
                out[parity] += sign * coefficients[k] * A**whole / exponent
    return tuple(out)


def check_moments(pieces):
    for twice_s in (0, 1, 2):
        assert exact_moment(pieces, twice_s) == (0, 0)
    for s in (2, 3):
        expected = q(s) * A**(-ORDER*s) * prod(
            (A**(s+j)-1) / (s+j) for j in range(1, ORDER+1))
        assert expected > 0 and exact_moment(pieces, 2*s) == (expected, 0)


def mp_fraction(x):
    return mp.mpf(x.numerator) / x.denominator


def complex_moment(pieces, s):
    terms = []
    for left, right, coefficients in zip(KNOTS, KNOTS[1:], pieces):
        lo, hi = mp_fraction(left), mp_fraction(right)
        for k in range(1, ORDER+1):
            t = s + k
            terms.append(mp_fraction(coefficients[k]) * (hi**t - lo**t) / t)
    return mp.fsum(terms)


def product_moment(s):
    a = mp_fraction(A)
    polynomial = s*s * (s-mp.mpf("0.5")) * (s-1)**2
    return polynomial * a**(-ORDER*s) * mp.fprod(
        (mp.expm1((s+j)*mp.log(a)) / (s+j) if s+j else mp.log(a))
        for j in range(1, ORDER+1))


def check_real_place(pieces):
    mp.mp.dps = 85
    n = 7
    d = mp.mpf(1) / n
    terms = []
    for left, right, coefficients in zip(KNOTS, KNOTS[1:], pieces):
        lo, hi = mp_fraction(left), mp_fraction(right)
        # Integrals of u^j/(u^2 - d^2) on this spline interval.
        integrals = [
            mp.log((hi-d)*(lo+d)/((hi+d)*(lo-d))) / (2*d),
            mp.log((hi**2-d**2)/(lo**2-d**2)) / 2,
        ]
        for j in range(2, ORDER+2):
            integrals.append((hi**(j-1)-lo**(j-1))/(j-1) + d**2*integrals[j-2])
        terms.extend(mp_fraction(coefficients[k]) * integrals[k+1] for k in range(1, ORDER+1))
    direct = mp.fsum(terms) / mp.sqrt(n)
    series = mp.fsum(d**(2*j) * product_moment(mp.mpf(-2*j)) for j in range(1, 72)) / mp.sqrt(n)
    rel = abs(direct/series-1)
    assert direct < 0 and rel < mp.mpf("1e-53")
    print("real-place term at n=7", mp.nstr(direct, 12), "relative error", mp.nstr(rel, 4))


def check_residue(pieces):
    mp.mp.dps = 85
    rho = mp.zetazero(1)
    by_pieces = complex_moment(pieces, rho)
    rel = abs(by_pieces / product_moment(rho)-1)
    assert rel < mp.mpf("1e-56")
    eps = mp.mpf("1e-27")
    z = rho + eps
    signed = -eps * mp.zeta(z, derivative=1) / mp.zeta(z) * product_moment(z) / by_pieces
    assert abs(signed + 1) < mp.mpf("1e-24")
    print("first-zero Mellin magnitude", mp.nstr(abs(by_pieces), 12))
    print("relative transform error", mp.nstr(rel, 4))
    print("signed residue ratio", mp.nstr(signed, 12), "error", mp.nstr(abs(signed+1), 4))


if __name__ == "__main__":
    pieces = spline_pieces()
    check_knots(pieces)
    check_moments(pieces)
    print("16 knots match through order 8; five exact Mellin checks passed")
    check_real_place(pieces)
    check_residue(pieces)
