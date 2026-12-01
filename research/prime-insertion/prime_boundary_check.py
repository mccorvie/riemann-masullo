"""Nonperiodic checks of a prime insertion across a reflected radius cutoff.

Exact rational fiber entries, the prime-power trace with a compact spline probe,
and a finite-frequency comparison with the full rational Tate phase. Standard
library only. The Fourier check restricts the two integral variables to a real
interval; neither log position nor the half-line cutoff is periodized.
"""
import cmath
import math
from fractions import Fraction

BOX_WIDTH = 0.25
SPLINE_ORDER = 8
TRANSLATION = 0.17


def exact_block_check(p):
    """Compare V P V* directly to the rank-two block over Q(sqrt(p))."""
    q = Fraction(1, p)
    b = 1 - q
    count = 0
    for row in range(-12, 6):
        for col in range(-12, 6):
            # Divide each entry by a^|row-col| with a=1/sqrt(p).
            # In this normalization, every term is rational.
            top = max(row, col)
            end = max(0, top) + 4

            def coefficient(lag):
                # v_lag / a^lag, including v_(-1) = -a.
                return 0 if lag < -1 else (-q if lag == -1 else b)

            direct = sum(coefficient(h - row) * coefficient(h - col) * q ** (h - top)
                         for h in range(end))
            direct += b * q ** (end - top)  # exact infinite geometric tail
            if row == col and row >= 0:
                direct -= 1
            if row == col == 0:
                block = -q
            elif top == 0:
                block = b
            elif top < 0:
                block = b * q ** (-top)
            else:
                block = 0
            assert direct == block, (p, row, col, direct, block)
            count += 1
    return count


def sinc(x):
    return math.sin(x) / x if x else 1.0


def spline_kernel(t):
    """Derivative plus one half of the translated eightfold box density."""
    x = (t - TRANSLATION) / BOX_WIDTH + SPLINE_ORDER / 2
    if not 0 < x < SPLINE_ORDER:
        return 0.0

    def derivative(order):
        degree = SPLINE_ORDER - 1 - order
        return math.fsum((-1) ** j * math.comb(SPLINE_ORDER, j) * (x - j) ** degree
                         for j in range(math.ceil(x))) / (
                             math.factorial(degree) * BOX_WIDTH ** (1 + order))

    return derivative(1) + 0.5 * derivative(0)


def symbol(x):
    return ((0.5 - 1j * x) * cmath.exp(1j * TRANSLATION * x)
            * sinc(BOX_WIDTH * x / 2) ** SPLINE_ORDER)


def unwindowed_check(p):
    """Independent diagonal Fourier integration versus a finite orbital sum."""
    a = p ** -0.5
    u = math.log(p)
    last_lag = math.ceil((SPLINE_ORDER * BOX_WIDTH / 2 + abs(TRANSLATION)) / u)
    orbital = u * math.fsum(a ** n * (spline_kernel(n * u) + spline_kernel(-n * u))
                            for n in range(1, last_lag + 1))
    limit, intervals = 256, 16384

    def quadrature(n):
        step = limit / n

        def integrand(j):
            x = j * step
            phase = a * cmath.exp(1j * x * u)
            return symbol(x).real * 2 * u * (phase / (1 - phase)).real / math.pi

        interior = math.fsum((4 if j % 2 else 2) * integrand(j) for j in range(1, n))
        return step * (integrand(0) + interior + integrand(n)) / 3

    value = quadrature(intervals)
    refined = quadrature(2 * intervals)
    # Absolute bound on the discarded frequency tail of the continuous integral.
    tail = (2 * u * a / ((1 - a) * math.pi) * (2 / BOX_WIDTH) ** SPLINE_ORDER
            * (limit ** (2 - SPLINE_ORDER) / (SPLINE_ORDER - 2)
               + 0.5 * limit ** (1 - SPLINE_ORDER) / (SPLINE_ORDER - 1)))
    assert abs(refined - orbital) < tail + 1e-10
    assert abs(value - refined) < 1e-10
    return orbital, abs(refined - orbital), tail


def tate(x, primes):
    """Even real Gaussian factor times the unramified local ratios."""
    z = 0.25 + 0.5j * x
    w = z + 12
    # Log gamma via Stirling after recurrence to Re z > 12.
    coeffs = (1/12, -1/360, 1/1260, -1/1680, 1/1188, -691/360360)
    log_gamma = ((w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2 * math.pi)
                 + sum(c / w ** (2*j+1) for j, c in enumerate(coeffs))
                 - sum(cmath.log(z + j) for j in range(12)))
    out = cmath.exp(1j * (2 * log_gamma.imag - x * math.log(math.pi)))
    for p in primes:
        term = 1 - p ** (-0.5) * cmath.exp(1j * x * math.log(p))
        out *= term / term.conjugate()
    return out


def masked_check(p, old_primes, n):
    """Compare independent kernels with both physical masks and the old phase."""
    a, u = p ** -0.5, math.log(p)
    b = 1 - a*a
    T, cutoff = 2.6, 11.0
    radius = math.exp(T)
    epsilon = 1 / (1 + radius)
    # Two independent probability laws on the prescribed radius intervals.
    spatial = ((0.7, T), (0.3, math.log(radius - epsilon)))
    edges = ((0.4, -T/2), (0.6, -math.log(math.sqrt(radius) - 0.8 * epsilon)))
    step = 2 * cutoff / n
    freq = [-cutoff + (i + 0.5) * step for i in range(n)]
    k = [symbol(x) for x in freq]
    old = [tate(x, old_primes) for x in freq]
    prime, vector, diagonal = [], [], []
    for x in freq:
        e = cmath.exp(1j * u * x)
        prime.append((1 - a*e) / (1 - a*e.conjugate()))
        vector.append(math.sqrt(b) * e.conjugate() / (1 - a*e.conjugate()))
        diagonal.append(2 * u * (a*e / (1-a*e)).real)

    # eta minus xi is step * (j-i), so both exact mask transforms can be cached.
    mask = {}
    for lag in range(-n+1, n):
        d = step * lag
        rho = sum(w * 2*r*sinc(r*d) for w, r in spatial)
        gamma_edge = sum(w * cmath.exp(1j * y*d) for w, y in edges)
        slab = u * cmath.exp(0.5j * u*d) * sinc(0.5 * u*d)
        mask[lag] = rho * gamma_edge, slab

    direct_rows, block_rows = [], []
    largest = 0.0
    for i in range(n):
        direct_sum, block_sum = 0j, 0j
        for j in range(n):
            lag = j - i
            law, slab = mask[lag]
            # Difference of the half-line Fourier kernels. Its Dirac term
            # cancels, and the removable diagonal is i v' conj(v).
            direct = (1j * (prime[j]*prime[i].conjugate()-1) / (step * lag)
                      if lag else diagonal[j])
            rank_two = slab * (
                -a*a + a*math.sqrt(b)*(vector[j] + vector[i].conjugate())
                + a*a*vector[j]*vector[i].conjugate())
            largest = max(largest, abs(direct - rank_two))
            common = law * k[j] * old[j] * old[i].conjugate()
            direct_sum += common * direct
            block_sum += common * rank_two
        direct_rows.append(direct_sum)
        block_rows.append(block_sum)
    scale = (step / (2 * math.pi)) ** 2

    def integrate(rows):
        return scale * complex(math.fsum(z.real for z in rows),
                               math.fsum(z.imag for z in rows))

    direct = integrate(direct_rows)
    block = integrate(block_rows)
    assert abs(direct.imag) < 1e-11
    assert largest < 2e-11 and abs(direct-block) < 1e-11
    return direct.real, abs(direct - block), largest


if __name__ == '__main__':
    for prime in (2, 3, 5, 11):
        count = exact_block_check(prime)
        orbital, error, tail = unwindowed_check(prime)
        print(f'p={prime}: {count} exact entries, orbital={orbital:+.9g}, '
              f'Fourier error={error:.3e}, omitted-tail bound={tail:.3e}')
    for prime, old in ((2, ()), (5, (2, 3))):
        coarse, _, _ = masked_check(prime, old, 111)
        fine, error, largest = masked_check(prime, old, 221)
        print(f'p={prime}, previous={old}: finite-band trace={fine:+.9g}, '
              f'kernel error={largest:.3e}, trace difference={error:.3e}, '
              f'midpoint refinement={abs(fine-coarse):.3e}')
