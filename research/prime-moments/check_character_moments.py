"""Check a quartic prime row, the square bias, and oriented multiplicity recovery."""

from math import factorial, isqrt, log

import mpmath as mp
import numpy as np


# The density is centered at 0.35 with dyadic box widths 0.5 * 2**(-j).
# Its compact support is [0.1, 0.6]. The proof allows any (A,B) containing it.
QUARTIC = (0, 1, 1j, -1j, -1)


def density_transform(z):
    value = mp.exp(mp.mpf('0.35') * z)
    for j in range(1, 56):
        argument = z * mp.mpf('0.5') / 2**(j + 1)
        if argument:
            value *= mp.sinh(argument) / argument
    return value


def seed_transform(z):
    return (mp.mpf('0.25') - z*z) * density_transform(z + 1)


def density_coefficients(z):
    value = np.exp(0.35 * z)
    for j in range(1, 52):
        argument = 0.5 * z / 2**(j + 1)
        factor = np.ones_like(z, dtype=complex)
        np.divide(np.sinh(argument), argument, out=factor, where=argument != 0)
        value *= factor
    return value


def physical_profiles(size=32768):
    """Invert the compact transforms on a physical grid of period one."""
    frequencies = -2j * np.pi * np.arange(size//2 + 1)
    h = (0.25 - frequencies**2) * density_coefficients(frequencies + 1)
    g = density_coefficients(frequencies)
    return (
        np.arange(size) / size,
        size * np.fft.irfft(h, n=size),
        size * np.fft.irfft(g, n=size),
    )


def primes_through(limit):
    flags = np.ones(limit + 1, dtype=bool)
    flags[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = False
    return np.flatnonzero(flags)


def compact_prime_row(grid, profile, rate, order, cutoff):
    width = 1 / len(grid)
    interior = (grid >= 0.1) & (grid <= 0.6)
    t, h = grid[interior], profile[interior]
    limit = int(np.exp(0.6 + cutoff))
    result = 0j
    for p in primes_through(limit):
        delay = log(p) - t
        density = rate**order * delay**(order-1) * np.exp(-rate*delay) / factorial(order-1)
        row = width * np.sum(h * density * (delay <= cutoff))
        result += QUARTIC[p % 5] * log(p) / np.sqrt(p) * row
    return result, limit


def euler_prime_moment(rate, order):
    """Mobius-invert -L'/L on Re s > 1, including the imprimitive powers."""
    mobius = {1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1}

    def prime_series(z):
        result = mp.mpc(0)
        for k, mu in mobius.items():
            character = [value**k for value in QUARTIC]
            s = k * (z + mp.mpf('0.5'))
            result -= mu * mp.dirichlet(s, character, 1) / mp.dirichlet(s, character)
        return result

    degree = order - 1
    derivative = mp.diff(lambda z: seed_transform(z) * prime_series(z), rate, degree)
    return (-1)**degree * rate**order * derivative / factorial(degree)


def check_square_rows(grid, base_density):
    # The square calculation works for every compact seed. Take g itself,
    # whose exact integral is one, to avoid numerical differentiation.
    scale = 1_000_000
    primes = primes_through(int(scale * np.exp(0.3)))
    primes = primes[primes >= scale * np.exp(0.05)]
    weights = np.log(primes) / primes * np.interp(2*np.log(primes/scale), grid, base_density)
    chi = np.asarray(QUARTIC)[primes % 5]
    quadratic_square = np.sum(chi**4 * weights).real
    quartic_square = np.sum(chi**2 * weights).real
    print(f'square row at R={scale}, mass-one test: quadratic={quadratic_square:.9f} '
          f'(limit 1/2), quartic={quartic_square:.9f} (limit 0)')
    assert abs(quadratic_square - 0.5) < 0.01 and abs(quartic_square) < 0.01


def check_divisor_projection():
    # Synthetic sites enforce w -> -conj(w) and include an absent dual site.
    m = {
        mp.mpc('0.31'): 2, mp.mpc('-0.31'): 2, mp.mpc(0): 2,
        mp.mpc('0.17', '1.3'): 3, mp.mpc('-0.17', '1.3'): 3,
        mp.mpc('0.17', '-1.3'): 1, mp.mpc('-0.17', '-1.3'): 1,
        mp.mpc(0, '1.8'): 4,
    }
    sites = sorted(set(m) | {mp.conj(w) for w in m}, key=lambda w: (w.real, w.imag))
    weight = {w: mp.exp(-mp.mpf('1.63')*w) * seed_transform(w)/(1+w) for w in sites}

    def spectral_sample(t):
        return mp.re((1+1j) * sum(n * weight[w] * mp.exp(w*t) for w, n in m.items()))

    times = [mp.mpf('0.45') * j for j in range(len(sites))]
    design = mp.matrix([[mp.exp(w*t) for w in sites] for t in times])
    coefficients = mp.lu_solve(design, mp.matrix([spectral_sample(t) for t in times]))
    error = max(abs((u/weight[w]).real + (u/weight[w]).imag - m.get(w, 0))
                for w, u in zip(sites, coefficients))
    real_site = mp.mpf('0.31')
    leading_error = abs(mp.exp(-real_site*240) * spectral_sample(240) - 2*weight[real_site])
    print(f'finite divisor: {len(sites)} sites, largest oriented-order error={float(error):.3g}, '
          f'positive real-pole coefficient error at t=240 is {float(leading_error):.3g}')
    assert error < mp.mpf('1e-25') and leading_error < mp.mpf('1e-11')


if __name__ == '__main__':
    mp.mp.dps = 44
    grid, seed, base_density = physical_profiles()
    compact, limit = compact_prime_row(grid, seed, rate=8, order=4, cutoff=6)
    euler = complex(euler_prime_moment(rate=8, order=4))
    error = abs(compact - euler)
    print(f'quartic mod 5, N=4, b=8, p<={limit}: compact={compact:.13g}, '
          f'Euler={euler:.13g}, abs_error={error:.3g}')
    print(f'projected rows: chi={((1+1j)*compact).real:.12g}, '
          f'dual={((1+1j)*compact.conjugate()).real:.12g}')
    assert abs(compact.imag) > 1e-3 and error < 2e-9
    check_square_rows(grid, base_density)
    check_divisor_projection()
