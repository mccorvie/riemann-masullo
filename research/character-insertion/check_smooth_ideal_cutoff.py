"""Gaussian ideal cutoff and its paired continuum at a tilted point and at the pole."""

from math import isqrt

import mpmath as mp


def ideal_counts(limit):
    # One representative x+iy per orbit under the four Gaussian units.
    counts = [0] * (limit + 1)
    for x in range(1, isqrt(limit) + 1):
        for y in range(isqrt(limit - x*x) + 1):
            counts[x*x + y*y] += 1
    return counts


def taper(u):
    if u <= mp.mpf('0.5'):
        return mp.mpf(1)
    if u >= 1:
        return mp.mpf(0)
    x = 2*u-1
    return 1/(1 + mp.exp(1/(1-x) - 1/x))


def hecke_value(q):
    return mp.zeta(q) * mp.dirichlet(q, [0, 1, 0, -1])


def main():
    mp.mp.dps = 45
    scales = [64, 256, 1024, 4096, 16384]
    counts = ideal_counts(scales[-1])
    q = mp.mpf(1)/8
    kappa = mp.pi/4
    half = mp.mpf('0.5')
    integration = [half, mp.mpf('0.65'), mp.mpf('0.75'), mp.mpf('0.85'), 1]
    mellin = half**(1-q)/(1-q) + mp.quad(lambda u: taper(u)*u**(-q), integration)
    finite_part_psi = mp.log(half) + mp.quad(lambda u: taper(u)/u, integration)
    finite_part_hecke = kappa*mp.euler + mp.dirichlet(1, [0, 1, 0, -1], derivative=1)
    tilt_target = hecke_value(q)
    print('M       |tilted error|        |finite-part error at q=1|')
    for scale in scales:
        tilted = mp.mpf(0)
        at_pole = mp.mpf(0)
        for n in range(1, scale+1):
            if counts[n]:
                coefficient = counts[n] * taper(mp.mpf(n)/scale)
                tilted += coefficient * mp.power(n, -q)
                at_pole += coefficient / n
        tilt_error = abs(tilted - kappa*scale**(1-q)*mellin - tilt_target)
        pole_error = abs(at_pole - kappa*(mp.log(scale)+finite_part_psi) - finite_part_hecke)
        print(f'{scale:5}   {float(tilt_error):17.9g}     {float(pole_error):17.9g}')
    assert tilt_error < mp.mpf('1e-5') and pole_error < mp.mpf('1e-9')


if __name__ == '__main__':
    main()
