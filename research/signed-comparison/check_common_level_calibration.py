"""Numerical common-band matrix and the branch change used in its proof."""

from fractions import Fraction
from math import factorial, floor, fsum, log, sqrt

import numpy as np
from scipy.integrate import quad

from check_common_modulus import buchstab_pieces


SPACING = sqrt(2)
SITES = list(map(Fraction, ('2/3', '157/300', '313/600', '343/600',
                            '3/5', '361/600', '317/600')))


def derivatives(u, order, pieces):
    """Use the delay equation for higher derivatives on the sampled branches."""
    k = floor(u)
    if k <= 0:
        return [0.0] * (order + 1)
    result = [pieces[k](u)]
    if order:
        previous = derivatives(u - 1, order - 1, pieces)
        for power in range(1, order + 1):
            result.append((previous[power - 1] - power * result[-1]) / u)
    return result


def matrix(terms, pieces):
    columns = []
    for site in SITES:
        x = float(site)
        rows = [derivatives((1 + n * SPACING) * x, 6, pieces)
                for n in range(1, terms + 1)]
        columns.append([x**(r + 2) * fsum(row[r + 1] for row in rows)
                        for r in range(6)] + [1.0])
    return np.array(columns).T


def check_branch(pieces):
    for u in (3.01, 3.17, 3.64, 3.9):
        right = pieces[3](u)
        left_continued = (1 + log(u - 1)) / u
        change = quad(lambda v: log(v - 2) / (v - 1), 3, u,
                      epsabs=1e-14, epsrel=1e-14)[0] / u
        assert abs(right - left_continued - change) < 2e-14
    x_star = 3 / (1 + 3 * SPACING)
    print(f'isolated third-power branch crossing x={x_star:.12f}')


def check_high_power_jumps():
    # Compute derivative jumps on successive integer sites independently
    # from the factorial formula by the differentiated delay equation.
    jumps = {1: [Fraction((-1)**r * factorial(r)) for r in range(8)]}
    for site in range(2, 17):
        current = [Fraction(0)]
        for r in range(1, 8):
            current.append((jumps[site - 1][r - 1] - r * current[-1]) / site)
        jumps[site] = current
    assert jumps[8][:-1] == [0] * 7 and jumps[8][-1] == Fraction(1, factorial(8))
    assert jumps[16] == [0] * 8

    for k in (2, 5, 11):
        site = Fraction(8, 8 * k + 3)
        assert Fraction(1, k + 1) < site < Fraction(1, k)
        crossings = [(n, (n + 1) * site) for n in range(1, 2 * (8 * k + 3))
                     if ((n + 1) * site).denominator == 1]
        assert crossings == [(8 * k + 2, 8), (16 * k + 5, 16)]
        first = crossings[0][0]
        row_jumps = [site**(r + 2) * (1 + first)**(6 - r) * jumps[8][7]
                     for r in range(6)]
        assert all(value > 0 for value in row_jumps)
        print(f'k={k}: exact first crossing n={first}, x={site}; '
              'six nonzero triangular row jumps')


if __name__ == '__main__':
    last = floor((1 + 28 * SPACING) * float(max(SITES)))
    coarse_pieces = buchstab_pieces(last, 0.19)
    fine_pieces = buchstab_pieces(last, 0.047)
    check_branch(fine_pieces)
    check_high_power_jumps()
    rough = matrix(22, coarse_pieces)
    precise = matrix(28, fine_pieces)
    scale = np.max(np.abs(precise), axis=1)
    normalized = precise / scale[:, None]
    sigma_min = np.linalg.svd(normalized, compute_uv=False)[-1]
    discrepancy = np.linalg.norm((rough - precise) / scale[:, None], ord=2)
    rhs = np.zeros(7)
    rhs[-1] = 1
    weights = np.linalg.solve(normalized, rhs)
    assert discrepancy < 1e-9 and sigma_min > 1e-5
    assert np.max(np.abs(normalized @ weights - rhs)) < 2e-13
    print('sample sites:', ', '.join(str(x) for x in SITES))
    print(f'row-normalized smallest singular value {sigma_min:.8e}; '
          f'mesh/order comparison {discrepancy:.2e}')
    print('limiting weights:', ', '.join(f'{v:+.7f}' for v in weights))
    print(f'sum of absolute limiting weights {sum(abs(weights)):.7f}')
