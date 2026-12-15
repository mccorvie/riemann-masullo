"""Check the interior and bounded-translation filters on the continuous prime average."""

from math import exp, factorial
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import roots_legendre


def buchstab_branches(last):
    """Return omega on each smooth unit interval, including both endpoint limits."""
    branches = [lambda u: np.zeros_like(u), lambda u: 1 / np.asarray(u)]
    for j in range(2, last + 1):
        previous = branches[j - 1]
        result = solve_ivp(
            lambda u, _: [previous(u - 1)],
            (j, j + 1),
            [j * previous(j)],
            method="DOP853",
            atol=2e-14,
            rtol=3e-14,
            max_step=0.25,
            dense_output=True,
        )
        assert result.success
        branches.append(lambda u, solution=result.sol: solution(u)[0] / u)
    return branches


def derivative(branches, cell, u, order):
    """Use the differentiated delay equation on the specified open branch."""
    if cell <= 0:
        return np.zeros_like(u, dtype=float)
    if order == 0:
        return branches[cell](u)
    value = derivative(branches, cell - 1, u - 1, order - 1)
    value -= order * derivative(branches, cell, u, order - 1)
    return value / u


def quadrature(order):
    nodes, weights = roots_legendre(order)
    return (nodes + 1) / 2, weights / 2


def compact_probe():
    nodes, weights = quadrature(100)
    v = 0.25 + nodes
    t = 2 * nodes - 1
    g = np.exp(-1 / (1 - t * t))
    dg = -4 * t * g / (1 - t * t) ** 2
    F = np.exp(v / 2) * (dg - g / 2)
    return v, weights * g, weights * F


def normalized_measurement(branches, ell, y, v, F_weights):
    """Integrate (8) before expanding at an integer or an interior point."""
    nodes, weights = quadrature(30)
    maximum = 45.0
    output = 0.0
    for d in range(1, len(branches)):
        # With these ell and y, only the integer d can be crossed.
        assert y + v[-1] < ell and y + v[0] - d * maximum > -ell
        crossing = np.minimum((y + v) / d, maximum)
        for cell, start, end in (
            (d, np.zeros_like(v), crossing),
            (d - 1, crossing, np.full_like(v, maximum)),
        ):
            width = end - start
            s = start[:, None] + width[:, None] * nodes
            argument = d + (y + v[:, None] - d * s) / ell
            values = derivative(branches, cell, argument.ravel(), 1).reshape(s.shape)
            output += F_weights @ (width * ((values * np.exp(-s)) @ weights))
    return output


def interior_estimates(branches, ell, v, F_weights):
    rows = []
    observations = []
    for ratio in (1 / 3, 2 / 3):
        B, B_prime, correction = 0.0, 0.0, 0.0
        for d in range(1, len(branches)):
            B += derivative(branches, d, d + ratio, 1)
            second = derivative(branches, d, d + ratio, 2)
            B_prime += second
            correction += d * second
        rows.append([B - correction / ell, B_prime])
        observations.append(normalized_measurement(branches, ell, ratio * ell, v, F_weights))
    fitted = np.linalg.solve(rows, observations)
    return fitted * [1, ell]


def bounded_estimates(branches, ell, v, F_weights):
    h = 2.0
    observations = np.array([
        normalized_measurement(branches, ell, i * h, v, F_weights) for i in range(4)
    ])
    # P0 and P1 use the shift-polynomial coefficients in increasing order.
    output = []
    for order in (0, 1):
        m = order + 2
        roots = [1.0] * (order + 1) + [exp(-h / d) for d in range(2, m)]
        coeff = np.polynomial.polynomial.polyfromroots(roots)
        denominator = (-m) ** order * (1 - 1 / m)
        denominator *= np.polynomial.polynomial.polyval(exp(-h / m), coeff)
        output.append(factorial(m) * ell**order * (coeff @ observations[:len(coeff)]) / denominator)
    return np.array(output)


def main():
    branches = buchstab_branches(15)
    for m in range(2, 7):
        for order in range(m):
            jump = derivative(branches, m, float(m), order)
            jump -= derivative(branches, m - 1, float(m), order)
            expected = 1 / factorial(m) if order == m - 1 else 0
            assert abs(jump - expected) < 2e-12
    v, g_weights, F_weights = compact_probe()
    mu = np.array([F_weights.sum(), F_weights @ v])
    exact = np.array([g_weights.sum(), g_weights @ np.exp(v / 6)])
    interior_errors, bounded_errors = [], []
    for ell in (2000, 4000, 8000):
        inside = np.abs(interior_estimates(branches, ell, v, F_weights) - mu)
        edge = np.abs(bounded_estimates(branches, ell, v, F_weights) - exact)
        print(f"log Y = {ell:4d}   |interior errors| = {inside}   |edge errors| = {edge}")
        interior_errors.append(inside)
        bounded_errors.append(edge)
    # At R=1 the two interior errors have orders ell^-2 and ell^-1.
    # A separate bounded-y difference filter has bias O(ell^-1) at each order.
    for earlier, later in zip(interior_errors, interior_errors[1:]):
        assert np.all(later < earlier * [0.28, 0.55])
    for earlier, later in zip(bounded_errors, bounded_errors[1:]):
        assert np.all(later < earlier * 0.57)
    print("Derivative jump checks and both fixed-order filter rates passed.")


if __name__ == "__main__":
    main()
