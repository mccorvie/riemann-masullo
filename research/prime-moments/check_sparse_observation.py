"""Finite checks for SparseObservation.md. Requires numpy and scipy."""
import numpy as np
from scipy.special import roots_legendre


def rule(order):
    nodes, weights = roots_legendre(order)
    return (1 + nodes) / 2, weights / 2


def unit_integral(mode):
    return np.expm1(mode) / mode if mode else 1.0


def main():
    # At integer translates the sine mode cancels exactly. Check both signs
    # using a positive rule and independent analytic half-period integrals.
    freq = 2 * np.pi
    slope = 0.23
    mode = slope + 1j * freq
    half = np.expm1(mode / 2) / mode
    exact = np.array([half.imag, -(np.exp(mode / 2) * half).imag])
    nodes, weights = rule(256)
    obs = np.exp(slope * nodes) * np.sin(freq * nodes)
    masses = [weights @ np.maximum(sign * obs, 0) for sign in (1, -1)]
    assert np.max(np.abs(exact - masses)) < 2e-5
    assert min(masses) > 0.3

    # The proof applies quadrature to the signed analytic mode. It does
    # not assume exponential quadrature convergence for its positive part.
    largest_error = 0.0
    for order in (12, 32, 64, 192):
        nodes, weights = rule(order)
        assert min(weights) > 0 and abs(sum(weights) - 1) < 1e-14
        for mode in (0, 0.23 + 1j * order / 8, -0.41 - 1j * order / 8):
            err = abs(weights @ np.exp(mode * nodes) - unit_integral(mode))
            largest_error = max(largest_error, err)
    assert largest_error < 3e-13
    print(f"largest complex quadrature error {largest_error:.3g}")
    print(f"sampled positive and negative masses {masses[0]:.9f}, {masses[1]:.9f}")
    print(f"largest half-period mass error {np.max(np.abs(exact - masses)):.3g}")


if __name__ == "__main__":
    main()
