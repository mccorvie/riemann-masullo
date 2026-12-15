"""Check the positive-order native polar-free trace identity in a finite model.

Use NumPy and the adjacent prime_boundary_check.py. The real half-line polar
row is sampled on one finite interval, and convolution is periodic. This
tests the finite operator identity, including the moving weighted projection;
it does not test either continuum convergence or the rate of decay in Y/T.
"""
import math
import numpy as np

from prime_boundary_check import tate


def physical_masks(x, T):
    radius = math.exp(T)
    epsilon = 1 / (1 + radius)
    spatial_radii = ((0.7, radius), (0.3, radius - epsilon))
    reflected_radii = ((0.4, math.sqrt(radius)), (0.6, math.sqrt(radius) - epsilon))
    rho = sum(prob * (abs(x) <= math.log(r)) for prob, r in spatial_radii)
    gamma = sum(prob * (x >= -math.log(r)) for prob, r in reflected_radii)
    return rho, gamma


def native_model(primes):
    n, dx, T = 57, 0.12, 1.23
    x = (np.arange(n) - n // 2) * dx
    xi = 2 * np.pi * np.fft.fftfreq(n, d=dx)
    # The Fourier convention has positive exponent. tate is the symbol of U*.
    transform = np.exp(1j * xi[:, None] * x) / math.sqrt(n)
    ustar = transform.conj().T @ np.diag([tate(t, primes) for t in xi]) @ transform
    u = ustar.conj().T
    rho, gamma = physical_masks(x, T)
    assert np.any((rho > 0) & (rho < 1)) and np.any((gamma > 0) & (gamma < 1))
    band = x >= -T / 2
    assert np.all(gamma[~band] == 0)
    unit_row = np.where(band, np.exp(-(x + T / 2) / 2), 0)
    unit_row /= np.linalg.norm(unit_row)
    qe = np.eye(n) - np.outer(unit_row, unit_row)

    # These columns span the native polar-free band as an actual subspace,
    # before any choice of metric. QR here only constructs the moment nullspace.
    null = np.linalg.qr(unit_row[band, None], mode='complete')[0][:, 1:]
    basis = ustar[:, band] @ null
    # Separate defining equations for the same subspace (below-edge and polar).
    constraints = np.vstack((u[~band], unit_row @ u))
    assert np.linalg.norm(constraints @ basis) < 1e-12

    # Grid increments are absorbed into the sampled kernel coefficients.
    # h is a centered discrete second difference with both polar moments zero.
    h = {-2: 1.0, 0: -2 * math.cosh(dx), 2: 1.0}
    j = {-1: -0.13, 0: 0.6, 2: 0.29}
    lag = (np.arange(n)[:, None] - np.arange(n)[None, :]) % n

    def convolution(coefficients):
        values = np.zeros(n)
        for offset, weight in coefficients.items():
            values[offset % n] += weight
        return values[lag]

    k = {}
    for i, hi in h.items():
        for l, jl in j.items():
            k[i + l] = k.get(i + l, 0) + hi * jl
    # Direct trace uses k's coefficients and the ordered physical operators.
    A = rho[:, None] * (convolution(k) @ ustar @ (gamma[:, None] * u))
    flat = np.trace(basis.conj().T @ A @ basis)
    flat_row = ustar @ unit_row
    AQ0 = A - np.outer(A @ flat_row, flat_row.conj())
    assert abs(flat - np.trace(AQ0)) < 1e-12

    # Independent factorization by intermediate center. With c_j as columns,
    # q_j are the unweighted row representatives. Apply Q_e on the reflected
    # side before U*, exactly where the polar component is removed.
    columns = rho[:, None] * (ustar @ convolution(h))
    flat_rows = ustar @ qe @ (gamma[:, None] * convolution(j).conj().T)
    assert np.linalg.norm(AQ0 - columns @ flat_rows.conj().T) < 2e-12
    return x, basis, constraints, A, flat, columns, flat_rows


def check_order(model, order):
    x, basis, constraints, A, flat, columns, flat_rows = model
    weight = (1 + x*x) ** (order / 2)
    # Compute the actual restricted trace by solving its native Gram system.
    gram = basis.conj().T @ (weight[:, None] * basis)
    compressed = basis.conj().T @ (weight[:, None] * (A @ basis))
    native = np.trace(np.linalg.solve(gram, compressed))

    # Compute the native orthogonal complement independently from constraints.
    root = np.sqrt(weight)
    defects = np.linalg.qr((constraints / root[None, :]).conj().T)[0]
    weighted_columns = defects.conj().T @ (root[:, None] * columns)
    # The representing row in W is w^{-1} times its flat representative.
    weighted_rows = defects.conj().T @ (flat_rows / root[:, None])
    predicted = -np.vdot(weighted_rows, weighted_columns)
    measured = native - flat
    residual = abs(measured - predicted)
    assert residual < 5e-12
    if order == 0:
        assert abs(measured) < 1e-12
    else:
        assert abs(measured) > 1e-7
    return measured, residual


if __name__ == '__main__':
    for primes in ((), (2,), (2, 5)):
        model = native_model(primes)
        for order in (0, 1, 3):
            difference, error = check_order(model, order)
            assert abs(difference.imag) < 2e-12
            print(f'S={primes} s={order}: native-minus-flat={difference.real:+.8e}, '
                  f'projected row/column residual={error:.3e}')
