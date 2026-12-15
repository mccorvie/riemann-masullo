"""Check the cluster lift, multiple jets and a signed matrix observation.

Run with a uv-managed Python 3.12 or newer. Only the standard library is used.
"""

import cmath
import math


def gauss_nodes(order=16):
    nodes = []
    for j in range(1, 1 + order // 2):
        x = math.cos(math.pi * (j - 0.25) / (order + 0.5))
        for _ in range(12):
            older, previous = 1.0, x
            for k in range(2, order + 1):
                older, previous = previous, ((2 * k - 1) * x * previous - (k - 1) * older) / k
            derivative = order * (x * previous - older) / (x * x - 1.0)
            step = previous / derivative
            x -= step
            if abs(step) < 2e-16:
                break
        weight = 2.0 / ((1.0 - x * x) * derivative * derivative)
        nodes.extend([(-x, weight), (x, weight)])
    return nodes


def rectangle(x0, x1, y0, y1):
    vertices = [complex(x0, y0), complex(x1, y0), complex(x1, y1), complex(x0, y1)]
    nodes = gauss_nodes()
    contour = []
    for start, end in zip(vertices, vertices[1:] + vertices[:1]):
        count = math.ceil(abs(end - start) / 0.18)
        edge = (end - start) / count
        for section in range(count):
            center = start + (section + 0.5) * edge
            for x, weight in nodes:
                contour.append((center + x * edge / 2, weight * edge / (4j * math.pi)))
    return contour


def cluster_lift(divisor, target, contour, box):
    weighted = [(w, dw * target(w) / divisor(w)) for w, dw in contour]
    x0, x1, y0, y1 = box

    def lift(z):
        value = divisor(z) * sum(c * cmath.exp((z - w) ** 2) / (z - w) for w, c in weighted)
        if x0 < z.real < x1 and y0 < z.imag < y1:
            value += target(z)
        return value

    return lift


def divided_difference_lift(divisor, target, contour, z):
    dz = divisor(z)
    total = 0j
    for w, dw in contour:
        denominator = divisor(w)
        difference = (dz - denominator) / (z - w)
        total += dw * target(w) * cmath.exp((z - w) ** 2) * difference / denominator
    return total


def first_derivative(function, z, radius=0.04):
    total = 0j
    for j in range(64):
        unit = cmath.exp((2j * math.pi * j) / 64)
        total += function(z + radius * unit) / unit
    return total / (64 * radius)


def check(name, error, tolerance):
    print(f"{name:39s} {error:.3e}  (limit {tolerance:.1e})")
    if not error < tolerance:
        raise AssertionError(name)


def pole_cleared_zeta(z):
    # (s-1) zeta(s), s=1/2+z, by Euler--Maclaurin on the tail n >= 64.
    s = 0.5 + z
    n = 64
    tail_start = cmath.exp(-s * math.log(n))
    finite_sum = sum(cmath.exp(-s * math.log(k)) for k in range(1, n))
    bernoulli = (1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510)
    total = finite_sum + tail_start / 2
    factorial_power = s
    for k, b in enumerate(bernoulli, 1):
        total += b / math.factorial(2 * k) * factorial_power * tail_start * n ** (1 - 2 * k)
        factorial_power *= (s + 2 * k - 1) * (s + 2 * k)
    return (s - 1) * total + n * tail_start


def zeta_check():
    first = 14.134725141734694j
    second = 21.022039638771555j
    divisor = pole_cleared_zeta
    target = lambda z: cmath.exp((0.02 + 0.03j) * z) * (1.0 + 0.2j * z)
    box = (-0.44, 0.44, first.imag - 0.68, first.imag + 0.72)
    contour = rectangle(*box)
    lift = cluster_lift(divisor, target, contour, box)
    slope = first_derivative(divisor, first)
    # Evaluate strictly inside and outside the rectangle, away from its boundary.
    sites = [first + u for u in (0.14 + 0.10j, -0.2j, 0.62 + 0.12j, -0.7 - 0.1j)]
    errors = []
    for z in sites:
        residue = divisor(z) * target(first) * cmath.exp((z - first) ** 2) / (slope * (z - first))
        errors.append(abs(lift(z) - residue))
    check("pole-cleared zeta root residuals", max(abs(divisor(w)) for w in (first, second)), 3e-12)
    check("zeta lift against one-root residue", max(errors), 3e-10)
    direct = max(abs(divided_difference_lift(divisor, target, contour, z) - lift(z)) for z in sites)
    check("entire divided difference vs. split", direct, 3e-10)
    zero_data = lambda w: divisor(w) * target(w)
    cancelled = max(abs(divided_difference_lift(divisor, zero_data, contour, z)) for z in sites)
    check("vanishing block on divisible input", cancelled, 3e-10)
    check("selected zeta value reproduced", abs(lift(first) - target(first)), 3e-12)
    check("unselected zeta value suppressed", abs(lift(second)), 1e-25)


def confluent_check():
    root, separation, omitted = 0.05 + 0.03j, 0.065, 0.71 + 0.36j
    nearby = root + separation
    divisor = lambda z: (z - root) ** 2 * (z - nearby) * (z - omitted)
    target = lambda z: cmath.exp((0.3 + 0.4j) * z) * (1 + z)
    box = (-0.35, 0.41, -0.31, 0.39)
    lift = cluster_lift(divisor, target, rectangle(*box), box)
    # Independent quadratic Hermite interpolant at [root, root, nearby].
    errors = []
    for z in [0.19 + 0.15j, 0.16 - 0.11j, 0.57 + 0.09j, -0.52 - 0.18j]:
        function = lambda w: cmath.exp((z - w) ** 2) * target(w) / (w - omitted)
        value = function(root)
        slope = value * (-2 * (z - root) + 0.3 + 0.4j + 1 / (1 + root) - 1 / (root - omitted))
        quadratic = (function(nearby) - value - separation * slope) / separation ** 2
        interpolated = (z - omitted) * (value + (z - root) * (slope + (z - root) * quadratic))
        errors.append(abs(lift(z) - interpolated))
    check("cluster vs. Hermite interpolation", max(errors), 3e-10)
    check("confluent first derivative", abs(first_derivative(lift, root) - first_derivative(target, root)), 3e-11)


def product(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        p = max(range(j, n), key=lambda i: abs(rows[i][j]))
        rows[j], rows[p] = rows[p], rows[j]
        pivot = rows[j][j]
        rows[j] = [x / pivot for x in rows[j]]
        for i in range(n):
            if i != j:
                factor = rows[i][j]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def matrix_check():
    root, omitted = 0.05 + 0.03j, 0.71 + 0.36j
    change = [[1, 0.7j, 1.3], [0, 1, -0.4j], [0, 0, 1]]
    undo = inverse(change)
    jordan = [[root, 1, 0], [0, root, 0], [0, 0, omitted]]
    generator = product(product(change, jordan), undo)
    observation = [[1.1, -0.4j, 1.2], [0.8j, -0.7, 0.2], [-0.6, 1.4, 2]]
    target = lambda z: (1 + z) * cmath.exp(z)
    slope = (2 + root) * cmath.exp(root)
    block = [[target(root), slope, 0], [0, target(root), 0], [0, 0, 0]]
    exact = product(product(change, block), undo)

    def observed(matrix):
        return sum(matrix[i][j] * observation[j][i] for i in range(3) for j in range(3))

    computed = 0j
    for w, dw in rectangle(-0.35, 0.41, -0.31, 0.39):
        resolvent = inverse([[(w if i == j else 0) - generator[i][j] for j in range(3)] for i in range(3)])
        computed += dw * target(w) * observed(resolvent)
    check("signed nonnormal trace vs. Jordan block", abs(computed - observed(exact)), 3e-11)
    diag_only = sum(exact[i][i] * observation[i][i] for i in range(3))
    print(f"signed trace                            {computed.real:+.8f}{computed.imag:+.8f}i")
    if abs(computed - diag_only) < 0.5:
        raise AssertionError("observation did not probe off-diagonal entries")


if __name__ == "__main__":
    zeta_check()
    confluent_check()
    matrix_check()
