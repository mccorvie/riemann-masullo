"""Compare the finite two-radius polar row with the global Mellin moments.

All integrations use the physical translated arithmetic kernel and the continuum
subtraction. The comparison on the right uses only point samples of the original
test. The incomplete sieve supplies a nonzero signed control.
"""
from math import exp, fsum, gcd, log, prod, sqrt

CENTER, WIDTH = log(3.0), 0.31
CEILING = 53


def profiles(t):
    x = (t - CENTER) / WIDTH
    if abs(x) >= 1.0:
        return (0.0, 0.0, 0.0)
    a = 1.0 / (1.0 - x * x)
    value = exp(-a)
    first = -2.0 * x * a**2 / WIDTH
    second = -(2.0 * a**2 + 8.0 * x * x * a**3) / WIDTH**2
    return value, value * (first - 0.5), value * (first * first + second - 0.25)


def integrate(f, knots, panels=1536):
    knots = sorted(set(knots))
    pieces = []
    for lo, hi in zip(knots, knots[1:]):
        step = (hi - lo) / panels
        pieces.append(step / 3 * fsum(
            (1 if j in (0, panels) else 4 if j % 2 else 2) * f(lo + j * step)
            for j in range(panels + 1)))
    return fsum(pieces)


def compare(primes, displacement):
    modulus = prod(primes)
    density = prod(1 - 1 / p for p in primes)
    selected = [n for n in range(1, CEILING + 1) if gcd(n, modulus) == 1]
    terms = [(log(n), 1 / sqrt(n), 2) for n in selected]
    terms.append((log(CEILING), -density * sqrt(CEILING), 1))
    ends = [CENTER - WIDTH, CENTER + WIDTH]

    def kernel(t):
        return fsum(weight * profiles(t + shift)[index] for shift, weight, index in terms)

    knots = [-displacement] + [x - shift for shift, _, _ in terms for x in ends]
    pos = integrate(lambda t: exp(t/2) * kernel(t), knots)
    neg = integrate(lambda t: exp(-t/2) * kernel(t), knots)
    scalar = integrate(lambda t: exp(-(displacement + abs(t + displacement))/2) * kernel(t), knots)
    predicted = density * integrate(lambda t: exp(t/2) * profiles(t)[0], ends, 2048)
    seam = exp(-displacement/2) * fsum(profiles(log(n) - displacement)[0] / sqrt(n) for n in selected)
    error = max(abs(pos - predicted), abs(neg), abs(scalar - (predicted - seam)))
    assert error < 2e-10, (primes, displacement, error)
    return scalar, predicted, seam, error


def main():
    # Threshold offsets from two radii in [sqrt(Lambda)-epsilon, sqrt(Lambda)].
    radius = 5.0
    epsilon = 1 / (1 + radius * radius)
    offsets = [0.0, -log(1 - 0.8 * epsilon / radius)]
    for primes, complete in [((2, 3, 5, 7, 11), True), ((2,), False)]:
        rows = [compare(primes, d) for d in offsets]
        scalar, pole, seam = [fsum(w * row[i] for w, row in zip((0.4, 0.6), rows))
                              for i in range(3)]
        assert (seam == 0) if complete else (seam > 0.1)
        print(f"Q={prod(primes):4}  polar row={scalar:+.10f}  upper moment={pole:+.10f}  "
              f"seam={seam:.10f}  max error={max(row[3] for row in rows):.2e}")


if __name__ == "__main__":
    main()
