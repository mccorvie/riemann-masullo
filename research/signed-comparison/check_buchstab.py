"""Evaluate the coefficient of the full complementary-prime tail by the method of steps."""
from math import exp, expm1, factorial, fsum, log, pi, sin
from scipy.integrate import quad, solve_ivp
from scipy.special import expi


def coefficient(ratios, steps, max_step):
    # Store the piece with argument in [k,k+1] at index k. Use the right
    # value at the initial jump. Integrate u*omega(u) on successive cells.
    pieces = [lambda u: 0.0, lambda u: 1/u]
    for k in range(2, steps + 1):
        previous = pieces[k-1]
        result = solve_ivp(lambda u, _: [previous(u-1)], (k, k+1),
                           [k*previous(k)], method='DOP853',
                           atol=2e-14, rtol=3e-14, max_step=max_step,
                           dense_output=True)
        assert result.success
        pieces.append(lambda u, solution=result.sol: float(solution(u)[0])/u)
    output = []
    for shift in ratios:
        terms = [(pieces[k-1](k-1+shift) - pieces[k](k+shift))/(k+shift)
                 for k in range(1, steps+1)]
        second = (1/(1+shift)-log(1+shift))/(2+shift)**2
        assert abs(terms[0] + 1/(1+shift)**2) < 1e-14
        assert abs(terms[1] - second) < 1e-13
        output.append(fsum(terms))
    return output


def stieltjes_value(shift, order=0):
    """Integrate the continuous density; the atom at zero is excluded."""
    def integrand(v):
        decay = exp(-v)
        # Near zero sin(pi*exp(-v)) is sin(pi*(1-exp(-v))).
        angle = -expm1(-v) if v < 0.5 else decay
        density = exp(-decay*expi(v)) * sin(pi*angle) / pi
        return v**(order+1) * exp(-shift*v) * density / (-expm1(-v))

    integral, _ = quad(integrand, 0, 90, epsabs=1e-13, epsrel=1e-13, limit=200)
    return (-1)**(order+1)*integral


if __name__ == '__main__':
    ratios = (1/12, 0.25, 0.5, 0.75, 0.95)
    last = 15
    # Analytic bound for the omitted derivative terms. Integration uses
    # floating point and the separate mesh comparison measures its stability.
    tail = 0.5 / factorial(last+1) / (1 - 1/(last+2))
    coarse = coefficient(ratios, last, 0.2)
    fine = coefficient(ratios, last, 0.05)
    for shift, left, right in zip(ratios, coarse, fine):
        print(f"lambda={shift:.6f}  B={right:.12f}  "
              f"mesh_difference={abs(left-right):.2e}  series_tail<={tail:.2e}")
        measure = stieltjes_value(shift)
        assert abs(left-right) < 2e-12 and abs(measure-right) < 3e-12
        assert right < 0
    for order in range(4):
        value = stieltjes_value(0.5, order)
        print(f"B^({order})(1/2) from density: {value:+.12f}")
        assert (-1)**(order+1) * value > 0
