"""Check the fixed-support rational wall filters. Requires mpmath."""

from fractions import Fraction
from math import comb, factorial

import mpmath as mp


def append_factor(coeffs, q):
    den = 1 - q
    out = [0] * (len(coeffs) + 1)
    for j, c in enumerate(coeffs):
        out[j] += c / den
        out[j + 1] -= q * c / den
    return out


def evaluate(coeffs, x):
    value = 0
    for c in reversed(coeffs):
        value = value * x + c
    return value


def exact_rows():
    checks = 0
    for n in (1, 3, 6, 9):
        # h=4 log(t), so exp(h s) is rational at every quarter-integer s.
        t = 1 + Fraction(1, 64 * n)
        for four_p in (-1, 0, 1):
            exponents = [8 * j + offset for j in range(1, n + 1) for offset in (2, four_p)]
            coeffs = [Fraction(1)]
            tv = 1
            for power in exponents:
                q = t ** (-power)
                coeffs = append_factor(coeffs, q)
                tv *= (1 + q) / (1 - q)
            assert len(coeffs) == 2 * n + 1 and sum(coeffs) == 1
            assert sum(map(abs, coeffs)) == tv
            assert all(evaluate(coeffs, t**power) == 0 for power in exponents)
            # Exact finite orbital algebra with unit base-transform samples.
            rows = []
            for j in range(n+1, n+8):
                site = Fraction(1, 2) + 2*j
                phase = t**int(4*site)
                transform = (site**2-Fraction(1, 4))*(Fraction(four_p, 4)-site)*evaluate(coeffs, phase)
                rows.append((site, -transform))
            assert all(b > 0 for _, b in rows)
            inv_mean = sum(b for _, b in rows) / sum(x*b for x, b in rows)
            assert 0 < inv_mean <= 1/rows[0][0]
            assert sum(b*(1-inv_mean*x) for x, b in rows) == 0
            checks += len(exponents)
    return checks


def grid_multiplier(z, n, a, u):
    h = u / n
    return mp.fprod(mp.expm1(-h * (2 * (j + a) - z)) / mp.expm1(-2 * h * (j + a))
                    for j in range(1, n + 1))


def gamma_checks():
    u = mp.mpf('0.2')
    z = mp.mpc('-0.17', '2.7')
    f = -mp.expm1(-2 * u) / (2 * u)
    errors = []
    for n in (32, 128, 512, 2048):
        values = []
        for a in map(mp.mpf, ('-0.23', '0', '0.25')):
            limit = f ** (-z / 2) * mp.gamma(1 + a) * mp.rgamma(1 + a - z / 2)
            ratio = n ** (z / 2) * grid_multiplier(z, n, a, u) / limit
            values.append(abs(ratio - 1))
        errors.append(max(values))
    assert all(new < old / 3 for old, new in zip(errors, errors[1:]))
    return errors


def base_transform(z, p):
    # Eight compact uniform densities, tilted by exp(r), give a finite
    # spline example supported on [-0.66,-0.56] before the finite filter.
    length = mp.mpf('0.0125')
    z1 = z + 1
    box = mp.expm1(length * z1) / (length * z1) if z1 != 0 else 1
    return (z**2 - mp.mpf('0.25')) * (p - z) * mp.exp(mp.mpf('-0.66') * z1) * box**8


def trace_rows(d, cap):
    half = mp.mpf('0.5')
    p = 2 * d - half
    c = [2 * (-1)**j * mp.pi**(2*j+d) * mp.rgamma(j+d) / factorial(j) for j in range(cap+1)]
    aa = [(-1)**j * mp.pi**(2*j+d) * mp.rgamma(j+d+1) / factorial(j) for j in range(cap+1)]
    low = []
    high = []
    polar = []
    for n in range(cap + 1):
        dn = 2 * n + d
        if n:
            def low_term(m):
                dm = 2 * m + d
                gram = 1 / (dn+dm) - 2*d / ((dn+d)*(dm+d))
                factored = (dn-d)*(dm-d) / ((dn+dm)*(dn+d)*(dm+d))
                assert mp.almosteq(gram, factored)
                return c[n]*c[m]*gram / (dn+dm)
            low.append((half+2*n, mp.fsum(low_term(m) for m in range(1, cap+1)), n))
        high.append((p+2*n, mp.fsum(c[n]*c[m]/(dn+2*m+d)**2 for m in range(cap+1)), n))
        polar.append((p+2*n, mp.fsum(d*aa[n]*aa[m]/(d+n+m) for m in range(cap+1)), n))
    return (low, high, polar)


def verify_traces():
    u = mp.mpf('0.2')
    largest = {}
    for d in map(mp.mpf, ('0.0625', '0.25', '0.4375')):
        p = 2*d - mp.mpf('0.5')
        # The finite series and the termwise identities are test data only.
        matrices = trace_rows(d, 50)
        for n in (2, 5, 9, 16):
            h = u/n
            coeffs = [mp.mpf(1)]
            for j in range(1, n+1):
                for s in (mp.mpf('0.5')+2*j, p+2*j):
                    coeffs = append_factor(coeffs, mp.exp(-h*s))
            multipliers = {}
            for rows in matrices:
                for s, _, idx in rows:
                    if s not in multipliers and idx > n:
                        multipliers[s] = grid_multiplier(s, n, mp.mpf('0.25'), u) * grid_multiplier(s, n, p/2, u)
            magnitudes = []
            for rows in matrices:
                fast = mp.fsum(c * base_transform(s, p) * multipliers[s] for s, c, j in rows if j > n)
                raw = [mp.fsum(c * base_transform(s, p) * mp.exp(s*h*i) for s, c, _ in rows)
                       for i in range(len(coeffs))]
                direct = mp.fsum(c*x for c, x in zip(coeffs, raw))
                assert abs(direct-fast) < mp.mpf('1e-150')
                magnitudes.append(abs(fast))
            largest[n] = max(largest.get(n, mp.mpf(0)), *magnitudes)
            w = mp.mpc('-0.18', '14.2')
            ratio = grid_multiplier(w, n, mp.mpf('0.25'), u) * grid_multiplier(w, n, p/2, u)
            assert abs(ratio) >= 1
    assert largest[16] < largest[9] < largest[5] < largest[2]
    return largest


def physical_orbital(coeffs, h, p, inverse_mean):
    """Integrate the corrected spline against the real-place density."""
    length, start = mp.mpf('0.0125'), mp.mpf('-0.66')
    nodes, weights = mp.gauss_quadrature(24, 'legendre')
    half = mp.mpf('0.5')
    polys = [[mp.mpf(1)]]
    for m in range(4):
        nxt = [mp.mpf(0)] * (m + 2)
        for k, a in enumerate(polys[-1]):
            nxt[k] += (half + 2*k)*a
            nxt[k+1] += (2*(m+1) - half - 2*k)*a
        polys.append(nxt)

    def shifted_weight(r):
        x = mp.exp(2*r)
        base = mp.exp(half*r)
        v = [base * evaluate(poly, x) / (1-x)**(m+1) for m, poly in enumerate(polys)]
        # Integrate all derivatives by parts onto the real-place density.
        bare = -v[3] + p*v[2] + v[1]/4 - p*v[0]/4
        derivative = -v[4] + p*v[3] + v[2]/4 - p*v[1]/4
        return bare - inverse_mean*derivative

    total = mp.mpf(0)
    for cell in range(8):
        for y, wt in zip(nodes, weights):
            t = cell+(1+y)/2
            r = start+length*t
            spline = mp.fsum((-1)**j*comb(8, j)*(t-j)**7 for j in range(cell+1))/factorial(7)
            obs = mp.fsum(c*shifted_weight(r+i*h) for i, c in enumerate(coeffs))
            total += wt * spline * mp.exp(r) * obs / 2
    return total


def check_orbital_correction():
    # A finite spline has upper support -0.16 after all translations.
    eta = mp.mpf('0.16')
    u = mp.mpf('0.2')
    d = mp.mpf('0.125')
    p = 2*d - mp.mpf('0.5')
    outputs = []
    with mp.workdps(95):
        for n in (3, 6, 12):
            h = u/n
            upper = max(n+1, int(mp.ceil(n*mp.log(n+2)/eta)))
            q = [mp.exp(-h*(2*j+offset)) for j in range(1, n+1)
                 for offset in (mp.mpf('0.5'), p)]
            coeffs = [mp.mpf(1)]
            for v in q:
                coeffs = append_factor(coeffs, v)
            data = []
            for j in range(n+1, 2*upper+640):
                site = mp.mpf('0.5')+2*j
                z = mp.exp(h*site)
                product = evaluate(coeffs, z)
                value = -base_transform(site, p)*product
                assert value > 0
                if j <= n+4:
                    simple = mp.fprod((v*z-1)/(1-v) for v in q)
                    assert abs(product-simple) < mp.mpf('1e-63')*simple
                data.append((site, value))
            selected = data[:upper-n]
            rest = data[upper-n:]
            inv_mean = mp.fsum(b for _, b in selected) / mp.fsum(site*b for site, b in selected)
            assert 0 < inv_mean <= 1/(2*n+mp.mpf('2.5'))
            head = mp.fsum(b*(1-inv_mean*site) for site, b in selected)
            assert abs(head) <= mp.mpf('1e-86')*mp.fsum(b for _, b in selected)
            residual = mp.fsum(b*(1-inv_mean*site) for site, b in rest)
            if n == 3:
                # Orbital sum is minus the b-weighted residual by definition.
                direct = physical_orbital(coeffs, h, p, inv_mean)
                assert abs(direct+residual) < mp.mpf('1e-42')
            outputs.append((n, upper, inv_mean, abs(residual)))
        assert outputs[-1][-1] < outputs[1][-1] < outputs[0][-1]
    return outputs


def main():
    mp.mp.dps = 245
    print(f'Exact rational root substitutions: {exact_rows()}')
    print('Largest relative error in the gamma limit, N=32,128,512,2048:')
    print(' '.join(mp.nstr(x, 5) for x in gamma_checks()))
    print('Maximum absolute finite wall value over three widths and three series:')
    for n, v in verify_traces().items():
        print(f'  N={n:2d}  {mp.nstr(v, 7)}')
    print('Finite orbital counterweight and absolute retained floor tail:')
    for n, upper, inv_mean, residual in check_orbital_correction():
        print(f'  N={n:2d}, J={upper:3d}, inverse mean={mp.nstr(inv_mean, 7)}, tail={mp.nstr(residual, 7)}')


if __name__ == '__main__':
    main()
