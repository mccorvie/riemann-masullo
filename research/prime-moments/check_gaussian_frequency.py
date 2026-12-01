"""Finite Gaussian window checks. Reuses the exact spline pieces in this folder."""
import mpmath as mp

from check_rational_spline import KNOTS, mp_fraction, spline_pieces


def finite_prime_window():
    mp.mp.dps = 65
    t, kappa, v, r = mp.log(6), mp.mpf(1)/3, mp.mpf(1)/100, mp.mpf("2.7")
    var = v*t
    nodes, weights = mp.gauss_quadrature(28, "legendre")
    pieces = [[mp_fraction(c) for c in row] for row in spline_pieces()]
    knots = [mp_fraction(x) for x in KNOTS]
    total = exact = 0
    # 6^(4/3) < 11. No larger prime is in the physical support.
    for p in (2, 3, 5, 7):
        for left, right, coef in zip(knots, knots[1:], pieces):
            lo = max((1-kappa)*t, mp.log(p/right))
            hi = min((1+kappa)*t, mp.log(p/left))
            if lo >= hi:
                continue
            mid, half = (lo+hi)/2, (hi-lo)/2

            def measured(y):
                g = mp.exp(-(y-t)**2/(2*var))/mp.sqrt(2*mp.pi*var)
                return (mp.log(p)*mp.exp(-y/2)*mp.polyval(coef[::-1], p*mp.exp(-y))
                        * g * mp.exp(-1j*r*(y-t)))

            total += half*mp.fsum(w*measured(mid+half*z) for z, w in zip(nodes, weights))
            for j, c in enumerate(coef):
                if not c:
                    continue
                lam = -j-mp.mpf(".5")-1j*r
                z0 = (lo-t-var*lam)/mp.sqrt(2*var)
                z1 = (hi-t-var*lam)/mp.sqrt(2*var)
                moment = (mp.exp((-j-mp.mpf(".5"))*t+var*lam**2/2)
                          * (mp.erf(z1)-mp.erf(z0))/2)
                exact += mp.log(p)*c*p**j*moment
    assert abs(exact) > mp.mpf("1e-24")
    error = abs(total/exact-1)
    assert error < mp.mpf("1e-36")
    print("finite prime window", mp.nstr(total, 14), "relative error", mp.nstr(error, 3))


def spectral_checks():
    v = mp.mpf("0.03")
    r = mp.mpf("6.11")
    target = mp.mpc("0.23", 6)
    pair = [(target, mp.mpc("1.2", "-0.8")), (mp.mpc("0.42", 17), mp.mpc("-0.7", "0.2"))]
    sites = pair + [(w.conjugate(), c.conjugate()) for w, c in pair]

    def transform(t, freq, derivative=False):
        ans = 0
        for w, c in sites:
            ef = w+v*(w-1j*freq)**2/2
            val = -c*mp.exp(t*ef)
            ans += val*(-1j*v*t*(w-1j*freq) if derivative else 1)
        return ans

    t = mp.mpf(75)
    jet = transform(t, r)
    deriv = transform(t, r, True)
    assert abs(deriv/mp.diff(lambda freq: transform(t, freq), r)-1) < mp.mpf("1e-50")
    recovered = 1j*r+1j*deriv/(v*t*jet)
    assert abs(recovered-target) < mp.mpf("1e-35")
    base = transform(t, 0).real
    values = [base+(omega*jet).real for omega in (1,-1,1j,-1j)]
    assert min(values) < -abs(jet)/2 and max(values) > abs(jet)/2
    print("model zero recovery error", mp.nstr(abs(recovered-target), 3),
          "four-mask range / |J|", mp.nstr(min(values)/abs(jet), 6),
          mp.nstr(max(values)/abs(jet), 6))


if __name__ == "__main__":
    finite_prime_window()
    spectral_checks()
