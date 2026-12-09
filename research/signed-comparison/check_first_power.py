"""Direct prime-pair sum and smooth main term for the reflected first power."""
from math import exp, gcd, log, prod, sqrt
import numpy as np
from scipy.integrate import quad


CENTER, RADIUS = 1.25, 1.0


def smooth_terms(u):
    v = (u-CENTER)/RADIUS
    gap = 1-v**2
    g = np.exp(1-1/gap)
    dlog = -2*v/(RADIUS*gap**2)
    d2log = -2*(1+3*v**2)/(RADIUS*RADIUS*gap**3)
    return g, g*(dlog**2+d2log-.25)


def prime_array(bound):
    sieve = np.ones(bound+1, dtype=bool)
    sieve[:2] = False
    for n in range(2, int(sqrt(bound))+1):
        if sieve[n]:
            sieve[n*n::n] = False
    return np.flatnonzero(sieve)


def reflected_sum(Y, y):
    lo, hi = CENTER-RADIUS, CENTER+RADIUS
    primes = prime_array(int(Y*exp(y+hi))+1)
    p_list = primes[(primes<=Y) & (primes>Y*exp(-y-hi))]
    q_list = primes[primes>Y]
    logq = np.log(q_list)
    invrootq = 1/np.sqrt(q_list)
    total = 0.0
    for p in p_list:
        ref = log(p)+y
        left = np.searchsorted(logq, ref+lo, side='right')
        right = np.searchsorted(logq, ref+hi, side='left')
        _, k = smooth_terms(logq[left:right]-ref)
        total += log(p)/sqrt(p)*np.sum(k*invrootq[left:right])
    main = -Y*exp(y/2)*quad(
        lambda x: exp(x/2)*smooth_terms(x)[0]/(log(Y)+y+x)**2,
        lo, hi, epsabs=1e-13)[0]
    return total, main


def check_original_samples():
    Y, y = 47, 0.23
    lo, hi = CENTER-RADIUS, CENTER+RADIUS
    prime_bases = [int(p) for p in prime_array(Y)]
    modulus = prod(prime_bases)
    actual = 0.0
    for p in prime_bases:
        sample = 0.0
        for n in range(1, 1+int(p*exp(y+hi))):
            u = log(n/p)-y
            if gcd(n, modulus) == 1 and lo < u < hi:
                sample += smooth_terms(u)[1]/sqrt(n)
        actual += log(p)/sqrt(p)*sample
    prime_pairs, main = reflected_sum(Y, y)
    assert abs(actual-prime_pairs) < 2e-11

    def primitive(x):
        v = (x-CENTER)/RADIUS
        gap = 1-v**2
        g, _ = smooth_terms(x)
        dlog = -2*v/(RADIUS*gap**2)
        return -exp(-x/2)*(g*dlog+g/2)

    via_two_prime_densities = (Y*exp(y/2)*quad(
        lambda x: exp(x)*primitive(x)/(log(Y)+y+x),
        lo, hi, epsabs=1e-13, epsrel=1e-13)[0])
    assert abs(via_two_prime_densities-main) < 2e-11
    print(f'coprime-kernel vs. prime pairs error {abs(actual-prime_pairs):.3g}')
    print(f'integrated prime densities vs. signed integral error {abs(via_two_prime_densities-main):.3g}')


if __name__ == '__main__':
    check_original_samples()
    for Y in (250, 1000, 4000, 16000, 50000):
        value, main = reflected_sum(Y, 0.2)
        print(f'Y={Y:6d} C1={value:14.8f}  main={main:14.8f}  ratio={value/main: .8f}')
