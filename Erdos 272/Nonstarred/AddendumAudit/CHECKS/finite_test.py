"""Exact conditional sufficient test from Addendum Proposition 2.13."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from math import comb


@lru_cache
def max_divisors(n):
    counts = [0] * n
    for divisor in range(1, n):
        for multiple in range(divisor, n, divisor):
            counts[multiple] += 1
    return max(counts)


def private_lower(s, r):
    return max(0, comb(s, 3) - r * comb(s, 2))


def harmonic_upper(n):
    """1 + ceil(log2 n), by grouping terms in dyadic blocks."""
    return 1 + (n - 1).bit_length()


def test(n, k, b, error_upper=None):
    if n < 3 or not 2 <= k < n or b < 0:
        raise ValueError('require n >= 3, 2 <= k <= n-1, and b >= 0')
    m = comb(n, 2) + 2 - b
    if m <= 0:
        raise ValueError('need positive retained-family lower bound')
    divisors = max_divisors(n)
    r = k * divisors
    c = n - 2 + (1 + divisors) * comb(2 * (k - 1) * divisors, 2)
    s = max(s for s in range(1, n + 1) if m * private_lower(s, r) <= comb(n, 3))
    error = error_upper if error_upper is not None else (
        2 * n * harmonic_upper(n) ** 2 + 4 * n * harmonic_upper(n)
    )
    h = (3 * n + 2) // 10
    d = Fraction(m, s)
    trace = []
    while True:
        t = -(-d // c)
        trace.append((d, t))
        if comb(n, 2) - d + 2 * n * (k - 1) + error < comb(h, 2):
            return 'CERTIFIED UNDER COVER AND NEAR-STAR HYPOTHESES', trace
        if t > n - 1:
            update = max(d, m)
        elif private_lower(t, r):
            update = max(d, m - comb(n - 1, 3) // private_lower(t, r))
        else:
            return 'INCONCLUSIVE', trace
        if update <= d:
            return 'INCONCLUSIVE', trace
        d = update


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('k', type=int)
    p.add_argument('verified_cover_upper_bound', type=int)
    args = p.parse_args()
    verdict, trace = test(args.n, args.k, args.verified_cover_upper_bound)
    print(verdict)
    for degree, size in trace:
        print(f'degree >= {degree}; retained avoider size >= {size}')
