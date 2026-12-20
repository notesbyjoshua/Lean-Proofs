"""Independent replay of the contact weights via the small divisor support.

Input is the JSON lines from tables.py. Use --thresholds to export the
distinct numerical comparisons needed for the two evaluations of gapPrice.
This program supplies no premises to Lean.
"""
import argparse
from collections import Counter
from functools import lru_cache
import json
from math import gcd
import sys


def prime(x):
    return x >= 2 and all(x % d for d in range(2, x) if d*d <= x)


def support():
    for b in range(2, 421):
        ps = [p for p in range(2, b+1) if b % p == 0 and prime(p)]
        phi = sum(gcd(b, a) == 1 for a in range(b))
        units = 5+len(ps) if b % 2 else 2*(len(ps)-1)
        if phi < 7*units:
            yield b, ps, phi


DIVISORS = list(support())
assert len(DIVISORS) == 48


@lru_cache(None)
def corrections(top, j):
    values = [0]*(top+1 if top else 14400)
    for b, ps, phi in DIVISORS:
        smaller = [p for p in range(2, ps[0]) if prime(p)]
        for m in range(b, len(values), b):
            rank = sum(m % p == 0 for p in smaller)
            full = len(ps) > 1 and (m//b) % ps[0] != 0
            # When rank is zero the smallest prime of m equals that of b.
            tail = ps if rank else ps[1:]
            cost = sum(min(2*j, (top-m)*(b//p)//m) for p in tail) if top else 2*j*len(tail)
            values[m] += max(0, j*rank+cost-phi-j*full)
    return values


@lru_cache(None)
def histogram(n, j):
    top = next((bound for bound in (839, 998, 1498) if n <= bound+1), 0)
    values = corrections(top, j)
    hist = Counter(values[1:n])
    hist.update(values[1:(n+1)//2])
    return sorted(hist.items(), reverse=True)


@lru_cache(None)
def price(n, j, k):
    count = total = 0
    for value, frequency in histogram(n, j):
        if count+frequency >= k:
            return value, total-count*value
        total += frequency*value
        count += frequency
    raise ValueError((n, j, k))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--thresholds', action='store_true')
    args = parser.parse_args()
    witnesses = set()
    checks = 0
    for index, line in enumerate(sys.stdin):
        row = json.loads(line)
        l, n, _, A, _, B = row['box'][:6]
        for j, target in enumerate(row['weights'], 1):
            total = 0
            for i in range(A):
                k = A-1 if i else B
                total += k*(l-i-2)-k*(k-1)//2
                if j > 1:
                    v, excess = price(n, j, k)
                    witnesses.add((n, j, k, v, excess))
                    total += k*v+excess
            if total != target:
                raise ValueError((index, j, total, target))
            checks += 1
    assert checks == 982*7
    if args.thresholds:
        for witness in sorted(witnesses):
            print(*witness)
    print(checks, 'weights,', len(witnesses), 'price witnesses,',
          len({(n, j, v) for n, j, _, v, _ in witnesses}), 'excess sums', file=sys.stderr)


if __name__ == '__main__':
    main()
