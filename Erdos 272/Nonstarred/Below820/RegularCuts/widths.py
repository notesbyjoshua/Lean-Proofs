"""Closed integer rectangles for the regular interval proof, Python 3.10+."""
from functools import cache
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Assertions required")


@cache
def divisors(d):
    return sum(d % k == 0 for k in range(1, d+1))


def stock(m, h):
    """Intervals of length at least h through a pivot on an m-site line."""
    if h > m:
        return 0
    if 2*h <= m+2:
        return (m+1)**2//4 - comb(h, 2)
    return comb(m+2-h, 2)


@cache
def nonunit(n, s):
    total = 0
    for d in range(2, (n-1)//2+1):
        q = 1+(n-1)//d
        total += stock(q, max(s, 3)) + max(0, min(q-1, s-2)-2)
    return total


@cache
def wings(b):
    if b == 1:
        return 0
    pairs = min(comb(b, 2), max(b-1, 3))
    return max(0, pairs + stock(b, 3) + nonunit(b, 3) - comb(b, 2))


@cache
def secondary(N, b, s):
    if b == 1:
        return (N-1) if s <= 2 else 0
    cap = 9*(N-1)//4
    if s >= 2:
        cap = min(cap, sum((N-d)//(s-1) for d in range(1, (N-1)//(s-1)+1)))
    ans = (b-1)*cap
    if s <= 2:
        ans = max(ans, (b-1)*(2*N-3)+N+b-1)
    return ans


def multi(N, b, t, mode, lo):
    if b == 1:
        return 0
    crude = comb(b, 2)*N + comb(b, 3)
    short = sum(((b-1)//d)*min((N+d-1)//d, max(0, t-3)) for d in range(2, b))
    if mode == 'middle':
        return crude + short + (b*b//4)*max(divisors(d) for d in range(lo-b+1, N+b))
    one = (comb(b-1, 2)*N + comb(b, 3)
           + sum((b-2*d)*((N+d-1)//d) for d in range(1, (b-1)//2+1)))
    if mode == 'one':
        return min(one, crude+short)
    trim = ((b-1+(b-1)//2)*N + comb(b, 2)*(1+isqrt(N))
            + sum((b-d)*(divisors(d)-1) for d in range(1, b)))
    return min(one, min(crude, trim)+short)


def test(lo, hi, b, s, t, mode):
    N = hi-b
    M = lo-b-t
    if M < 2:
        return False
    bound = secondary(N, b, s) + nonunit(hi, s) + wings(b)
    bound += (2 if mode == 'middle' else 1)*(N-1)
    bound += multi(N, b, t, mode, lo)
    return bound <= comb(M, 2) - M*M//4


def cover(lo, hi, b, s, t, mode):
    t = min(t, (hi-b+1)//2)
    if s > t:
        return 0
    if test(lo, hi, b, s, t, mode):
        return 1
    if lo == hi and s == t:
        raise ArithmeticError((mode, lo, b, s))
    if 4*(hi-lo) >= 5*(t-s):
        m = (lo+hi)//2
        return cover(lo, m, b, s, t, mode) + cover(m+1, hi, b, s, t, mode)
    m = (s+t)//2
    return cover(lo, hi, b, s, m, mode) + cover(lo, hi, b, m+1, t, mode)


ranges = {
    'one': [47, 78, 134, 202, 284, 380, 482, 590, 723],
    'both': [47, 78, 134, 194, 254, 296, 354, 402, 458, 506, 562, 606, 663, 710, 770, 818],
    'middle': [47, 104, 158, 227, 304, 398, 495, 616, 765],
}


def domains():
    for mode, limits in ranges.items():
        for b, first in enumerate(limits, 1):
            if b == 1 and mode == 'middle':
                continue
            last = 819
            # A larger allowed complement follows by shrinking a regular interval.
            if mode in ('one', 'middle') and 1 < b < len(limits):
                last = limits[b]-1
            if mode == 'both' and b <= len(ranges['one']):
                last = ranges['one'][b-1]-1
            if mode == 'one' and b > 1:
                last = min(last, ranges['middle'][b-1]-1)
            if first <= last:
                yield mode, b, first, last


if __name__ == '__main__':
    total = 0
    for mode, b, first, last in domains():
        assert b*b <= 4*(first-b)
        boxes = cover(first, last, b, 2 if b == 1 else 1, (last+1-b)//2, mode)
        print(mode, b, first, last, boxes)
        total += boxes
    print("Terminal rectangles", total)
