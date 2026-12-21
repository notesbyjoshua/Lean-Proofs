"""Scalar part of the two-site proof and independent counts of the AP tests."""
from math import comb, gcd

from widths import nonunit, secondary


def scalar(N, s):
    m = N-s
    return secondary(N, 2, s) + nonunit(N+2, s) + N+1 <= comb(m, 2)-m*m//4


def samples(N, s):
    if s == 1:
        return N  # Only Y, since H cannot be a singleton.
    return 2*sum(N-(s-1)*d for d in range(1, (N-1)//(s-1)+1))


def grid_check(span):
    """Spot check the classification, independent of the proof of the lemma."""
    grids = {x: set(range(gcd(x, span), span, gcd(x, span))) for x in range(1, span)}
    seen = set()
    for x in range(1, span):
        if span % x:
            continue
        for d in range(1, x+1):
            if x % d:
                continue
            trace = set(range(x, span-x+1, d))
            if not all(grids[y] <= trace for y in trace):
                continue
            charge = x
            if trace != grids[x]:
                assert span == 6*d and trace == {2*d, 3*d, 4*d}
                charge = 4*d
            # All choices of d for a one-site trace give the same row.
            if len(trace) == 1 and d != x:
                continue
            assert charge in trace and charge not in seen
            seen.add(charge)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    comparisons = witnesses = 0
    for N in range(11, 102):
        for s in range(1, (N+1)//2+1):
            if N >= 78 or (N >= 66 and s > 3) or (N >= 52 and s > 6):
                assert scalar(N, s), (N, s)
                comparisons += 1
            else:
                witnesses += 3*samples(N, s)
    for span in range(2, 501):
        grid_check(span)
    print('Scalar comparisons', comparisons, 'catalogue witnesses', witnesses)
