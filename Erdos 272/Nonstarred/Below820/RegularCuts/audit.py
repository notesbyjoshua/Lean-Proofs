"""Independent arithmetic and small local checks. No family search."""
from math import comb
from widths import domains, ranges, stock, nonunit, secondary


def progression(a):
    v = sorted(a)
    return bool(v) and len(set(y-x for x, y in zip(v, v[1:]))) <= 1


def examples():
    rows = [{1,7,13,15,17,19}, {1,7,13,16,19}]
    assert all(not progression(a) and progression(a & set(range(8,20))) for a in rows)
    assert rows[0] & rows[1] == {1,7,13,19} and progression(rows[0] & rows[1])
    family = [{3,x} for x in (1,2,4,5)] + [set(range(i,j+1))
              for i in (1,2,3) for j in (3,4,5) if j-i >= 2] + [{1,3,5}]
    assert len(family) == 11 and all(progression(a) for a in family)
    assert all(progression(a & b) for a in family for b in family)
    assert nonunit(100,2) == 1683 and secondary(51,49,2) == 5376


def multiple_cuts(n, q, h):
    assert 1 <= q <= (n-1)//3 and 2 <= h <= n//2
    m = n-max(0,3*q-7)
    short = min(n-1, max(3,h))
    first = h*(n-2)-comb(h,2)
    later = sum((h-1)*(n-2-i)-comb(h-1,2) for i in range(1,h))
    return short+nonunit(n,3)+stock(m,3)+first+later


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    examples()
    # Account for inheritance between the three types of interval.
    for n in range(47, 820):
        active = [(kind,b) for kind,b,lo,hi in domains() if lo <= n <= hi]
        for kind, limits in ranges.items():
            for b, first in enumerate(limits, 1):
                if n < first:
                    continue
                assert any((k == 'middle' and a >= b) or
                           (k == 'one' and (kind != 'middle' or b == 1) and a >= b) or
                           (k == 'both' and kind == 'both' and a == b) for k,a in active)
    for m in range(1, 820):
        total = 0
        for h in range(m, 0, -1):
            total += min(h, m+1-h)
            assert stock(m,h) == total
    # Optional scalar consequences of a large minimum cut count.
    for n,h in [(100,5),(200,7),(300,9),(500,11),(700,13)]:
        q = next(k for k in range(1,(n-1)//3+1) if multiple_cuts(n,k,h) <= comb(n,2)+1)
        print('n, maximum omitter minimum, sufficient cuts', n,h,q)
    print('Local examples, stock identities and table coverage passed')
