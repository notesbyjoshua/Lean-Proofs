"""Short scalar checks and direct verification of the two examples in Extensions.md."""
from math import comb, factorial


def is_ap(row):
    a = sorted(row)
    return bool(a) and len({y-x for x, y in zip(a, a[1:])}) <= 1


def check(rows):
    assert len(rows) == len(set(rows)) and not frozenset.intersection(*rows)
    for i, a in enumerate(rows):
        assert all(is_ap(a & b) for b in rows[:i])


def slack(n):
    H = sum(min(h, m+1-h) for d in range(1, (n-1)//2+1)
            for m in [1+(n-1)//d] for h in range(3, m+1))
    return comb(n, 2)+1-H-(n-1-(3*n+2)//10)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert slack(13) == 1
    assert min(slack(n) for n in range(14, 100)) >= 2
    assert sum(4**i * factorial(10)//factorial(i) for i in range(11)) > 50*factorial(10)
    for n in range(13, 25):
        stock = sum(min(h, n+1-h) for h in range(3, n+1))
        for v in range(1, n+1):
            for t in range(2, n-2):
                allowed = sum(min(h, v, n+1-v, n+1-h, max(0, h+1-t)
                                  + (h >= v) + (h >= v-1) + (h >= n-v+1))
                              for h in range(3, n+1))
                assert stock-allowed >= 2*t-1, (n, v, t)
    P = frozenset(range(6, 15))
    family = [frozenset(range(i, j+1)) for i in range(1, 7) for j in range(15, 22)]
    family += [frozenset([15, 16]), frozenset([6, 16])]
    check(family)
    containing = [a for a in family if P <= a]
    assert len(containing) == 42
    shared = {a & b for i, a in enumerate(containing) for b in containing[:i]}
    maximal = [a for a in shared if not any(a < b for b in shared)]
    assert len(maximal) == 2 and all(sum(m <= a for a in family) == 2 for m in maximal)
    example = list(map(frozenset, [[0,2,4,6,12], [0,3,6,12], range(12), [2,3]]))
    check(example)
    assert all(not is_ap(a) and is_ap(a-{12}) for a in example[:2])
    print('Stock margins and both examples passed')
