"""Fail-closed checks on the arithmetic replay and first-contact diagnostic."""
from math import comb, isqrt
from unittest.mock import patch
import verify_820 as archive
from independent_coverage import intervals
from replay_contact import group, validate_coverage


def must_reject(test, name):
    try:
        test()
    except AssertionError:
        print('REJECTED:', name)
    else:
        raise AssertionError('Mutation escaped: ' + name)


def check_stock_small():
    for n in range(1, 30):
        for k in range(1, n + 2):
            count = max(sum(1 for a in range(1, c + 1)
                            for b in range(c, n + 1) if b - a + 1 >= k)
                        for c in range(1, n + 1))
            assert intervals(n, k) == count, (n, k, count)
            assert archive.S(n, k) == count, (n, k, count)
    print('PASS exhaustive endpoint rectangles through n=29')


def is_ap(row):
    points = sorted(row)
    return bool(points) and len({y-x for x, y in zip(points, points[1:])}) <= 1


def check_short_core_example():
    from itertools import combinations
    # Translate the pattern by zero and keep the original coordinates.
    family = [set(range(1, 6)), set(range(2, 6)), set(range(5, 10)),
              {2, 4, 6, 8, 10, 12}]
    assert all(is_ap(a & b) for a, b in combinations(family, 2))
    def core(k):
        return set(range(1, 13)).intersection(*(a for a in family if len(a) <= k))
    assert core(4) == {2, 3, 4, 5}
    assert core(5) == {5}
    assert core(6) == set()
    alternatives = [min(map(len, (a for a in family if x not in a))) for x in (2, 3, 4)]
    assert alternatives == [5, 5, 5]
    print('PASS contact diagnostic: r=5, s=6, three other contacts need size r')


def main():
    assert __debug__, 'Run with assertions enabled'
    check_stock_small()
    check_short_core_example()
    # Synthetic summaries exercise the coverage gate independently of
    # the expensive enumeration. A separate mutation executes a real box.
    rows = [(n, n + 4, comb(isqrt((729*(n+4)-1)//400)-2, 2), 1, [])
            for n in range(820, 1000, 5)]
    validate_coverage(rows)
    must_reject(lambda: validate_coverage(rows[:10] + rows[11:]), 'removed group')
    bad = list(rows)
    lo, hi, tests, count, _ = bad[0]
    bad[0] = lo, hi, tests, count, [(4, 4, 0, 0)]
    must_reject(lambda: validate_coverage(bad), 'failed comparison')
    row = group(820, 820)[0]
    assert not row[-1]
    with patch.object(archive, 'bound2', lambda *args: 10**9):
        def change_bound():
            mutated = group(820, 820)[0]
            assert not mutated[-1], mutated[-1][:1]
        must_reject(change_bound, 'inflated crooked-count bound in real endpoint box')


if __name__ == '__main__':
    main()
