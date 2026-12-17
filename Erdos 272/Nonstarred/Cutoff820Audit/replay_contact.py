"""Replay the conservative contact size r, with automatic subdivision.

This checks arithmetic for the conditional bridge. Source-level proof obligations
are recorded in AUDIT_820.md.
"""
from concurrent.futures import ProcessPoolExecutor
from math import comb, isqrt
import argparse

import verify_820 as archived


def contact_budget(n, m, r, s, weight):
    ordinary = range(1, m)
    return archived.V(n, 0, s) + archived.E(n, weight, s) + sum(
        archived.V(n, index, r) + archived.E(n, weight, r) for index in ordinary
    )


def group(lo, hi, *, subdivide=True):
    archived.W = contact_budget_cached
    cap = isqrt((729 * hi - 1) // 400)
    failed = []
    archived.intervals = 0
    tests = 0
    for r in range(4, cap + 1):
        for s in range(r, cap + 1):
            tests += 1
            failure = archived.test2(hi, r, r, s, lo)
            if failure is not None:
                failed.append((r, s, *failure))
    if not failed or lo == hi or not subdivide:
        return [(lo, hi, tests, archived.intervals, failed)]
    mid = (lo + hi) // 2
    return group(lo, mid) + group(mid + 1, hi)


contact_budget_cached = archived.lru_cache(None)(contact_budget)


def worker(box):
    return group(*box)


def check_remaining_triples():
    worst = None
    for n in range(820, 1000):
        cap = isqrt((729 * n - 1) // 400)
        target = comb(n, 2) + 1
        for r in range(3, cap + 1):
            if archived.G(n, r) + contact_budget(n, r, r, cap, 1) <= target:
                continue
            assert r >= 4, (n, r)
            total = archived.G(n, r) + archived.V(n, 0, cap)
            total += archived.V(n, 1, r) + n - 4
            assert total <= target, (n, r, total - target)
            score = (total - target, n, r)
            worst = score if worst is None else max(worst, score)
    print('PASS conservative triple comparisons, worst', worst, flush=True)


def validate_coverage(rows):
    next_order = 820
    for lo, hi, tests, intervals, failures in rows:
        cap = isqrt((729 * hi - 1) // 400)
        assert lo == next_order and lo <= hi < 1000, (next_order, lo, hi)
        assert tests == comb(cap - 2, 2), (lo, hi, tests)
        assert intervals > 0
        assert not failures, (lo, hi, failures)
        next_order = hi + 1
    assert next_order == 1000, next_order


def main():
    assert __debug__, 'Run with assertions enabled'
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    check_remaining_triples()
    groups = [(lo, lo + 4) for lo in range(820, 1000, 5)]
    rows = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for chunk in pool.map(worker, groups):
            for lo, hi, checks, intervals, failures in chunk:
                print(lo, hi, checks, intervals, len(failures), failures[:3], flush=True)
            rows.extend(chunk)
    validate_coverage(rows)
    print('PASS conservative contact:', len(rows), 'terminal groups;',
          sum(row[2] for row in rows), 'threshold pairs;',
          sum(row[3] for row in rows), 'ordinary-count intervals', flush=True)


if __name__ == '__main__':
    main()
