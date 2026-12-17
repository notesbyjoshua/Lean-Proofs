"""Exact independent audit of the archived terminal interval calculations.

The integer formulas are compared here. Their mathematical applicability is
separately audited in AUDIT_820.md.
"""
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from hashlib import sha256
from math import comb, isqrt
import argparse

import verify_820 as original


def first_true(lo, hi, predicate):
    while lo < hi:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


@cache
def intervals(n, minimum):
    if minimum > n:
        return 0
    left, right = (n + 1) // 2, n // 2 + 1
    low = min(left, max(0, minimum - right))
    high = min(left, minimum - 1)
    return ((high - low) * (right - minimum + 1)
            + high * (high - 1) // 2 - low * (low - 1) // 2
            + (left - high) * right)


@cache
def genuine(n, r):
    tail = sum(intervals(1 + (n - 1) // d, r) for d in range(1, (n - 1) // (r - 1) + 1))
    short = [0] * n
    for q in range(1, r - 1):
        contribution = comb(r - q, 2) - int(q == 1)
        for gap in range(q, n, q):
            short[gap] += contribution
    return tail + max(short)


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def primes(n):
    return tuple(d for d in divisors(n) if d > 1 and len(divisors(d)) == 2)


@cache
def gain(gap, weight):
    ps = primes(gap)
    result = 0
    for subgap in divisors(gap)[1:]:
        qs = primes(subgap)
        phi = subgap
        for q in qs:
            phi = phi // q * (q - 1)
        slope = ps.index(qs[0]) + 2 * sum(q != ps[0] for q in qs)
        result += max(0, slope * weight - phi)
    return result


@cache
def gap_total(n, cap, weight):
    if weight == 1:
        return 0
    offers = []
    for gap in range(1, n):
        offers.extend([gain(gap, weight)] * (1 + (2 * gap <= n - 1)))
    return sum(sorted(offers)[-cap:]) if cap else 0


@cache
def witness(n, r, s, j, repair):
    result = 0
    for i in range(r):
        cap = s if i == 0 else r - 1 + repair
        result += cap * (2 * (n - i - 2) - cap + 1) // 2
        result += gap_total(n, cap, j)
    return result


def triples(n, p):
    u = max(0, isqrt(p * 4) - 1)
    available = comb(n, 3) - ((n - 1) // 2) * (n // 2)
    loss = ((u + 1) ** 3 + 12 * u * (n - p) + n * (3 * n + 2)) // 12
    return available + min(0, loss)


def cut(n, p, w):
    excess = p - w * (n + 1 - w)
    if 2 * w > n or excess <= 0:
        return n
    return n - 2 * w + 1 - first_true(0, 4 * excess + 1, lambda j: j * j >= 4 * excess)


@cache
def few_deletions(n, minimum, deletions, count):
    if minimum < 2 * deletions + 2:
        return 10**9
    core = minimum - deletions
    possible = intervals(n, minimum)
    total = 0
    for step in range(1, (n - 1) // (core - 1) + 1):
        t = 2 + max((deletions // (d - 1) for d in divisors(step)
                     if 2 <= d <= deletions + 1), default=0)
        pitch = (n - 1) // step + 1
        lines = min(step, n - (core - 1) * step)
        block = core - t + 1
        chains = (pitch - t + 1) // block
        forks = min(chains, 2 + (t - 2) // block)
        slots = n
        union = pitch

        length = max(minimum, t * step, n - (core - t) * step)
        required = count - possible + intervals(n, length)
        if required > 0:
            first = first_true(length, n, lambda size: intervals(size, length) >= required)
            slots = n - first
            union = min(pitch, 1 + (slots - 1) // step + 1) if slots else 0

        length = max(minimum, t * step)
        required = count - possible + intervals(n, length)
        offset = (t - 1) * step
        distance = (core - t) * step + 1
        if core >= 2 * t - 1 and required > 0:
            cap = cut(n, required, offset)
            reduced = n - distance
            if required <= intervals(reduced, length):
                discriminant = (reduced + 1) ** 2 - 4 * required
                assert discriminant >= 0
                long_arm = (reduced + 1 + isqrt(discriminant)) // 2
                deficit = required - offset * (long_arm + cut(reduced, required, offset))
                first = first_true(0, max(0, deficit), lambda j: comb(j + 2, 2) >= deficit)
                cap = max(cap, n - first)
            slots = min(slots, cap)

        capacity = min(lines * chains, (n - offset) // block)

        def cliques(available, number_of_lines, reserve):
            if not available or not number_of_lines:
                return 0
            groups = min(capacity, number_of_lines * chains)
            factor = forks * available
            excess = (2 * min((deletions - reserve) * factor,
                              (deletions - reserve) * available + (t - 1) * groups)
                      + deletions * (groups - 1))
            discriminant = excess * (excess + 4 * factor - 2) + 1
            assert discriminant >= 0
            root = (2 * factor - 1 + excess + isqrt(discriminant)) // 2
            return min(number_of_lines * chains * available,
                       chains * available + excess, max(factor, root))

        small = min(slots, min(pitch, union) + deletions)
        other = min(slots, union, 2 * pitch - t)

        def line_bound(number):
            return min(chains * number * slots,
                       forks * slots + cliques(max(small, other), number, 0))

        configurations = [cliques(small, lines, 0),
                          line_bound(1) + cliques(min(small, other), lines - 1, 1)]
        if other > small:
            configurations.append(cliques(other, lines, 0))
        total += min(line_bound(lines), max(configurations))
    return total


def prices(minimum):
    # The literal prices are inputs from the archived Proposition 7.1 table.
    # This replay independently checks using them and their monotonicity.
    source_rows = original.table[max(0, minimum - 4):] + [(175, 322, 510, 598, 737)]
    result = [min(column) for column in zip(*source_rows)]
    assert 0 < result[0] and result == sorted(result)
    return result


def crooked(n, r, s, p, repair):
    supply = triples(n, p)
    upper = witness(n, r, s, 1, repair)
    initial = upper
    root = s * (2 * (n - 2) - s + 1) // 2
    splits = ((r, n, max(0, p - comb(r - 1, 2))),
              (s, root, max(0, p - intervals(n, 4) + intervals(n, s))))
    for stage, (threshold, exempt, ordinary) in enumerate(splits):
        price = prices(threshold)
        credits, earlier = 0, 0
        for j, cost in enumerate(price, 1):
            if j > 1:
                bound = min(upper if stage else initial,
                            few_deletions(n, threshold, j - 1, ordinary))
                # In the second split all previous terms are recomputed
                # against the same current upper bound at every stage.
                earlier += bound
                credits += (cost - price[j - 2]) * bound
            if stage and j > 1:
                bounds = [min(upper, few_deletions(n, threshold, i, ordinary)) for i in range(1, j)]
                earlier = sum(bounds)
                credits = sum((price[i] - price[i - 1]) * b for i, b in enumerate(bounds, 1))
            weight = witness(n, r, s, j, repair)
            upper = min(upper, (weight + (j - 1) * exempt + earlier) // j,
                        exempt + (supply + credits) // cost)
    return upper


def replay(job):
    lo, n, repair = job
    if repair:
        from replay_contact import contact_budget_cached
        original.W = contact_budget_cached
    target = comb(lo, 2)
    cap = isqrt((729 * n - 1) // 400)
    tests = 0
    count = 0
    digest = sha256()
    for r in range(4, cap + 1):
        stock = genuine(n, r) - intervals(n, r)
        ordinary = min(intervals(n, 4), intervals(n, r) + comb(r - 1, 2))
        assert stock == original.G(n, r) - original.S(n, r)
        assert ordinary == min(original.S(n, 4), original.S(n, r) + comb(r - 1, 2))
        for s in range(r, cap + 1):
            tests += 1
            initial = witness(n, r, s, 1, repair)
            assert initial == original.W(n, r, r, s, 1)
            point = max(0, target - stock - initial)
            digest.update(f'{r},{s}:{point};'.encode())
            while point <= ordinary:
                remaining = crooked(n, r, s, point, repair)
                assert remaining == original.bound2(n, r, r, s, point), (lo, n, r, s, point, remaining)
                last = min(ordinary, target - 1 - stock - remaining)
                assert point <= last, (lo, n, r, s, point)
                digest.update(f'{point}-{last}:{remaining};'.encode())
                count += 1
                point = last + 1
            assert point > ordinary
    return lo, n, tests, count, digest.hexdigest()


def main():
    assert __debug__, 'Run with assertions enabled'
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--repair', action='store_true')
    args = parser.parse_args()
    groups = [(lo, lo + 4) for lo in range(820, 1000, 5)]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        if args.repair:
            from replay_contact import worker, validate_coverage
            terminal = [row for chunk in pool.map(worker, groups) for row in chunk]
            validate_coverage(terminal)
            groups = [row[:2] for row in terminal]
            # Start fresh workers so the imported reference budget is set
            # directly by replay() for every task.
        results = list(pool.map(replay, [(lo, hi, args.repair) for lo, hi in groups]))
    for line in results:
        print(*line)
    totals = (len(results), sum(r[2] for r in results), sum(r[3] for r in results))
    if not args.repair:
        assert totals == (36, 25674, 71843), totals
    print('PASS coverage totals', *totals)


if __name__ == '__main__':
    main()
