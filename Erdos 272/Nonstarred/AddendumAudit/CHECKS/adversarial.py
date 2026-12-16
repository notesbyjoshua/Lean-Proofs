"""Deterministic small checks. Assertions are diagnostics, never proof premises."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path
from random import Random
import json

from finite_test import max_divisors, private_lower, test


def subsets(points, minimum=0):
    points = tuple(sorted(points))
    for size in range(minimum, len(points) + 1):
        yield from map(frozenset, combinations(points, size))


def is_ap(points):
    seq = sorted(points)
    return bool(seq) and len({y - x for x, y in zip(seq, seq[1:])}) <= 1


def hull(points):
    start, end = min(points), max(points)
    step = gcd(*(x - start for x in points))
    return frozenset(range(start, end + 1, step)) if step else frozenset({start})


def shadow(family):
    return {pair for a in family for pair in subsets(a, 2) if len(pair) == 2}


def all_cliques(order):
    def walk(chosen, compatible):
        if chosen:
            yield tuple(chosen)
        for i, a in enumerate(compatible):
            yield from walk(chosen + [a], [b for b in compatible[i+1:] if is_ap(a & b)])
    return walk([], list(subsets(range(1, order + 1), 1)))


def random_maximal_families(order, count, rng):
    domain = list(subsets(range(1, order + 1), 1))
    for _ in range(count):
        rng.shuffle(domain)
        family = []
        for a in domain:
            if all(is_ap(a & b) for b in family):
                family.append(a)
        yield tuple(family)


def line_check():
    total = positive = 0
    for l, r in [(0, 4), (1, 4), (2, 4), (3, 4), (4, 3), (3, 3)]:
        intervals = [(a, b) for a in range(l+1) for b in range(r+1) if a+b >= 3]
        coords = list(combinations([x for x in range(-l, r+1) if x], 2))
        masks = [sum(1 << i for i, (x, y) in enumerate(coords)
                     if -a <= x < y <= b and gcd(x, y) == 1 and not is_ap({0,x,y}))
                 for a, b in intervals]
        required = sum(1 << i for i, p in enumerate(intervals) if p in {(1,2),(2,1),(2,2)})
        unions = [0] * (1 << len(intervals))
        for f in range(len(unions)):
            if f:
                bit = f & -f
                unions[f] = unions[f ^ bit] | masks[bit.bit_length()-1]
            defect = f.bit_count() - unions[f].bit_count()
            assert defect <= 1, (l, r, f)
            if defect == 1:
                assert required.bit_count() == 3 and f & required == required
                positive += 1
            total += 1
    print(f'Primitive supply: {total} scaled interval subfamilies, {positive} positive lines')


def coordinates():
    cases = hull_cases = 0
    for n in range(3, 100):
        dmax = max_divisors(n)
        for k in range(2, min(n, 15)):
            for delta in range(1, n):
                divs = [j for j in range(1, min(delta, k-1)+1) if delta % j == 0]
                pts = {Fraction(i,j) for j in divs for i in range(j-k+1,k)}
                assert {0,1} <= pts
                assert len(pts) <= 2*(k-1)*dmax and sum(0 < p < 1 for p in pts) <= k*dmax
                cases += 1
    for a in subsets(range(-4, 6), 2):
        for u, v in combinations(sorted(a), 2):
            other = a - {u,v}
            premise = (all(hull({u,v,z}) <= a for z in other) and
                       all(hull({u,v,z,w}) <= a for z,w in combinations(other,2)))
            assert not premise or is_ap(a), (a,u,v)
            hull_cases += 1
    print(f'Codegree normalization: {cases} rational grids; {hull_cases} fixed-pair hull closure tests')


def forest_patterns():
    steps = {1, 2, 3, 6}
    signed = {sign*d for d in (1, 2, 3, 4, 6, 12) for sign in (-1,1)}
    masks = [x for x in subsets(signed) if all(len(x & {-2*d,-d,d,2*d}) >= 2 for d in steps)]
    minima = [x for x in masks if len(x) == len(steps)]
    assert minima == [frozenset({-2,2,-6,6})]
    print('Dyadic omissions: two disjoint two-edge paths, unique minimizing signed subset')


def exceptional_witness(a, c, b):
    # Choosing any one hitting point is allowed by the proof.
    b0 = min(a & b)
    sign = 1 if b0 > c else -1
    delta = (b0-c)*sign
    a = {(x-c)*sign for x in a}
    left = {x for x in a if 0 <= x <= delta}
    if is_ap(left):
        d = sorted(left)[1]
        assert all(z % d == 0 for z in a)
        z = next(z for z in sorted(a) if not hull({0,d,z}) <= a)
        return frozenset({c,c+sign*d,c+sign*z})
    divs = [d for d in range(1,delta+1)
            if delta % d == 0 and set(range(0,delta+1,d)) <= a]
    d1,d2 = next((u,v) for u,v in combinations(divs,2) if gcd(u,v) not in divs)
    g = gcd(d1,d2)
    assert g not in a and delta % (d1*d2//g) == 0
    assert not hull({0,d1,d2}) <= a
    return frozenset({c,c+sign*d1,c+sign*d2})


def root_resources(rooted, avoid, c):
    v = set.union(*(set(a) for a in rooted)) - {c}
    om = set.union(*(v-b for b in avoid))
    demand = Counter()
    supply = {}
    private = set()
    for a in rooted:
        if len(a) < 4:
            continue
        if is_ap(a):
            d = sorted(a)[1] - min(a)
            demand[d] += 1
            supply.setdefault(d,set()).update(
                p for p in shadow([a-{c}]) if gcd(*(x-c for x in p)) == d and not is_ap(p|{c}))
        else:
            chosen = next(p for p in sorted(shadow([a-{c}]),key=lambda x:tuple(sorted(x)))
                          if not hull(p|{c}) <= a)
            assert chosen not in private
            private.add(chosen)
    primitive = set().union(*supply.values())
    assert len(primitive) == sum(map(len,supply.values())) and not primitive & private
    shadow0 = shadow(rooted)
    good = {p for p in shadow0 if c not in p and is_ap(p|{c}) and any(not (p & b) for b in avoid)}
    assert not good & (primitive | private)
    assert not {frozenset(p|{c}) for p in primitive|private|good} & set(rooted)
    p = sum(demand[d]-len(supply[d]) == 1 for d in demand)
    assert len(rooted) <= len(shadow0)-len(om)+p-len(good)
    assert all(len(v-b) >= p for b in avoid)
    assert len({frozenset(v-b) for b in avoid if len(v-b)==p}) <= 1
    if len(om) == p+1:
        assert len({frozenset(b & v) for b in avoid}) <= 2


def check_family(family, n, stats):
    pairs = shadow(family)
    assert all(is_ap(a & b) for a,b in combinations(family,2))
    common = set.intersection(*(set(a) for a in family))
    k = max([2] + [len(a & b) for a,b in combinations(family,2)])
    dmax = max_divisors(n)
    bound = n - 2 + (1+dmax)*comb(2*(k-1)*dmax,2)
    for uv in pairs:
        assert sum(uv <= a for a in family) <= bound
    counts = Counter(t for a in family for t in combinations(sorted(a),3))
    for a in family:
        assert sum(counts[t] == 1 for t in combinations(sorted(a),3)) >= private_lower(len(a),k*dmax)
    if common:
        stats['starred'] += 1
        return
    stats['nonstarred'] += 1
    for c in set.union(*(set(a) for a in family)):
        rooted = [a for a in family if c in a]
        avoid = [a for a in family if c not in a]
        root_resources(rooted,avoid,c)
        root_shadow = shadow(rooted)
        v = set.union(*(set(a) for a in rooted)) - {c}
        z = set.union(*(set(a) for a in avoid)) - v
        e = len(pairs - root_shadow)
        assert len(z) <= e
        if len(avoid) <= 3:
            assert len(family) <= len(pairs)+1
            stats[f'{len(avoid)} avoider(s)'] += 1
        i = set.intersection(*(set(a) for a in avoid))
        if len(avoid) >= 2 and i and all(max(x)-min(x)+1 == len(x)
               for a,b in combinations(avoid, 2) for x in [a & b]):
            if all(max(a)-min(a)+1 != len(a) for a in avoid):
                assert len(family) <= len(pairs) + (len(avoid) == 2)
                stats['noninterval core'] += 1
        # Selection is tested against the original avoider and rooted members.
        for b in avoid:
            selected, exceptional = set(), set()
            for a in rooted:
                if is_ap(a):
                    continue
                ps = [p for p in shadow([a - {c}]) if p & b and not hull(p | {c}) <= a]
                if ps:
                    p = min(ps, key=lambda s: tuple(sorted(s)))
                    assert p not in selected
                    selected.add(p)
                else:
                    witness = exceptional_witness(a,c,b)
                    assert not hull(witness) <= a and all(not witness <= other for other in family if other != a)
                    assert witness not in exceptional
                    exceptional.add(witness)
            assert len(selected) <= comb(n-1,2) - comb(n-1-len(b),2)
            assert len(exceptional) <= 2*n*sum(Fraction(1,j) for j in range(1,n+1))**2 + 4*n*sum(
                Fraction(1,j) for j in range(1,n+1))
            assert comb(n-1-len(b),2) <= comb(n,2)-len(rooted)+2*n*(k-1)+len(exceptional)


def finite_recurrence_check(family, n, k):
    # A greedy vertex cover is certified by testing all long edges afterward.
    edges = [(a,b) for a,b in combinations(family,2) if len(a & b) > k]
    cover = set()
    for a,b in edges:
        if not ({a,b} & cover):
            cover.add(a)
    assert all({a,b} & cover for a,b in edges)
    retained = [a for a in family if a not in cover]
    if not retained:
        return False
    # Use a lower bound on the actual retained size for a direct recurrence test.
    b = comb(n,2)+2-len(retained)
    _, trace = test(n,k,b)
    s = min(retained,key=len)
    c = max(sorted(s),key=lambda x: sum(x in a for a in retained))
    degree = sum(c in a for a in retained)
    assert all(d <= degree and all(t <= len(a) for a in retained if c not in a) for d,t in trace)
    return bool(set.intersection(*(set(a) for a in retained)) and
                not set.intersection(*(set(a) for a in family)))


def rank_witness():
    b, c = frozenset({0,3,6,9,12}), frozenset({0,2,4,6,8,10,12})
    sets, coefficients = [], []
    for x, sign in [(b,1),(c,-1)]:
        sets.extend([x,x-{max(x)},x-{min(x)},x-{min(x),max(x)}])
        coefficients.extend([sign,-sign,-sign,sign])
    sets.append(frozenset({0,2,3,4}))
    coefficients.append(0)
    assert len(set(sets)) == 9 and not set.intersection(*(set(a) for a in sets))
    assert all(is_ap(a & b) for a,b in combinations(sets,2))
    assert not sum(coefficients) and all(not sum(w for a,w in zip(sets,coefficients) if p <= a)
                                         for p in shadow(sets))
    return {'sets':list(map(sorted,sets)), 'coefficients':coefficients, 'shadow_size':len(shadow(sets))}


if __name__ == '__main__':
    line_check()
    coordinates()
    forest_patterns()
    stats = Counter()
    rng = Random(272)
    count = deleted_starred = 0
    for n in range(3, 10):
        if n <= 4:
            fams = all_cliques(n)
        else:
            fams = random_maximal_families(n, 60, rng)
        for f in fams:
            try:
                check_family(f,n,stats)
                deleted_starred += finite_recurrence_check(f,n,2)
            except AssertionError:
                print('Reproducer:', n, [sorted(a) for a in f], flush=True)
                raise
            count += 1
    special = [{1,2,3,4}, {2,5,6}, {3,5,6}, {4,5,6}]
    check_family(tuple(map(frozenset,special)),6,stats)
    print(f'Families: {count} from exhaustive n=3,4 and 60 seeded greedy draws for each n=5..9; one added core case')
    print('Scope counts:', dict(sorted(stats.items())), 'deletions becoming starred:', deleted_starred)
    rank = rank_witness()
    baseline = json.loads((Path(__file__).resolve().parents[1] / 'COUNTEREXAMPLES/rank-obstruction.json').read_text())
    assert rank == baseline
    print('Rank obstruction: 36 admissible intersections and exact dependence on', rank['shadow_size'], 'pair columns')
