"""Exact checks for the finite ranges and the explicit rank obstruction."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, prod


def is_ap(points):
    a = sorted(points)
    return bool(a) and (len(a) <= 2 or len({y - x for x, y in zip(a, a[1:])}) == 1)


def pairs(points):
    return set(combinations(sorted(points), 2))


def hull(triple):
    a, b, c = sorted(triple)
    return set(range(a, c + 1, gcd(b - a, c - a)))


assert hull({-4, 0, 2}) == {-4, -2, 0, 2}
assert not is_ap(set()) and is_ap({-4}) and is_ap({-4, 2})
assert not is_ap({-4, 0, 2})

phi = {m: sum(gcd(i, j) == 1 for j in range(1, m + 1) for i in range(1, j + 1))
       for m in range(2, 55)}
assert all(4 * phi[m] >= m * m + 2 * m for m in range(2, 26))
values = {}
for t in range(2, 24):
    for l in range(2, t + 1):
        for m in range(7 * t // 3 + 1, 55):
            j = sum(gcd(i, k) > 1 for i in range(1, l + 1) for k in range(1, m + 1))
            values[t, l, m] = j - phi[l] + l - phi[m] + m + t * (t + 1) // 2
assert len(values) == 4306 and max(values.values()) == 0
assert [key for key, value in values.items() if value == 0] == [(2, 2, 5), (2, 2, 6)]
print("Capacity: 4306 cases, maximum 0, equality at (2,2,5) and (2,2,6)")

primes = [p for p in range(2, 48) if all(p % d for d in range(2, p) )]
k = prod(primes)
product = prod(1 - Q(1, p * p) for p in primes)
tail = sum(Q(1, i * i) for i in range(48, 1001) if gcd(i, k) == 1) + Q(1, 2000)
loss = 2 * sum(Q(1, prod(c)) for r in range(2, len(primes) + 1, 2)
               for c in combinations(primes, r))
assert product > Q("0.6102889") and tail < Q("0.004251") and loss < Q("2.54")
assert Q(1, 25) + Q(1, 49) + (Q(1, 8) + Q(1, 10)) / 6 < Q(1, 10)
assert 1950060 * 113**2 * 25 < 2**112
print("Prime sieve: all three rational comparisons pass")

family = []
weights = []
for d, sign in [(3, 1), (2, -1)]:
    progression = list(range(0, 13, d))
    family.extend(map(set, [progression, progression[:-1], progression[1:], progression[1:-1]]))
    weights.extend([sign, -sign, -sign, sign])
family.append({0, 2, 3, 4})
weights.append(0)
assert len({frozenset(a) for a in family}) == 9
assert not set.intersection(*family)
assert all(is_ap(a & b) for a, b in combinations(family, 2))
shadow = set.union(*(pairs(a) for a in family))
assert sum(weights) == 0 and any(weights)
assert all(sum(w for a, w in zip(family, weights) if p in pairs(a)) == 0 for p in shadow)
print(f"Example 15.2: 36 AP intersections, {len(shadow)} shadow pairs, exact row dependence")

intervals = [set(range(-l, r + 1)) for l in range(4) for r in range(4) if l + r >= 3]
window = [{-2, -1, 0, 1}, {-1, 0, 1, 2}, {-2, -1, 0, 1, 2}]
positive = 0
for mask in range(1 << len(intervals)):
    rooted = [a for i, a in enumerate(intervals) if mask >> i & 1]
    supplies = {(x, y) for a in rooted for x, y in pairs(a - {0})
                if gcd(x, y) == 1 and not is_ap({x, y, 0})}
    defect = len(rooted) - len(supplies)
    assert defect <= 1
    if defect == 1:
        assert all(a in rooted for a in window)
        positive += 1
assert positive
print(f"Rooted intervals: {1 << len(intervals)} subcollections, {positive} positive lines")

for s in range(2, 12):
    n3, n4 = (sum(is_ap(a) for a in combinations(range(s), j)) for j in (3, 4))
    assert n3 + n4 + n4 // 3 == (s - 1) * (s - 2) // 2
