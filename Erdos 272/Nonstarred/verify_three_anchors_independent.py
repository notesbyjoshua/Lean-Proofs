from itertools import combinations
from math import gcd
from time import perf_counter


def name(a, b, c):
    x, y, z = sorted((a, b, c))
    if x < y < z and y - x != z - y:
        return (1 << x) | (1 << y) | (1 << z)
    return 0


def witnesses(n, a, b):
    gap = b - a
    divisors = [d for d in range(1, gap + 1) if gap % d == 0]
    result = {name(a, b, z) for z in range(n)}
    for d in divisors[:-1]:
        for x in range(n):
            if (x < a or x > b) and (x - a) % d == 0 and gcd(x - a, gap) != d:
                result.add(name(a, a + d, x))
    for d, e in combinations(divisors, 2):
        if e % d != 0:
            result.add(name(a, a + d, a + e))
    result.discard(0)
    return result


def progression_catalogue(n):
    lists = {pair: 0 for pair in combinations(range(n), 2)}
    masks = []
    for first in range(n):
        for step in range(1, n - first):
            members = list(range(first, n, step))
            for k in range(3, len(members) + 1):
                record = members[:k]
                flag = 1 << len(masks)
                masks.append(sum(1 << i for i in record))
                for pair in combinations(record, 2):
                    lists[pair] |= flag
    return masks, lists


def matching_savings(ap_catalogue, ap_indices, witnesses, needed):
    pending = []
    for i, mask in enumerate(ap_catalogue):
        if ap_indices & (1 << i):
            pending.append([w for w in witnesses if mask & w == w])

    # Augment from a free witness toward a progression.
    neighbors = {w: [] for w in witnesses}
    for i, row in enumerate(pending):
        for w in row:
            neighbors[w].append(i)
    assigned = {}

    def augment(witness, seen):
        for i in neighbors[witness]:
            if i in seen:
                continue
            seen.add(i)
            if i not in assigned or augment(assigned[i], seen):
                assigned[i] = witness
                return True
        return False

    for witness in sorted(neighbors, key=lambda w: (len(neighbors[w]), w)):
        augment(witness, set())
        if len(assigned) == needed:
            break
    assert len(set(assigned.values())) == len(assigned)
    assert all(w in pending[i] for i, w in assigned.items())
    return len(assigned)


def verify():
    triples = matchings = 0
    for n in range(6, 74):
        target = n * (n - 1) // 2 + 1
        aps, lines = progression_catalogue(n)
        pair_witnesses = {pair: witnesses(n, *pair) for pair in lines}
        ap_cap = sum(((n - 1) // d + 2) ** 2 // 4 - 3 for d in range(1, (n - 1) // 2 + 1))
        for a, b, c in combinations(range(n), 3):
            triples += 1
            pairs = ((a, b), (a, c), (b, c))
            candidate_aps = lines[pairs[0]] | lines[pairs[1]] | lines[pairs[2]]
            total_aps = candidate_aps.bit_count()
            bound_aps = min(total_aps, ap_cap)
            wa, wb, wc = (pair_witnesses[pair] for pair in pairs)
            if bound_aps + 3 + len(wa) + len(wb) + len(wc) <= target:
                continue
            pool = wa | wb | wc
            if bound_aps + 3 + len(pool) <= target:
                continue
            matchings += 1
            needed = 3 + len(pool) + total_aps - target
            assert matching_savings(aps, candidate_aps, pool, needed) == needed, (n, a, b, c)
    print(f"Independent replay checked {triples} triples of anchors and {matchings} matchings for 6 <= n <= 73.")


if __name__ == "__main__":
    start = perf_counter()
    verify()
    print(f"Wall seconds: {perf_counter() - start:.3f}")
