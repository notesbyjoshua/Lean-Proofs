from itertools import combinations
from time import perf_counter

from verify_three_anchors_independent import progression_catalogue, witnesses


def savings(aps, selected, pool, target):
    order = [aps[i] for i in range(len(aps)) if selected & (1 << i)]
    neighbors = {t: [i for i, ap in enumerate(order) if t & ap == t] for t in pool}
    owner = {}

    def augment(t, seen):
        for i in neighbors[t]:
            if i in seen:
                continue
            seen.add(i)
            if i not in owner or augment(owner[i], seen):
                owner[i] = t
                return True
        return False

    for t in sorted(neighbors, key=lambda t: (len(neighbors[t]), t)):
        augment(t, set())
        if len(owner) >= target:
            break
    assert len(owner) == len(set(owner.values()))
    assert all(order[i] & t == t for i, t in owner.items())
    count = len(owner)
    remaining = [i for i in range(len(order)) if i not in owner]
    while remaining and count < target:
        i = remaining.pop()
        for j in reversed(remaining):
            if order[i] & order[j] == 0:
                count += 1
                remaining.remove(j)
                break
    return count


def verify():
    positions = catalogues = matchings = 0
    for n in range(6, 33):
        target = n * (n - 1) // 2 + 1
        aps, lines = progression_catalogue(n)
        pair_witness = {pair: witnesses(n, *pair) for pair in lines}
        ap_cap = sum(((n - 1) // d + 2) ** 2 // 4 - 3 for d in range(1, (n - 1) // 2 + 1))

        def pair(x, y):
            return (x, y) if x < y else (y, x)

        for a, b, c, d in combinations(range(n), 4):
            for (x, z), (y, w) in (((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))):
                positions += 1
                patterns = ((x,y,z,w), (x,w,z,y), (z,y,x,w), (z,w,x,y))
                rows = []
                raw = 0
                for p, q, r, s in patterns:
                    ids = lines[pair(p,q)] & ~(lines[pair(p,r)] | lines[pair(p,s)])
                    raw += len(pair_witness[pair(p,q)])
                    rows.append(ids)
                if 1 + min(ap_cap, sum(row.bit_count() for row in rows)) + raw <= target:
                    continue
                catalogues += 1
                pools = []
                for p, q, r, s in patterns:
                    forbidden = (1 << r) | (1 << s)
                    pools.append({t for t in pair_witness[pair(p,q)] if t & forbidden == 0})
                for support in ((0,3), (1,2), (0,1,2), (0,1,3), (0,2,3), (1,2,3), (0,1,2,3)):
                    pool = set()
                    selected = 0
                    for i in support:
                        pool.update(pools[i])
                        selected |= rows[i]
                    ap_count = selected.bit_count()
                    pair_count = int(len(support) == 3)
                    if pair_count + len(pool) + min(ap_cap, ap_count) <= target:
                        continue
                    needed = pair_count + len(pool) + ap_count - target
                    matchings += 1
                    assert savings(aps, selected, pool, needed) >= needed, (n,a,b,c,d,support)
    print(f"Independent replay: {positions} partitions, {catalogues} catalogues, {matchings} matchings.")


if __name__ == "__main__":
    start = perf_counter()
    verify()
    print(f"Wall seconds: {perf_counter() - start:.3f}")
