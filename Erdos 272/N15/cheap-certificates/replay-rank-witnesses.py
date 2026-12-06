"""Replay local rank-deficit witnesses with exact integer arithmetic."""

import argparse
from functools import cache
import json
from pathlib import Path

N = 15
SCALE = 65536
APS_BY_SIZE = {
    k: sorted({sum(1 << (a + d*i) for i in range(k))
               for d in range(1, N) for a in range(N - (k-1)*d)})
    for k in range(1, N + 1)
}
APS = set().union(*APS_BY_SIZE.values())
CORES = APS_BY_SIZE[7]
POSITIVE = [0] + [p for k in (2, 7, 11, 15) for p in APS_BY_SIZE[k]]
NEGATIVE = [p for k in (1, 3, 4, 6, 8, 12, 14) for p in APS_BY_SIZE[k]]


def require(condition, message):
    if not condition:
        raise ValueError(message)


@cache
def base(mask):
    require(0 <= mask < 1 << len(CORES) and mask.bit_count() >= 4, "Invalid core mask")
    yes = [p for i, p in enumerate(CORES) if mask >> i & 1]
    no = [p for i, p in enumerate(CORES) if not (mask >> i & 1)]
    raw = {a for a in range(1, 1 << N) if a.bit_count() >= 2
           and all((a & p) == 0 or (a & p) in APS for p in yes)
           and all((a & p) != p for p in no)}
    long = sorted(APS_BY_SIZE[11] + APS_BY_SIZE[15])
    long = [p for p in long if any((a & p) == p for a in raw)]
    return raw, [None, 0] + APS_BY_SIZE[2] + yes + long


@cache
def rounded_weight(a):
    g = sum((p & a) == p for p in POSITIVE) - sum((p & a) == p for p in NEGATIVE)
    require(a not in APS and g > 0, "Weight requires a positive-kernel row")
    return (SCALE + g - 1) // g


def color_bound(weights):
    groups = []
    for a in sorted(weights, key=lambda a: (-weights[a], a)):
        for group in groups:
            if all((a & b) not in APS for b in group):
                group.append(a)
                break
        else:
            groups.append([a])
    require(set().union(*map(set, groups)) == weights.keys(), "Color cover is incomplete")
    require(all((a & b) not in APS for g in groups for i, a in enumerate(g) for b in g[:i]),
            "A color class contains compatible masks")
    return sum(max(weights[a] for a in g) for g in groups)


def comparison(entries, evals):
    n = len(entries)
    diag = []
    cross = [[0]*n for _ in range(n)]
    for i in range(n):
        norm = sum(c*c for c in entries[i].values())
        diag.append(SCALE*norm - color_bound({a: rounded_weight(a)*v*v for a, v in evals[i].items()}))
        for j in range(i):
            g = SCALE*sum(v*entries[j].get(k, 0) for k, v in entries[i].items())
            prod = {a: v*evals[j][a] for a, v in evals[i].items() if a in evals[j]}
            up = color_bound({a: rounded_weight(a)*v for a, v in prod.items() if v > 0})
            down = color_bound({a: -rounded_weight(a)*v for a, v in prod.items() if v < 0})
            both = color_bound({a: rounded_weight(a)*abs(v) for a, v in prod.items()})
            cross[i][j] = cross[j][i] = min(abs(g) + both, max(abs(g + down), abs(g - up)))
    return diag, cross


def positive(diag, cross):
    if min(diag) <= 0:
        return False
    if len(diag) == 1:
        return True
    a, b = diag[:2]
    p = cross[0][1]
    if len(diag) == 2:
        return a*b > p*p
    if len(diag) == 3:
        c, q, r = diag[2], cross[0][2], cross[1][2]
        second = a*b - p*p
        return second > 0 and (a*r+p*q)**2 < second*(a*c-q*q)
    return all(x > sum(row) for x, row in zip(diag, cross))


def replay(row):
    mask = row['mask']
    raw, cols = base(mask)
    pool, selected = set(row['pool']), set(row['selected'])
    require(len(pool) == len(row['pool']) and len(selected) == len(row['selected']), "Repeated mask")
    require(selected <= pool <= raw, "Masks lie outside the prescribed pools")
    require(all((a & b) in APS for a in selected for b in pool if a != b), "Branch compatibility failed")
    budget = len(cols) - 1 - 110
    require(budget >= 0 and len(row['directions']) == budget + 1, "Incorrect direction count")
    entries = [dict(u) for u in row['directions']]
    for original, entry in zip(row['directions'], entries):
        require(len(original) == len(entry) and entry, "Empty direction or repeated coordinate")
        require(all(0 < k < len(cols) and 0 < abs(v) <= 1 for k, v in entry.items()), "Invalid coefficient")
    evals = [{a: s for a in pool if (s := sum(v for k, v in u.items() if (a & cols[k]) == cols[k]))}
             for u in entries]
    require(all(a not in APS for q in evals for a in q), "A direction distinguishes an AP row")
    diag, cross = comparison(entries, evals)
    require(positive(diag, cross), "The comparison quadratic is not positive by the selected test")
    return mask, len(selected), len(pool), budget, diag, cross


def replay_packing(example):
    raw, _ = base(example['mask'])
    chosen = [c for i, c in enumerate(CORES) if example['mask'] >> i & 1]
    core = chosen[example['core_index']]
    outside = [i for i in range(N) if not (core >> i & 1)]
    aps = [p for p in APS if (p & core) == core]
    require(len(outside) == 8, "Expected an eight-point complement")
    items = {}
    for a, footprint, weight in example['rows']:
        require(a in raw and a not in APS and (a & core) == core and weight >= 0, "Invalid packing item")
        supported = core
        for p in aps:
            if (p & a) == p:
                supported |= p
        expected = sum(1 << k for k, i in enumerate(outside) if (a & ~supported) >> i & 1)
        require(footprint == expected and footprint != 0, "Incorrect private-point footprint")
        items[footprint] = max(items.get(footprint, 0), weight)
    table = example['table']
    require(len(table) == 256 and min(table) >= 0 and table[-1] == example['group_bound'], "Invalid table")
    for room, value in enumerate(table):
        for footprint, weight in items.items():
            if footprint & room == footprint:
                require(table[room ^ footprint] + weight <= value, "Failed packing transition")
    return len(example['rows']), len(items), table[-1]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('witnesses', type=Path)
    ap.add_argument('--packing-example', type=Path)
    args = ap.parse_args()
    for line in args.witnesses.read_text().splitlines():
        print(json.dumps(replay(json.loads(line))))
    if args.packing_example is not None:
        print(json.dumps(replay_packing(json.loads(args.packing_example.read_text()))))


if __name__ == '__main__':
    main()
