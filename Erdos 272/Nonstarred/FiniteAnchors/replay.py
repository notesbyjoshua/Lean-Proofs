import gzip
import json
from itertools import combinations
from math import comb
from pathlib import Path
from time import perf_counter


ROOT = Path(__file__).resolve().parent


def ap_masks(n):
    values = {1 << a for a in range(n)}
    for a in range(n):
        for d in range(1, n - a):
            progression = 1 << a
            for b in range(a + d, n, d):
                progression |= 1 << b
                values.add(progression)
    return values


def verify(n):
    moment = perf_counter()
    sets = [s for s in range(1 << n) if s.bit_count() > 1]
    aps = ap_masks(n)
    common = {s: {t for t in sets if t != s and s & t in aps} for s in sets}
    order = sorted(sets, key=lambda s: (-len(common[s]), s))
    idx = {s: i for i, s in enumerate(order)}
    edges = [sum(1 << idx[t] for t in common[s]) for s in order]
    short = n - 1 - (3*n + 2)//10
    avoiding = []
    for x in range(n):
        avoiding.append(sum(1 << i for i, s in enumerate(order)
                            if s.bit_count() <= short and s & (1 << x) == 0))
    proof = gzip.decompress((ROOT / f"N{n}.proof.gz").read_bytes())
    roots = json.loads((ROOT / f"N{n}.roots.json").read_text())
    cursor = root_index = nodes = 0

    def read():
        nonlocal cursor
        symbol = proof[cursor]
        cursor += 1
        return symbol

    def coloring(p):
        vertices = []
        labels = []
        layers = 0
        while p:
            layers += 1
            layer = 0
            possible = p
            while possible:
                v = (possible & -possible).bit_length() - 1
                assert not edges[v] & layer
                flag = 1 << v
                layer |= flag
                vertices.append(v)
                labels.append(layers)
                possible &= ~(edges[v] | flag)
            p ^= layer
        return vertices, labels, layers

    def replay(p, need, uncovered):
        nonlocal nodes
        nodes += 1
        tag = chr(read())
        if tag == "L":
            assert need == 0 and uncovered
        elif tag == "S":
            assert p.bit_count() < need
        elif tag in ("N", "W"):
            c = read()
            assert 0 <= c < n and uncovered & (1 << c) and need > 0
            allowed = p & avoiding[c]
            if tag == "N":
                assert not allowed
                return
            assert allowed
            while allowed:
                flag = allowed & -allowed
                v = flag.bit_length() - 1
                replay(p & edges[v], need - 1, uncovered & order[v])
                p ^= flag
                allowed ^= flag
        else:
            assert tag in ("B", "C")
            vertices, labels, layers = coloring(p)
            if tag == "C":
                assert layers < need
                return
            assert need > 0 and not uncovered
            for v, label in zip(reversed(vertices), reversed(labels)):
                if label < need:
                    break
                replay(p & edges[v], need - 1, 0)
                p ^= 1 << v

    for i, j in combinations(range(len(order)), 2):
        a, b = order[i], order[j]
        if a & b not in aps or (a & b).bit_count() < 6:
            continue
        start = cursor
        uncovered = (1 << n) - 1
        for s in (a, b):
            if s.bit_count() <= short:
                uncovered &= s
        replay(edges[i] & edges[j], comb(n, 2), uncovered)
        assert roots[root_index] == [a, b, cursor - start]
        root_index += 1
    assert cursor == len(proof) and root_index == len(roots)
    print(f"n={n}: {root_index} roots, {nodes} proof nodes, {perf_counter()-moment:.3f} seconds.",
          flush=True)


if __name__ == "__main__":
    for n in range(8, 12):
        verify(n)
