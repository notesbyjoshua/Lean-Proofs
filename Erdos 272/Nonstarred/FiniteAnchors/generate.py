import gzip
import json
from itertools import combinations
from math import comb
from pathlib import Path
from time import perf_counter


ROOT = Path(__file__).resolve().parent


def is_ap(mask):
    if not mask:
        return False
    points = list(bits(mask))
    return len({b - a for a, b in zip(points, points[1:])}) <= 1


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def generate(n):
    moment = perf_counter()
    size = 1 << n
    short = n - 1 - (3*n + 2)//10
    target = comb(n, 2) + 2
    aps = [is_ap(a) for a in range(size)]
    vertices = [a for a in range(size) if a.bit_count() >= 2]
    degree = {a: sum(a != b and aps[a & b] for b in vertices) for a in vertices}
    vertices.sort(key=lambda a: (-degree[a], a))
    edges = [0]*len(vertices)
    for i, j in combinations(range(len(vertices)), 2):
        if aps[vertices[i] & vertices[j]]:
            edges[i] |= 1 << j
            edges[j] |= 1 << i
    miss = [sum(1 << j for j, v in enumerate(vertices) if not v & (1 << c) and v.bit_count() <= short)
            for c in range(n)]
    proof = bytearray()
    roots = []

    def colors(p):
        order = []
        i = 0
        while p:
            i += 1
            q = p
            while q:
                low = q & -q
                v = low.bit_length() - 1
                p ^= low
                q &= ~(low | edges[v])
                order.append((v, i))
        return order

    def exclude(p, k, req):
        if k == 0:
            assert req, (n, p)
            proof.append(ord("L"))
            return
        if p.bit_count() < k:
            proof.append(ord("S"))
            return
        if req:
            c = min(bits(req), key=lambda c: (miss[c] & p).bit_count())
            available = miss[c] & p
            if not available:
                proof.extend((ord("N"), c))
                return
            if colors(p)[-1][1] < k:
                proof.append(ord("C"))
                return
            proof.extend((ord("W"), c))
            for v in bits(available):
                exclude(p & edges[v], k - 1, req & vertices[v])
                p ^= 1 << v
            return
        layers = colors(p)
        if layers[-1][1] < k:
            proof.append(ord("C"))
            return
        proof.append(ord("B"))
        for v, ub in reversed(layers):
            if ub < k:
                return
            exclude(p & edges[v], k - 1, 0)
            p ^= 1 << v

    for i, j in combinations(range(len(vertices)), 2):
        a, b = vertices[i], vertices[j]
        if (a & b).bit_count() < 6 or not aps[a & b]:
            continue
        req = size - 1
        if a.bit_count() <= short:
            req &= a
        if b.bit_count() <= short:
            req &= b
        start = len(proof)
        exclude(edges[i] & edges[j], target - 2, req)
        roots.append([a, b, len(proof) - start])
    raw = bytes(proof)
    (ROOT / f"N{n}.proof.gz").write_bytes(gzip.compress(raw, mtime=0))
    (ROOT / f"N{n}.roots.json").write_text(json.dumps(roots, separators=(",", ":")) + "\n")
    print(f"n={n}: {len(roots)} anchor roots, {len(raw)} proof bytes, {perf_counter()-moment:.3f} seconds.",
          flush=True)


if __name__ == "__main__":
    for n in range(8, 12):
        generate(n)
