import argparse
import gzip
import struct
import subprocess
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from time import perf_counter


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n):
    aps = {1 << x for x in range(n)}
    for start in range(n):
        for step in range(1, n-start):
            progression = 1 << start
            for x in range(start+step, n, step):
                progression |= 1 << x
                aps.add(progression)
    ground = (1 << n)-1
    vertices = [s for s in range(1, ground+1) if s.bit_count() >= 3]
    by_trace = {s: [a for a in aps if a & s == a] for s in vertices}
    extension_counts = [[sum(comb(outside, j) for j in range(max(0, 3-k), outside+1))
                         for k in range(n+1)] for outside in range(n+1)]

    def degree(s):
        outside = n-s.bit_count()
        return sum(extension_counts[outside][a.bit_count()] for a in by_trace[s]) - (s in aps)

    vertices.sort(key=lambda s: (-degree(s), s))
    full = (1 << len(vertices))-1
    pins = {1 << x: sum(1 << i for i, s in enumerate(vertices) if s & (1 << x)) for x in range(n)}
    containing, omitting = [full], [full]
    for s in range(1, ground+1):
        low = s & -s
        containing.append(containing[s ^ low] & pins[low])
        omitting.append(omitting[s ^ low] & ~pins[low])
    edges = []
    for i, s in enumerate(vertices):
        neighbors = 0
        for trace in by_trace[s]:
            neighbors |= containing[trace] & omitting[s ^ trace]
        edges.append(neighbors & ~(1 << i))
    return aps, vertices, edges


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def verify(n, minimum, prefix, at_endpoint=False, kernel=None):
    started = perf_counter()
    aps, vertices, edges = graph(n)
    short = n-1-(3*n+2)//10
    ap_sets = sorted(a for a in aps if a.bit_count() >= 3)
    tests = [sum(1 << i for i, v in enumerate(vertices) if v.bit_count() <= short and not v & (1 << x))
             for x in range(n)]
    for x, y in combinations(range(n), 2):
        pair = (1 << x) | (1 << y)
        tests.append(sum(1 << i for i, v in enumerate(vertices) if not v & pair))
    first_ap = len(tests)
    for t in ap_sets:
        tests.append(sum(1 << i for i, v in enumerate(vertices) if not v & t or v == t))
    endpoints = (1, 1 << (n-1))
    avoiding = [sum(1 << i for i, v in enumerate(vertices) if not v & endpoint) for endpoint in endpoints]

    phi = [sum(gcd(x, y) == 1 for x in range(1, y+1)) for y in range(n)]
    slack = [sum(sum(phi[1:k//d+1])-k//d for d in range(1, k+1)) for k in range(n)]
    proof = gzip.decompress(Path(f"{prefix}.proof.gz").read_bytes())
    roots = [tuple(map(int, line.split())) for line in Path(f"{prefix}.roots").read_text().splitlines()]
    cursor = nodes = root_index = 0

    def node(p, need, unmet, quotas):
        nonlocal cursor, nodes
        nodes += 1
        kind = chr(proof[cursor])
        cursor += 1
        if kind == "L":
            assert need == 0 and unmet
            return
        if kind == "S":
            assert p.bit_count() < need
            return
        arg = None
        if kind in "ENWQ":
            arg = proof[cursor] + 256*proof[cursor+1]
            cursor += 2
        if kind == "E":
            assert arg in (0, 1) and quotas[arg] > min(need, (p & avoiding[arg]).bit_count())
            return
        if kind in "NW":
            assert arg in unmet
            allowed = p & tests[arg]
            if kind == "N":
                assert not allowed
                return
            assert allowed and need > 0
            choice = bits(allowed)
        else:
            assert kind in "BCQ"
            order, colors = [], 0
            uncolored = p
            while uncolored:
                colors += 1
                available = uncolored
                layer = 0
                while available:
                    v = (available & -available).bit_length() - 1
                    assert not layer & edges[v]
                    flag = 1 << v
                    layer |= flag
                    available &= ~(flag | edges[v])
                    order.append((v, colors))
                uncolored ^= layer
            if kind == "C":
                assert colors < need
                return
            if kind == "Q":
                assert arg in (0, 1)
                color_count = len({c for v, c in order if avoiding[arg] & (1 << v)})
                assert color_count < quotas[arg]
                return
            assert need > 0
            choice = (v for v, color in reversed(order) if color >= need)
        for v in choice:
            flag = 1 << v
            remaining = tuple(t for t in unmet if not tests[t] & flag)
            next_quotas = tuple(q - (endpoints[k] & vertices[v] == 0) for k, q in enumerate(quotas))
            node(p & edges[v], need-1, remaining, next_quotas)
            p ^= flag

    index = {v: i for i, v in enumerate(vertices)}
    anchors = []
    for intersection in aps:
        if intersection.bit_count() < minimum:
            continue
        if at_endpoint and not any(intersection & c for c in endpoints):
            continue
        outside = ((1 << n)-1) ^ intersection
        for left in subsets(outside):
            i = index[intersection | left]
            for right in subsets(outside ^ left):
                j = index[intersection | right]
                if i < j:
                    anchors.append((i,j))
    assert len(anchors) == len(roots)
    if kernel:
        payload = bytearray(struct.pack("<4I", len(vertices), len(tests), len(roots), comb(n, 2)))
        mask_bytes = (1 << n)//8
        for group in (edges, tests, avoiding):
            for mask in group:
                payload.extend(mask.to_bytes(mask_bytes, "little"))
    for i, j in sorted(anchors):
        a, b = vertices[i], vertices[j]
        common = a & b
        assert common in aps and common.bit_count() >= minimum
        unmet = []
        anchors = (1 << i) | (1 << j)
        for t, test in enumerate(tests):
            if anchors & test:
                continue
            if t >= first_ap:
                sub = ap_sets[t-first_ap]
                if sub & a != sub and sub & b != sub:
                    continue
            unmet.append(t)
        quotas = tuple(n+1+max([0] + [slack[t.bit_count()-1] for t in (a, b, common) if t in aps and t & c])
                       - (not a & c) - (not b & c) for c in endpoints)
        root_a, root_b, length = roots[root_index]
        assert (root_a, root_b) == (a,b) and length > 0
        candidates = edges[i] & edges[j]
        if kernel:
            payload.extend(struct.pack("<I", length))
            payload.extend(candidates.to_bytes(mask_bytes, "little"))
            payload.extend(struct.pack(f"<{3+len(unmet)}I", *quotas, len(unmet), *unmet))
        else:
            start = cursor
            node(candidates, comb(n, 2), tuple(unmet), quotas)
            assert cursor-start == length
        root_index += 1
    if kernel:
        payload.extend(proof)
        result = subprocess.run([str(kernel.resolve()), str(n)], input=payload, check=True, stdout=subprocess.PIPE)
        print(f"{n} ≥{minimum}: {result.stdout.decode().strip()} Replay {perf_counter()-started:.3f} s.", flush=True)
        return
    assert root_index == len(roots) and cursor == len(proof)
    print(f"{n} ≥{minimum}: {root_index} roots, {nodes} nodes, {cursor} bytes. Replay {perf_counter()-started:.3f} s.",
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, choices=(12, 13, 14))
    parser.add_argument("minimum", type=int)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--endpoint", action="store_true")
    parser.add_argument("--kernel", type=Path)
    args = parser.parse_args()
    if not 6 <= args.minimum < args.n:
        parser.error("minimum must be between six and n-1")
    verify(args.n, args.minimum, args.prefix, args.endpoint, args.kernel)
