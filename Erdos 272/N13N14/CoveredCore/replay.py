import argparse
import gzip
import struct
import subprocess
import sys
from itertools import combinations
from math import comb
from pathlib import Path
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Nonstarred"))
from EndpointAnchors.replay import graph, subsets


def full_graph(n):
    aps = {1 << x for x in range(n)}
    for x in range(n):
        for d in range(1, n-x):
            a = 1 << x
            for y in range(x+d, n, d):
                a |= 1 << y
                aps.add(a)
    vertices = [s for s in range(1 << n) if s.bit_count() >= 2]
    traces = {s: [a for a in aps if a & s == a] for s in vertices}

    def degree(s):
        extensions = 1 << (n-s.bit_count())
        return len(traces[s])*extensions - s.bit_count() - (s in aps)

    vertices.sort(key=lambda s: (-degree(s), s))
    full = (1 << len(vertices))-1
    containing, omitting = [full], [full]
    has = {1 << c: sum(1 << i for i, s in enumerate(vertices) if s & (1 << c)) for c in range(n)}
    for s in range(1, 1 << n):
        low = s & -s
        containing.append(containing[s ^ low] & has[low])
        omitting.append(omitting[s ^ low] & ~has[low])
    edges = []
    for i, s in enumerate(vertices):
        row = 0
        for t in traces[s]:
            row |= containing[t] & omitting[s ^ t]
        edges.append(row & ~(1 << i))
    return aps, vertices, edges


def common_tests(n, vertices, aps):
    short = n-1-(3*n+2)//10
    tests = [sum(1 << i for i, s in enumerate(vertices) if not s & (1 << c) and s.bit_count() <= short)
             for c in range(n)]
    for a, b in combinations(range(n), 2):
        pair = (1 << a) | (1 << b)
        tests.append(sum(1 << i for i, s in enumerate(vertices) if not s & pair))
    first_ap = len(tests)
    for t in sorted(s for s in aps if s.bit_count() >= 3):
        tests.append(sum(1 << i for i, s in enumerate(vertices) if s == t or not s & t))
    endpoints = (1, 1 << (n-1))
    avoiding = tuple(sum(1 << i for i, s in enumerate(vertices) if not s & q) for q in endpoints)
    return tests, first_ap, avoiding


def path_cases(aps, vertices, edges, tests, first_ap):
    n, ground = 12, (1 << 12)-1
    index = {s: i for i, s in enumerate(vertices)}
    six = sorted(s for s in aps if s.bit_count() == 6)
    for intersection in aps:
        if intersection.bit_count() <= 6:
            continue
        outside = ground ^ intersection
        for x in subsets(outside):
            a = index[intersection | x]
            for y in subsets(outside ^ x):
                b = index[intersection | y]
                edges[a] &= ~(1 << b)
    endpoints = (1, 1 << (n-1))
    ap_sets = sorted(s for s in aps if s.bit_count() >= 3)
    bonuses = [comb(k, 2)+k-sum(k//d for d in range(1, k+1)) for k in range(n)]

    def reflect(mask):
        return int(f"{mask:012b}"[::-1], 2)

    for i, a in enumerate(vertices):
        traces = {t: [index[s] for x in subsets(ground ^ a) if (s := t | x) != a]
                  for t in six if t & a == t}
        for u, v in combinations(traces, 2):
            if (a, u, v) > (reflect(a), *sorted((reflect(u), reflect(v)))):
                continue
            left = right = 0
            for j in traces[u]:
                for k in traces[v]:
                    intersection = vertices[j] & vertices[k]
                    if intersection in aps and intersection.bit_count() < 6:
                        left |= 1 << j
                        right |= 1 << k
            if not left:
                continue
            unmet = [t for t, test in enumerate(tests) if not (test >> i) & 1
                     and (t < first_ap or ap_sets[t-first_ap] & a == ap_sets[t-first_ap])]
            quotas = [n+1+max([0] + [bonuses[t.bit_count()-1] for t in (a, u, v) if t in aps and t & c])
                      - (not a & c) for c in endpoints]
            yield (a, u, v), edges[i], unmet, quotas, (left, right)


def star_cases(n, present, aps, vertices, tests):
    index = {s: i for i, s in enumerate(vertices)}
    six = [s for s in aps if s.bit_count() == 6]
    has_six = sum(1 << i for i, s in enumerate(vertices) if any(t & s == t for t in six))
    pairs = list(combinations(range(n), 2))
    short = n-1-(3*n+2)//10
    for x in range(n):
        for y in range(n):
            if x == y or (x, y) > (n-1-x, n-1-y):
                continue
            anchor = (1 << x) | (1 << y)
            candidates = 0
            for i, s in enumerate(vertices):
                if s.bit_count() == 2 and not s & (1 << x):
                    continue
                if present and s & anchor and s != anchor or not present and (s & anchor).bit_count() == 1:
                    candidates |= 1 << i
            required = list(range(n)) + [n+i for i, pair in enumerate(pairs) if x not in pair]
            unmet = [i for i in required if not present or not tests[i] & (1 << index[anchor])]
            quotas = [n+1-(short if x == c else 1) - (present and c not in (x, y)) for c in (0, n-1)]
            yield (x, y), candidates, unmet, quotas, (has_six & candidates,)


def core_cases(n, aps, vertices, edges, tests, aps_ordered, base_tests):
    assert n == 13
    index = {s: i for i, s in enumerate(vertices)}
    first_ap = n+comb(n, 2)
    endpoints = (1, 1 << (n-1))
    bonuses = [comb(k, 2)+k-sum(k//d for d in range(1, k+1)) for k in range(n)]

    def reflect(mask):
        return int(f"{mask:013b}"[::-1], 2)

    for core in sorted(a for a in aps if a.bit_count() == 7):
        if core > reflect(core):
            continue
        anchors = [core]
        anchors.extend(a for a in vertices if a != core and a & core == core and
                       (core == reflect(core) or a <= reflect(a)))
        for anchor in anchors:
            is_core_member = anchor == core
            candidates = edges[index[anchor]]
            candidates &= sum(1 << i for i, s in enumerate(vertices)
                             if s.bit_count() >= 3 and (is_core_member or s != core))
            unmet = []
            for t, test in enumerate(tests[:base_tests]):
                if test >> index[anchor] & 1:
                    continue
                if t < first_ap or (aps_ordered[t-first_ap] & anchor == aps_ordered[t-first_ap]):
                    unmet.append(t)
            for c in range(n):
                unmet.extend([base_tests+c] * (4-int(not anchor & (1 << c))))
            quotas = [n+1+(bonuses[6] if core & endpoint else 0)-(not anchor & endpoint)
                      for endpoint in endpoints]
            yield (int(is_core_member), core, anchor), candidates, unmet, quotas, ()


def payload_for(n, mode, prefix):
    aps, vertices, edges = graph(n) if mode == "paths" else full_graph(n)
    if mode == "core":
        for i, s in enumerate(vertices):
            for j in range(i+1, len(vertices)):
                if (s & vertices[j]).bit_count() >= 9:
                    edges[i] &= ~(1 << j)
                    edges[j] &= ~(1 << i)
    tests, first_ap, avoiding = common_tests(n, vertices, aps)
    if mode == "paths":
        cases = list(path_cases(aps, vertices, edges, tests, first_ap))
    else:
        if mode == "core":
            aps_ordered = sorted(s for s in aps if s.bit_count() >= 3)
            base_tests = len(tests)
            tests.extend(sum(1 << i for i, s in enumerate(vertices) if not s & (1 << c)) for c in range(n))
            cases = list(core_cases(n, aps, vertices, edges, tests, aps_ordered, base_tests))
        else:
            cases = list(star_cases(n, mode == "present", aps, vertices, tests))
    roots = [tuple(map(int, line.split())) for line in Path(f"{prefix}.roots").read_text().splitlines()]
    proof = bytearray(gzip.decompress(Path(f"{prefix}.proof.gz").read_bytes()))
    assert len(cases) == len(roots)
    base = len(tests)
    records = bytearray()
    cursor = 0

    def write_mask(buf, mask):
        buf.extend(mask.to_bytes((1 << n)//8, "little"))

    for (anchor, candidates, unmet, quotas, extra), root in zip(cases, roots, strict=True):
        length = root[-1]
        assert anchor == root[:-1] and length > 0
        offset = len(tests)-base
        unmet.extend(range(len(tests), len(tests)+len(extra)))
        tests.extend(extra)
        records.extend(struct.pack("<I", length))
        write_mask(records, candidates)
        records.extend(struct.pack(f"<{3+len(unmet)}I", *quotas, len(unmet), *unmet))
        end = cursor+length
        while cursor < end:
            tag = chr(proof[cursor])
            assert tag in "SLENWQCBD"
            cursor += 1
            if tag in "ENWQD":
                assert cursor+2 <= end
                arg = struct.unpack_from("<H", proof, cursor)[0]
                if tag in "NW":
                    assert arg < base+len(extra)
                    if arg >= base:
                        struct.pack_into("<H", proof, cursor, arg+offset)
                cursor += 2
        assert cursor == end
    assert cursor == len(proof)
    need = comb(n, 2)+(2 if mode == "missing" else 1)
    payload = bytearray(struct.pack("<4I", len(vertices), len(tests), len(roots), need))
    for group in (edges, tests, avoiding):
        if group is tests:
            for mask in group:
                write_mask(payload, mask)
            repeat = [0xFFFFFFFF]*(len(group)-n) if mode == "core" else [0xFFFFFFFF]*len(group)
            if mode == "core":
                repeat.extend(range(n))
            payload.extend(struct.pack(f"<{len(repeat)}I", *repeat))
            continue
        for mask in group:
            write_mask(payload, mask)
    payload.extend(records)
    payload.extend(proof)
    return payload


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prefix", type=Path)
    parser.add_argument("kernel", type=Path)
    parser.add_argument("--order", type=int, default=12, choices=(12, 13, 14))
    parser.add_argument("--mode", default="paths", choices=("paths", "present", "missing", "core"))
    args = parser.parse_args()
    if (args.mode == "paths" and args.order != 12) or (args.mode == "core" and args.order != 13):
        parser.error("certificate mode is unavailable at this order")
    started = perf_counter()
    payload = payload_for(args.order, args.mode, args.prefix)
    result = subprocess.run([str(args.kernel.resolve()), str(args.order)], input=payload, check=True,
                            stdout=subprocess.PIPE)
    print(result.stdout.decode().strip())
    print(f"Wall seconds: {perf_counter()-started:.3f}")
