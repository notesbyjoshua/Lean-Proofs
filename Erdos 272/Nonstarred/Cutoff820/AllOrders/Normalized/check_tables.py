"""Independent scalar regression for the 982 integral price intervals.

Read the extracted rows on stdin. This checks the grouped stock calculation
and both integer recurrences. It does not certify the supplied geometric caps.
"""
from functools import lru_cache
import json
import subprocess
import sys

from tables import BASE, ARCHIVE

M = 10**9


def tri(x):
    return x*(x+1)//2 if x > 0 else 0


def stock(n, m):
    return tri(n+1-m) - tri(n//2+1-m) - tri((n-1)//2+1-m)


@lru_cache(None)
def nonunit(n, a):
    d, total = 2, 0
    end = (n-1)//(a-1)+1
    while d < end:
        q = (n-1)//d
        b = min(end, (n-1)//q+1)
        total += (b-d)*stock(q+1, a)
        d = b
    return total


@lru_cache(None)
def gaps(a):
    res = [0]
    for g in range(1, 1000):
        res.append(max(res[-1], sum(tri(a-i-1)-(i == 1)
                                     for i in range(1, a-1) if g % i == 0)))
    return res


@lru_cache(None)
def goal(n, a):
    if n < 1000:
        g = nonunit(n, a) + gaps(a)[n-1]
    else:
        g = min(nonunit(n, 4), nonunit(n, a)+a*(a-1)*(a-2)//6)
    return tri(n-1)-g


def test(row, fees, n):
    l, N, a, A, b, B, _, _, H, W = row["box"]
    p, e, stage, j, u, mask = row["interval"]
    h = goal(n, a)
    assert H*n*n <= M*h
    dx = (n-l)*(B+(A-1)**2)
    y = row["weights"][0]+dx
    assert M*y <= W*n*n
    x = (p*n*n+M-1)//M
    z = min(stock(n, 4), e*n*n//M)
    if z < x:
        return "empty"
    if y+z <= h:
        return "prefix"
    k = n*(n-1)*(n-2)//6-(n-1)**2//4 + ((u+1)**3+12*u*n+3*n*n+2*n)//12
    y0 = y
    for flag in range(stage+1):
        m, cap = (a, row["common"]) if not flag else (b, row["rooted"])
        ex = B*(n-2)-tri(B-1) if flag else n
        last = j if flag == stage else min(7, a//2)
        lim = [y0]*last
        for i in range(last-1, 0, -1):
            if mask >> (6*flag+i-1) & 1:
                lim[i-1] = min(lim[i], cap[i-1])
            else:
                lim[i-1] = lim[i]
        total = extra = 0
        for i in range(1, last+1):
            f = fees[m][i-1]
            assert f > 0 and 2*i <= m
            if i > 1:
                d = min(lim[i-2], y)
                total += d
                extra += d*(f-fees[m][i-2])
            cost = k+extra+f*ex
            y = min(y, (row["weights"][i-1]+dx+total+(i-1)*ex)//i,
                    max(0, cost-u*x)//f)
            if y+z <= h:
                return "constant"
            if all(cost+f*v < f*(h+1)+u*v for v in (x, z)):
                return "affine"
    raise ValueError((row, n))


def headers():
    nodes = visits = 0
    strongest = {}
    for source in ("direct.tree", "wide.tree"):
        for line in (ARCHIVE / source).read_text().splitlines():
            if not line.startswith("B "):
                continue
            l, N, a, A, b, B, _, cap, H, W = map(int, line.split()[1:])
            nodes += 1
            for n in range(l, N+1):
                visits += 1
                strongest[n, a] = max(H, strongest.get((n, a), 0))
                assert M*stock(n, 4) <= cap*n*n
                assert H*n*n <= M*goal(n, a)
                first = B*(n-2)-tri(B-1)+(A-1)*((A-1)*(n-2)-tri(A-2)-tri(A-1))
                assert M*first <= W*n*n
    # Test whether the two direct gap ceilings suffice for all headers.
    direct = [(n, a) for n, a in strongest if n < 1000]
    unsplit = []
    for n, a in direct:
        G = gaps(a)
        price = strongest[n, a]*n*n
        budget = goal(n, a)+G[n-1]
        assert price <= M*(budget-G[839 if n <= 840 else 998])
        if price > M*(budget-G[998]):
            unsplit.append((n, a))
    print("Distinct (n,a) tests", len(direct), len(strongest)-len(direct))
    print("Failed with one direct gap ceiling", sorted(unsplit))
    assert nodes == 514
    print(nodes, "headers,", visits, "board visits")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    headers()
    data = subprocess.check_output([sys.executable, "-B", "gen7.py"], cwd=BASE)
    fees = {i: list(map(int, line.split())) for i, line in enumerate(data.splitlines(), 7)}
    counts = dict(empty=0, prefix=0, constant=0, affine=0)
    paths = {(820, 21, 21): 0, (821, 21, 22): 0, (1000, 23, 23): 0,
             (820, 10, 10): 0, (820, 17, 17): 0}
    rows = 0
    for line in sys.stdin:
        row = json.loads(line)
        l, N, a, A, b, B = row["box"][:6]
        rows += 1
        for n in range(l, N+1):
            counts[test(row, fees, n)] += 1
        for x, r, s in paths:
            if l <= x <= N and a <= r <= A and b <= s <= B:
                paths[x, r, s] += 1
    assert rows == 982 and sum(counts.values()) == 279555
    print(rows, counts)
    print("Price intervals along selected paths", paths)


if __name__ == "__main__":
    main()
