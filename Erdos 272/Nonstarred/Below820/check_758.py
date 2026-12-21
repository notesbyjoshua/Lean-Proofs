"""Exact scalar comparisons for the written 758--819 argument. No family generation."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "Cutoff820" / "AllOrders"
n0 = 758
N = n0 - 1


def stock(n, k):
    return sum(min(i, n+1-i) for i in range(k, n+1))


def contacts(n, i, t):
    return t*(n-i-2) - comb(t, 2)


def elementary():
    # Gap-dependent count of genuine rows below the second omission level.
    for n in range(n0, 820):
        D = comb(n, 2) + 1
        for r in range(2, 39):
            extra = max(sum(comb(r-t, 2)-(t == 1) for t in range(1, r-1) if g % t == 0)
                        for g in range(1, n))
            genuine = extra + sum(stock(1+(n-1)//d, r) for d in range(1, (n-1)//(r-1)+1))
            assert genuine+n-1+contacts(n, 0, 38)+contacts(n, 1, r)+n-4 <= D
            if r <= 3:
                assert genuine+contacts(n, 0, 38)+sum(contacts(n, i, r-1) for i in range(1, r)) <= D
        # Many short rows and s/N <= .083.
        genuine = sum(stock(1+(n-1)//d, 3) for d in range(1, (n-1)//2+1))
        assert genuine+contacts(n, 0, 83*(n-1)//1000)+3*(n-1) <= D
    assert sum(F(1, d*d) for d in range(2, 101))+F(1, 100) < F(129, 200)
    assert sum(F(1, d) for d in range(2, 410))+F(1, 2) < F(11*n0, 1352)
    assert sum(F(1, d) for d in range(2, 273))+F(1, 3) < 6
    for z in (F(27, 20), F(8, 5)):
        assert (F(5, 12)/z**2+z**4/75+2*z/55+F(129, 800)
                +F(11, 1352)+F(11, 4*n0)) < F(1, 2)
    assert F(129, 800)+F(1, 4)+F(1, 16)+F(11, 1352)+F(19, 4*n0) < F(1, 2)
    # No spaced omitter above .502. Two pivot ranges.
    e = F(1, N)
    m = (F(3, 10)-F(2, 5)*e)*(F(3, 10)-F(7, 5)*e)/2
    assert F(2305, 1000)*e+e*e+F(14, 5000) < (F(14, 100)-4*e)*m
    assert F(217, 100)*e+e*e < (F(17, 200)-4*e)*m


def sq(x):
    return max(F(0), x)**2


def area(i, j, t):
    return (sq(i+j-t)-sq(i-t)-sq(j-t))/2


def phi(y, s):
    return sq(y-s)/2-sq(y-2*s)/4


def few(a, b, l, r):
    # sigma in [a,b], shorter arm in [l,r], both as fractions of n.
    v = min(F(1, 4), b-b*b/2)
    y = 1-2*r
    g = F(129, 200)*r*(1-r)+sum(phi(y/d, a) for d in range(2, 17))
    A = 1-l-a-2*(F(1, 4)-v)
    D = F(1, 2)+2*v
    w = max(F(0), min(A/D, (A+a)/(D+1)))
    K = F(1, 4)+A*w-D*w*w/2-sq(w-a)/2
    j = min(v+r*(1-r)+phi(y, a), K)
    alpha = min(F(1), F(5, 2*n0)/a**2)
    return g+j+alpha*(F(1, 4)+v-j)+F(11, 1352)+F(19, 4*n0)-F(1, 2)


# Pivot threshold, discount and pitch allowance, in hundredths.
menu = [(0,14,120), (2,17,100), (8,22,140), (11,25,140), (14,28,150),
        (19,33,160), (21,35,150), (27,42,150), (34,50,140)]


def many(a, b, l, r, i, j, odd):
    # s, L, Z scaled to a board with N=757 exterior sites.
    B = N-l

    def aligned(d):
        M = B/d+1
        w = min(j/d, max(i/d, M/2))
        return area(w, M-w, a-F(1, 2))+F(1, 8)

    x = min(r, max(l, (N-i)/2))
    X = x*(N-i-x)
    G = F(129, 200)*X+6*N
    spaced = F(0)
    for d in range(2, N//(a-1)+1):
        H = F(N, 2*d)+1
        S = area(H, H, a-F(1, 2))+F(1, 8) if d != 2 or odd else F(0)
        A = aligned(d)
        G += max(A, S-X/(d*d))
        spaced += max(A, S)
    first = G+aligned(1)+X+N+1+b*N-b*b/2+3*N-F(N*(N+1), 2)

    w = min(j, max(i, B/2))
    Q = area(w, B-w, a)
    M = ((N-b)**2-N)/2
    E = M-min(Q, sq(N-b-l)/4)
    V = F(N*N, 8)-B*B/16-N if odd else F(0)
    best = first
    for z, t, K in menu:
        if 100*i < z*N:
            continue
        common = spaced-l+F(4*K+3*t, 400)*N-F(100-2*t, 100)*V
        standard = common+3*N-F(t, 100)*E
        degree = common+N+1+2*(N-b)**2/N-F(t, 100)*(M-Q)
        best = min(best, standard, degree)
    return best/N**2


def cover(box, odd=None, depth=0):
    if odd is not None and box[1][0]+box[2][0] > N:
        return 0
    args = sum(box, ())
    value = few(*args) if odd is None else many(*args, odd)
    assert isinstance(value, F)
    if value < 0:
        return 1
    assert depth < 65, (box, odd, value)
    k = max(range(len(box)), key=lambda j: box[j][1]-box[j][0])
    u, v = box[k]
    m = (u+v)/2
    return sum(cover(box[:k]+[half]+box[k+1:], odd, depth+1) for half in ((u,m), (m,v)))


def small():
    # Read the 7 columns certified by Fees.finite_price. Leaves occur in order.
    table = (BASE / 'FiniteData.lean').read_text().split('def packed')[1].split('def value')[0]
    packed = [int(x) for x in re.findall(r'\d{10,}', table)]
    assert len(packed) == 156
    data = '\n'.join(' '.join(str(a >> (16*i) & 65535) for i in range(7)) for a in packed[:32])
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / 'short'
        subprocess.run([os.getenv('CXX', 'g++'), '-std=c++17', '-O3', '-fsanitize=undefined',
                        '-fsanitize-undefined-trap-on-error', str(HERE / 'short_758.cpp'), '-o', str(binary)], check=True)
        subprocess.run([str(binary)], text=True, input=data, check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    elementary()
    print('Elementary and endpoint comparisons passed')
    small()
    print('Few short rows, boxes', cover([(F(1,16), F(1)), (F(0), F(1,2))]))
    for odd in (False, True):
        box = [(F(83*N,1000), F(502*N,1000)), (F(0), F(N)), (F(0), F(N))]
        print('Dense, odd', odd, 'boxes', cover(box, odd))
