"""Exact replay of the eleven-step comparisons. This generates no Lean proofs.

With --tree, print one preorder tree per parity. L, R and P bisect the length,
left-distance and pivot intervals. F selects the first bound. S followed by
an integer selects the second bound at that pitch threshold. X discards a
box whose two lower endpoints sum to more than 819.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).with_name("all820")))
from general import N, area, sq, table


def bounds(box, odd):
    (a, b), (l, r), (i, j) = box
    B = N - l
    X = min(r, max(l, (N - i) / 2))
    X *= N - i - X
    first = F(329, 200)*X + 8*N + b*N - b*b/2 + F(7, 2)*N - F(N*N, 2)
    off = F(0)
    for d in range(1, 12):
        M = B/d + 1
        w = min(j/d, max(i/d, M/2))
        A = area(w, M-w, a-F(1, 2)) + F(1, 8)
        if d == 1:
            first += A
            continue
        H = F(N, 2*d) + 1
        S = area(H, H, a-F(1, 2)) + F(1, 8) if odd or d != 2 else F(0)
        first += max(A, S-X/(d*d))
        off += max(A, S)
    w = min(j, max(i, B/2))
    Q = min(4*area(w, B-w, a), sq(N-b-l))
    second = min((off + 3*N-l + F(K, 100)*N
                  + F(t, 100)*(F(5, 4)*N+Q/4-(N-b)**2/2)
                  + F(100-2*t if odd else 0, 100)*(N+B*B/16-F(N*N, 8)), z)
                 for z, t, K in table if z*N <= 100*i)
    return min((first, -1), second)


def visit(box, odd, tree, depth=0):
    if box[1][0] + box[2][0] > N:
        tree.append("X")
        return 0, 1, F(-N*N), depth
    excess, column = bounds(box, odd)
    if not isinstance(excess, F):
        raise TypeError(excess)
    if excess < 0:
        tree.append("F" if column < 0 else f"S{column}")
        return 1, 0, excess, depth
    if depth >= 65:
        raise ArithmeticError((box, odd, excess))
    d = max(range(3), key=lambda k: box[k][1]-box[k][0])
    u, v = box[d]
    mid = (u+v)/2
    tree.append("LRP"[d])
    children = [visit(box[:d]+[p]+box[d+1:], odd, tree, depth+1) for p in [(u, mid), (mid, v)]]
    (a, b, x, r), (c, f, y, s) = children
    return a+c, b+f, max(x, y), max(r, s)


if __name__ == "__main__":
    root = [(F(17*N, 200), F(7*N, 25)), (F(0), F(N)), (F(0), F(N))]
    for odd in [False, True]:
        tree = []
        leaves, discarded, worst, depth = visit(root, odd, tree)
        if len(tree) != 2*(leaves+discarded)-1 or worst >= 0:
            raise ArithmeticError((odd, leaves, discarded, worst))
        if "--tree" in sys.argv:
            print(*tree)
        else:
            print(odd, leaves, discarded, worst/N**2, depth)
