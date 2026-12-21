"""Integer bounds for equal tails in HalfOverlap.md. No row lists."""
from fractions import Fraction
from functools import cache
from math import comb
from smaller_overlap import line_data, stock


@cache
def outside(b,r):
    total = 0
    thresholds = set(range(1,min(33,b))) | {b//3}
    for d in range(1, b):
        q = (b-1)//d+1
        f = 1+int(q >= 3)

        def few(p):
            return f*(p+Fraction((b-p)*(q-1), 2*q))+b-d-1

        def many_bound(p):
            return f*b+q-2+Fraction(b-d-q+1,p+1)

        normal = min(max(few(p), many_bound(p)) for p in thresholds)
        weak = min(normal,few(q))
        discount = Fraction((b-r)*(q+1),2*q) if f==2 else 0
        def reduced(p):
            return few(p)-max(0,Fraction((p-r)*(q+1),2*q)) if f==2 else few(p)
        narrow = min(normal, min(max(reduced(p),many_bound(p)-discount) for p in thresholds))
        total += max(narrow+weak, normal+min(narrow,reduced(q)))
    return int(total)


def ceiling(x, y):
    return (x+y-1)//y


def half(n):
    b = n//4
    j = n-2*b
    p = n-1-(3*n+2)//10
    D = comb(n, 2)+1
    box = b*(n+1-b)
    rows = line_data(n, b)
    units = stock(n)-6
    free = sum(r for d,q,r,e in rows)
    hit = sum(e for d,q,r,e in rows)
    limits = {
        'common label': p+units+free+b*b+3*b,
        'external': p+box+hit+n-2+max(outside(b,b)-max(6,j*(b//8)),outside(b,b//8)-6),
    }
    def internal(w):
        return (j+2-w)**2//4

    # If w > b, the product of the endpoint ranges plus the linear
    # crooked bound is convex. Round down only at the endpoints.
    limits['internal'] = max(p+units+free+b*b+b, j+free+n-2+max(
        units+b*(b-1),
        box-6+max(internal(w)+b*(w-2) for w in (b+1, j))
    ))

    def cap(d):
        return j*b-(j-ceiling(j,d))*(b-ceiling(b,d))

    # Bound all root positions in [lo,hi] together. The two root
    # dependent charges move in opposite directions.
    def stars(lo, hi):
        discounts = {}
        total = 0
        drops = [0]*(j+2)
        for d,q,r,e in rows:
            u = ceiling(hi, d)
            root = u*(q+1-u)-2
            assert root <= e
            discounts[d] = (r-root, r-e, (j-1)//d+2)
            total += root

        best = 0
        for m in range(2,10):
            # Release step m-1. At m=9 release every remaining step.
            if m > 2:
                for d in range(m-1, m if m < 9 else len(rows)+2):
                    add, drop, threshold = discounts[d]
                    total += add
                    drops[threshold] += drop
            lower = cap(m)+1 if m <= 8 else n-1
            upper = cap(m-1) if m >= 3 else j*b
            if lower > upper:
                continue
            sums = [total]
            for drop in drops[1:]:
                sums.append(sums[-1]-drop)
            price = upper*(j-lo)//j
            best = max(best, box+price+sums[-1]+b*b-1+comb(b, 2))
            for s in range(ceiling(lower,b), j+1):
                t = min(upper, s*b)
                # T - lo*ceil(T/j) <= T*(j-lo)/j, monotone in T.
                net = t*(j-lo)//j
                side = units+t
                budget = box+net
                both = min(side, budget+internal(max(b+1,s)))+b*b-1+b*b//4
                if s <= b:
                    both = max(both, min(side, budget+internal(s))+b*b)
                best = max(best, both+sums[s])
        if p+best <= D or lo == hi:
            return p+best
        mid = (lo+hi)//2
        return max(stars(lo,mid), stars(mid+1,hi))

    limits['star'] = stars(1,b)
    return {tag: value-D for tag,value in limits.items()}



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    worst = {}
    for n in range(125, 758):
        for name, excess in half(n).items():
            assert excess <= 0, (n, name, excess)
            worst[name] = max(worst.get(name, (excess,n)), (excess,n))
    print('Largest excess and order:', worst)
    print('Boundary test at 124:', half(124))
