"""One-sided rounding for any regular bipartition."""
from math import comb, isqrt
from pivot import genuine, lines, stab
from widths import divisors
from functools import cache


@cache
def simple(b, N, m, strict=False):
    k = (m+1)//2 + int(strict and m%2==0)
    value = 0
    for d in range(1,(b-1)//(k-1)+1):
        q = (b+d-1)//d
        T = min(isqrt(N)+1,q)
        h = N//max(1,m-q-1)
        g = sum(count*stab(length,k) for length,count in lines(b,d))
        core = (1+(q>=2*k-1))*h
        exc = min(d,N,b-(k-1)*d)*(divisors(d)-1)
        value += min(g*N,exc+min(g*h,core+g*T))
    return value


@cache
def extras(n,m):
    costs = [0]*n
    for d in range(1,n):
        q = (n-1)//d+1
        for t in range(1,min(q,m-1)):
            costs[d*t]+=sum(min(h-t,q+1-h) for h in range(t+1,min(m,q+1)))
    return n-2 + max(costs)


def joint(b,N,m):
    # Assign ties to either side. The other side has strictly more sites
    # than its complement. Only the trace length lower bound changes.
    return min(simple(b,N,m)+simple(N,b,m,True),
               simple(N,b,m)+simple(b,N,m,True))


def cover(lo,hi,left,right,m,mode="pair"):
    # x in [left,right], n in [lo,hi] and 1<=x<=n/2
    right = min(right, hi//2)
    if left>right:
        return 0
    if mode != "pair":
        required = hi*hi//32 if mode == "density" else hi-2
        rest = genuine(hi,3) + hi-1-(3*hi+2)//10 + required
    else:
        rest = genuine(hi,m) + extras(hi,m)
    bound = joint(right,hi-left,m)+rest
    if bound <= comb(lo,2)+1:
        return 1
    if lo==hi and left==right:
        raise ArithmeticError(lo,left,m,bound-comb(lo,2)-1)
    if hi-lo>=right-left:
        j = (lo+hi)//2
        return cover(lo,j,left,right,m,mode)+cover(j+1,hi,left,right,m,mode)
    j = (left+right)//2
    return cover(lo,hi,left,j,m,mode)+cover(lo,hi,j+1,right,m,mode)


ranges = [(13,16,8),(17,30,11),(31,50,13),(51,80,15),
          (81,125,17),(126,200,19),(201,300,21),(301,500,23),
          (501,819,25)]
crooked_ranges = [(45,80,31),(81,125,27),(126,200,27),(201,300,27),
                  (301,500,29),(501,819,29)]


if __name__ == '__main__':
    for mode, table in [("pair",ranges),("crooked",crooked_ranges)]:
        counts = [cover(lo,hi,1,hi//2,m,mode) for lo,hi,m in table]
        print("Short crooked only" if mode=="crooked" else "Short rows", counts, sum(counts))
    print("Many short crooked rows",cover(45,819,1,409,39,"density"))

    # At n=13 the two-site theorem also removes the top six ordinary placements.
    from pivot import crooks
    costs = [crooks([b,13-b],7) for b in range(1,7)]
    total = max(costs)+genuine(13,7)-6+extras(13,7)
    print("Order 13",costs,total)
    if total>79:
        raise ArithmeticError(total)

    from pivot import price
    for lo,hi,m in [(17,21,9),(22,28,10),(31,35,11)]:
        for n in range(lo,hi+1):
            def split(b):
                return price(b,n-b,m)+price(n-b,b,m,strict=True)
            cost = max(min(split(b),split(n-b)) for b in range(1,n//2+1))
            if cost+genuine(n,m)-6+extras(n,m)>comb(n,2)+1:
                raise ArithmeticError((n,m))
        print("Small orders",lo,hi,m)
    print("Order 100, cut 49",joint(49,51,27),joint(49,51,39))
