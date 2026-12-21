"""Integer comparisons for the pivot argument. No row or family enumeration."""
from functools import cache
from math import comb, isqrt
from fractions import Fraction

from widths import divisors, stock


def lines(b, d):
    q, r = divmod(b, d)
    return [(q+1, r), (q, d-r)] if r else [(q, d)]


def stab(q, k):
    return max(0, (q-1)//(k-1))


@cache
def weight(q, k):
    if q < k:
        return 0
    return Fraction(k,k-1)+sum(Fraction(1,j) for j in range(k,q))


@cache
def price(b, N, m, parts=2, endpoint=True, strict=False):
    k = max(2, (m+parts-1)//parts)
    if strict and parts==2 and m%2==0:
        k += 1
    total = 0
    for d in range(1, (b-1)//(k-1)+1):
        q = (b+d-1)//d
        groups = sum(stab(size,k)*count for size,count in lines(b,d))
        sides = 1 if endpoint else 2
        repeated = min((N+d-1)//d+sides-1, sides*((parts-1)*q-1))
        thin = min(repeated+isqrt(N), max(repeated,(parts-1)*q))
        cap = N
        if parts == 2:
            thin = min(isqrt(N)+1,q)
            cap = N//max(1,m-q-1)

        def sparse(length):
            bound = stab(length,k)*thin
            if parts == 2 and length >= k:
                # A pivot for the weighted test need not be one for the uniform test.
                # The per-line weights are therefore applied separately below.
                return min(stab(length,k)*length, int((length-1)*weight(length,k)))
            return bound

        def pivot_cost(outside):
            base = sum(outside(length)*count for length,count in lines(b,d))
            extra = 0
            for length,count in lines(b,d):
                if length < k:
                    continue
                for u in range(1,length+1):
                    pos = 2 if min(u,length-u+1) >= k else 1
                    delta = outside(u-1)+outside(length-u)-outside(length)
                    extra = max(extra, pos*cap+delta)
            return base+extra

        bound = min(groups*cap,pivot_cost(lambda v: stab(v,k)*thin))
        if parts == 2:
            bound = min(bound,pivot_cost(sparse))
            bound += min(d,N,b-(k-1)*d)*(divisors(d)-1)
        total += min(groups*N,bound)
    return total


def crooks(blocks,m):
    n = sum(blocks)
    return sum(price(b,n-b,m,len(blocks),j in (0,len(blocks)-1))
               for j,b in enumerate(blocks))


def genuine(n,m):
    return sum(stock((n-1)//d+1,m) for d in range(1,(n-1)//(m-1)+1))


def balanced(n,parts):
    b,r = divmod(n,parts)
    return [b+(j<r) for j in range(parts)]


if __name__ == '__main__':
    for n,m in [(13,7),(20,8),(50,11),(100,15),(200,18),(500,23),(700,24)]:
        c = crooks(balanced(n,2),m)
        h = genuine(n,m)
        print(n,m,c,h,1+comb(n,2)-h-c)
        if c+h > comb(n,2)+1:
            raise ArithmeticError((n,m))
