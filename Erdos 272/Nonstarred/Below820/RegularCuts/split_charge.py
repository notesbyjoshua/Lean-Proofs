"""Outward integer bounds in SplitCharge.md. Counts only sizes and steps."""
from functools import cache
from math import comb

UNIT = 10**6


def ceil_div(x, y):
    return (x+y-1)//y


@cache
def side_fraction(q, k):
    if q < k:
        return 0
    x = q*(q-1)
    return ceil_div(UNIT*x, x+k*(k-1))


@cache
def correction(q, h, k):
    # Increase over charging only segments on a line with q positions.
    if q < k:
        return 0
    rate = ceil_div(UNIT*min(h,k), 2*k-2)
    def seg(t):
        return (t-1)*rate if t >= k else 0
    delta = 0
    for i in range(1, (q+1)//2+1):
        price = max(side_fraction(q,k),
                    side_fraction(i,k)+side_fraction(q+1-i,k))
        delta = max(delta, seg(i-1)+seg(q-i)+h*price-seg(q))
    return delta


@cache
def exceptions(d, count):
    return sum(ceil_div(count, e) for e in range(2,d) if d%e == 0)


def charge(b, N, k):
    h = N//(k-1)
    rate = ceil_div(UNIT*min(h,k), 2*k-2)
    total = 0
    for d in range(1, (b-1)//(k-1)+1):
        u, r = divmod(b,d)
        q = u + (r > 0)
        lines = d if u >= k else r
        edges = b-d if u >= k else r*(q-1)
        extra = max(correction(q,h,k), correction(u,h,k))
        total += min(edges*rate + extra, ceil_div(edges*UNIT*h,2*k-2))
        total += exceptions(d, min(lines,N))*side_fraction(q,k)
    return total


def rooted(b, N, k):
    return ((b-1)//(k-1)+(b-1)//(2*k-2))*(N//(k//2))


def needed(n):
    stock = sum(((n-1)//d+2)**2//4-3 for d in range(1,(n+1)//2))
    return comb(n,2)+2-stock+6


def bound(n, a, k, goal):
    b = n-a
    if a < k:
        return goal-(n-1-(3*n+2)//10)
    small = 1+(charge(a,b,k)+charge(b,a,k))//UNIT
    many = n-1 + max(rooted(a,b,k),rooted(b,a,k))
    return goal-max(small,min(many,small-1+n-1-(3*n+2)//10))


def run(k, num, den, divisor):
    worst = None
    count = 0
    for n in range(13,758):
        goal = needed(n)
        for a in range(max(1,ceil_div(n*num,den)), n//2+1):
            count += 1
            value = bound(n,a,k,goal)
            assert divisor*value > n*n, (n,a,k,value)
            if worst is None or value*worst[0]**2 < worst[2]*n*n:
                worst = (n,a,value)
    print(k,num,den,count,worst,flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    run(6,7,20,750)
    run(7,0,1,222)
    run(8,0,1,56)
    for n in (100, 700):
        print(n, [bound(n,n//2,k,needed(n)) for k in range(5,9)])
