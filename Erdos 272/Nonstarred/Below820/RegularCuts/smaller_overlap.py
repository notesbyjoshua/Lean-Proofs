"""Integer inequalities for SmallerOverlap.md. No row catalogues."""
from math import comb
from overlap import inside_multi, loss, stock


def weighted(u, v):
    return (u-1+(u-1)//2)*v + comb(u-1, 2)


def line_data(n, b):
    # U[0] is the usual nonunit stock. U[j+1] is computed separately.
    records = []
    for d in range(2, (n+1)//2):
        q = 1+(n-1)//d
        x = min((q+1)//2, 1+(b-1)//d)
        records.append((d, q, stock(q), min(stock(q), x*(q+1-x))))
    return records


def check(n, a, b, saving=0):
    """Return a certified upper bound on |F|-D and its controlling case."""
    j = n-a-b
    assert 3 <= a <= b and j >= 2*b and n >= 18
    target = comb(n, 2)+1
    p = n-1-(3*n+2)//10
    outer = b*(n+1-b)-6
    full = weighted(a,b)+weighted(b,a)
    x, y = inside_multi(a,b), inside_multi(b,a)
    thin, one = x+y, max(x,y)

    # m = 1 is unrestricted. m = 2,...,8 imposes the centre from pitch m.
    # Cache only the unrestricted and fully rooted sums. For m>2 restore
    # the first m-2 individual pitch terms.
    records = line_data(n,b)
    def prices(h):
        values = [0]*(j+2)
        early = []
        for d, q, raw, hit in records:
            if h:
                u = min((q+1)//2, 1+(h-1)//d)
                cost = u*(q+1-u)-2
                raw, hit = min(raw,cost), min(hit,cost)
            index = (j-1)//d+2
            values[0] += raw
            values[index] -= raw-hit
            if d < 8:
                early.append((raw, hit, index))
        for i in range(1,j+2):
            values[i] += values[i-1]
        return values, early

    free, plain = prices(0)
    rooted = {h:prices(h) for h in {a,b}}

    def star(h, k, top, width, index, ordinary, crooked, internal_size):
        # The opposite side can have at most top*k triple edges.
        # internal_size = None means no genuine row lies inside J.
        if top*k <= n-2:
            return 0
        if internal_size is None:
            extra = (k+1)**2//4
            opposite = comb(k,2)
        else:
            extra = (j+2-internal_size)**2//4
            opposite = k*k//4
        crooked = min(crooked, (h-1)*k+opposite+h-1)
        rectangle = j*k+h*(n+1-h)+j+k+extra-6
        costs, low = rooted[h]
        def advance(d):
            u, v, i = plain[d-2]
            r, t, _ = low[d-2]
            return u-r if index<i else v-t
        def cap(d):
            live = min(top, (width-1)//d+1)
            return top*k-(top-live)*(k-1-(k-1)//d)
        # If the first threshold crossed is m, all steps >= m are
        # rooted, and the preceding threshold still bounds T.
        # If none through 8 is crossed, use cap(8) with free stock.
        v = max(min(rectangle, ordinary+cap(8))+free[index],
                min(rectangle, ordinary+top*k)+costs[index])
        cost = costs[index]
        for m in range(3,9):
            cost += advance(m-1)
            t = cap(m-1)
            v = max(v, min(rectangle, ordinary+t)+cost)
        return v+crooked

    # With no internal genuine row, no label parameter is needed.
    out = max(outer+free[-1]+full+n-2,
              outer+free[-1]+a*b+3*b,
              star(a,b,j,j,j+1,outer,full,None),
              star(b,a,j,j,j+1,outer,full,None))
    best = (out+p-target, 'outside')

    def verify(lo,hi,wide):
        # For an internal genuine row use the minimum and maximum
        # admissible label counts separately to enclose the entire range.
        span = 2*lo-1 if wide else lo
        index = lo if wide else j+1
        width = j if wide else min(j, 2*hi-2)
        regular = stock(n)-loss(n,a,b,span)
        both = stock(n)-loss(n,a,b,max(span,j-a-b+4))
        pc = min(p,max(3,hi))
        small = max(hi+a+b-2,a+b,min(n-2,hi*b))
        count = max((p+regular+free[index]+a*b+b,'pair centre'),
                    (pc+regular+free[index]+a*b+3*b,'middle centre'),
                    (pc+regular+free[index]+min(a*b*hi,one+small),'one tail'),
                    (pc+both+free[index]+min(a*b*hi,thin+small),'two tails'))
        for h,k in ((a,b),(b,a)):
            count = max(count,(pc+star(h,k,hi,width,index,regular,thin,span),'tail centre'))
        if lo == hi or count[0] <= target-saving:
            return count[0]-target,count[1]
        mid = (lo+hi)//2
        return max(verify(lo,mid,wide), verify(mid+1,hi,wide))

    return max(best,verify(1,(j+1)//2,True),verify(2,j,False))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    cases = 0
    for n in range(18,758):
        for a in range(3,n//6+1):
            b = n//3-a
            r = check(n,a,b)
            assert r[0] <= 0, (n,a,b,r)
            cases += 1
    print('General comparisons:', cases)

    for lo, hi, num, den in ((38,43,1,5), (44,78,21,100), (79,757,11,50)):
        for n in range(lo,hi+1):
            t = n*num//den
            r = check(n,t,t)
            assert r[0] <= 0, (n,t,r)
        print('Equal tails:', lo, hi, num, den)
