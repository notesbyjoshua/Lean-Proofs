"""Scalar comparisons in Overlap.md. No row or family catalogues."""
from math import comb, isqrt


def stock(q):
    return (q+1)**2//4 - 3


def multi(a, b):
    return (a-1+a//2)*b + (a-1)*(a-2)


def inside_multi(a, b):
    return sum(max(b, min(d, a-d)) for d in range(1, a))


def loss(n, a, b, s):
    j = n-a-b
    gap = (j+1)**2 - (j+2-s)**2
    return max(6, max(0, isqrt(gap)-(b-a))**2//4)


def check(n, a, b, saving=0):
    """Upper bound on the excess over D for the two orientations and all label counts."""
    j = n-a-b
    assert 3 <= a <= b <= j and j >= 2*b and n >= 24
    full = multi(a, b)+multi(b, a)
    thin = inside_multi(a, b)+inside_multi(b, a)
    offset = n-1-(3*n+2)//10-comb(n, 2)-1

    # Prefix sums give nonunit stock when s different labels are required
    # on every internal AP. Index j+1 forbids internal APs entirely.
    nonunit = [0]*(j+2)
    rooted = [0, 0]
    for d in range(2, (n+1)//2):
        q = (n-1)//d+1
        u = min((q+1)//2, (b-1)//d+1)
        nonunit[0] += stock(q)
        nonunit[(j-1)//d+2] -= max(0, stock(q)-u*(q+1-u))
        for i, h in enumerate((a, b)):
            rooted[i] += min(stock(q), (1+(h-1)//d)*q)
    for s in range(1, j+2):
        nonunit[s] += nonunit[s-1]

    outer = b*(n+1-b)
    # A row missing the overlap precludes all genuine rows inside it.
    # Otherwise there are s labels. Use a single bound per interval
    # of possible s, rounding down for AP costs and up for triple counts.
    def test(lo, hi):
        inner = stock(n)-loss(n, a, b, lo)
        unlimited = max(outer+nonunit[-1]+full, inner+nonunit[lo]+thin)
        price = (unlimited+max(a*b, hi+a+b-2), 'other', hi)
        for i, (h, k) in enumerate(((a, b), (b, a))):
            cap = hi*k
            price = max(price, (unlimited+min(n-2, cap), 'small star', hi))
            if cap <= n-2:
                continue
            bound = (h-1)*k+comb(k, 2)+n-3
            e = outer+min(full, bound)
            f = inner+min(thin, bound)
            cut = j*k-(j//2)*(k//2)
            price = max(price, (max(e+nonunit[-1], f+nonunit[lo])+min(cap, cut),
                                'star', hi))
            if cap > cut:
                value = max(e+min(nonunit[-1], rooted[i]), f+min(nonunit[lo], rooted[i]))
                price = max(price, (value+cap, 'dense star', hi))
        value, tag, end = price
        if lo == hi or value+offset <= -saving:
            return value+offset, tag, end
        mid = (lo+hi)//2
        return max(test(lo, mid), test(mid+1, hi))
    return test(1, j)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    cases = 0
    for n in range(24, 758):
        total = n//4
        for a in range(3, total//2+1):
            saving = n*n//64 if n >= 80 else 0
            result = check(n, a, total-a, saving)
            assert result[0] <= -saving, (n, a, result)
            cases += 1
    print('Overlap comparisons passed:', cases)

    from pivot_ranges import joint

    # Use individual label counts for the central placement. The deliberately
    # unattainable saving n*n disables early termination on label ranges.
    minimum = None
    for n in range(500, 758):
        a = n//8
        b = n//4-a
        needed = 1-check(n, a, b, n*n)[0]
        long_rows = max(joint(i, n-i, 65) for i in range(1, n//2+1))
        left = needed - 6*(n-2) - long_rows
        assert 512*left > n*n, (n, left)
        if minimum is None or left*minimum[1]**2 < minimum[0]*n*n:
            minimum = left, n
    print('Short survivors, smallest ratio at (count, order):', minimum)
    assert check(700, 87, 88, 700**2)[0] == -18179
    assert joint(350, 350, 65) == 10464
    assert 1-check(505, 63, 63, 505**2)[0]-6*503-max(
        joint(i, 505-i, 60) for i in range(1, 253)) == -18
