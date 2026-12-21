"""Check the scalar inequalities in Separation.md. No families or board subsets."""
from functools import cache
from math import comb, gcd, isqrt

END = 819


@cache
def phi(b):
    return sum(gcd(i, b) == 1 for i in range(1, b + 1))


@cache
def prime_factors(b):
    p = next((d for d in range(2, isqrt(b) + 1) if b % d == 0), b)
    if p == b:
        return (p,)
    while b % p == 0:
        b //= p
    return (p,) + (prime_factors(b) if b > 1 else ())


@cache
def correction(g, j):
    if j == 1:
        return 0
    primes = prime_factors(g)
    total = 0
    for b in range(2, g + 1):
        if g % b == 0:
            pb = prime_factors(b)
            rho = primes.index(pb[0])
            eta = len(pb) - int(pb[0] == primes[0])
            total += max(0, j * (rho + 2 * eta) - phi(b))
    return total


@cache
def prefix(n, j):
    # Each gap occurs at most twice and gaps > (n-1)/2 at most once.
    costs = [correction(g, j) for g in range(1, n)]
    costs += costs[:(n - 1) // 2]
    sums = [0]
    for x in sorted(costs, reverse=True):
        sums.append(sums[-1] + x)
    return sums


def contacts(n, t):
    return t * (n - 2) - comb(t, 2)


@cache
def stock(n, k):
    # AP lengths 3 through k
    return sum(min(j, (n - 1) // d + 2 - j)
               for j in range(3, k + 1)
               for d in range(1, (n - 1) // (j - 1) + 1))


@cache
def fee(s, k):
    f = sum((k - i) * phi(i) for i in range(2, k))
    # Check the sign of the forward difference of the real lower bound.
    if 2 * s * (s - 1) * (k - 2) < (2 * s - 1) * f:
        return 1
    return max(1, comb(s, 3) - ((s - 1)**2 * f) // (4 * (k - 2)))


def separation(n, k, mode="robust", shortest=None, copies=1):
    """Lower bound for the number of members outside the chosen subfamily."""
    assert 4 * k < n and mode in ("robust", "capped", "anchors")
    target = comb(n, 2) + 2
    S = stock(n, k)
    L = stock(n, k + 1) - S
    Q = sum(n - d * k for d in range(1, (n - 1) // k + 1))
    if copies > 1:
        assert mode == "robust"
        L = sum(min(copies * min(k + 1, (n-1)//d + 1 - k),
                    ((n-1)//d + 2)**2 // 4)
                for d in range(1,(n-1)//k+1))
    budget = copies * Q
    assert 0 <= L <= budget
    limit = n - 1 - (3 * n + 2) // 10
    if mode != "robust":
        limit = min(limit, (n + 6 * k) // 4)
    largest = 0
    for s in range(2, limit + 1):
        if mode == "anchors" and s < 3:
            continue
        V = contacts(n, s)
        pairs = max(s, 3) if mode == "robust" else min(k, max(s, 3))
        if mode == "anchors":
            pairs = 0
        cap = 1 << n  # Trivial upper bound on a family of subsets
        if s * s > n * k:
            u = n * (s - k)
            v = s * s - n * k
            cap = V + S + L + pairs + (u + isqrt(u*u + 4*v*n*copies*(copies-1)*Q)) // (2*v)
        if 2 * s > n:
            assert s * s > n * k
            largest = max(largest, cap)
            continue
        # Largest shortest-row size in each AP-stock regime.
        t = min(shortest or s, s)
        sizes = {2, min(t, k), t} if mode != "anchors" else {3}
        if s > k:
            price = comb(n, 3) // fee(s, k)
            if S + pairs + budget + V + price <= largest:
                continue
        for a in sizes:
            A = (S if a <= k else 0) + (pairs if a == 2 else 0)
            def later(j):
                use_anchors = mode == "anchors" and s > 6
                width = 4 if use_anchors else s - 1
                assert width + a <= n
                return ((a - 1) * (contacts(n, width) + prefix(n, j)[width])
                        - width * comb(a, 2))

            bound = min(cap, V + A + L + later(1))
            if s > k:
                if copies == 1:
                    bound = min(bound, V + A + Q + price)
                else:
                    for ell in range(k,min(k+22,s)):
                        cost = comb(n,3)//fee(s,ell)
                        bound = min(bound, V + A + L + (budget-L)//(ell+1-k) + cost)
                for j in range(2, min(8, s - k) + 1):
                    divisor = 1 if copies == 1 else s - 1 - k
                    refund = (j - 1) * (budget - L) // divisor
                    bound = min(bound, V + A + L + (later(j) + refund) // j)
            largest = max(largest, bound)
    return target - largest


if __name__ == "__main__":
    thresholds = {8: 139, 9: 174, 10: 213, 11: 256, 12: 315,
                  13: 372, 14: 474, 15: 586, 16: 684, 17: 816}
    for k, start in thresholds.items():
        margins = {n: separation(n, k) for n in range(start, END + 1)}
        assert min(margins.values()) > 0
        print("k, first n, minimum deletion bound, bound at 819",
              k, start, min(margins.values()), margins[END])
        if k == 8:
            for n in (139, 150, 200, 300, 400, 500, 600, 700, 819):
                print("n, required deletions", n, margins[n])
            print("worst ratio from 200",
                  min((10000 * margins[n] // (n*n), n) for n in range(200, END + 1)))
    repetition = [(150, 199, 2), (200, 249, 4), (250, 299, 7),
                  (300, 349, 10), (350, 399, 14), (400, 499, 20),
                  (500, 599, 27), (600, 699, 33), (700, 819, 39)]
    for start, stop, copies in repetition:
        margins = [separation(n, 8, copies=copies) for n in range(start, stop + 1)]
        assert min(margins) > 0
        print("range, max copies, minimum deletion bound", start, stop, copies, min(margins))
    for a, start in enumerate((48, 57, 72, 88, 104, 119, 135), 2):
        margins = [separation(n, 8, "capped", a) for n in range(start, 139)]
        assert min(margins) > 0
        print("shortest at most, first n, minimum margin", a, start, min(margins))
    margins = [separation(n, 8, "anchors") for n in range(47, 57)]
    assert min(margins) > 0
    print("common endpoint, first n, minimum margin", 47, min(margins))
