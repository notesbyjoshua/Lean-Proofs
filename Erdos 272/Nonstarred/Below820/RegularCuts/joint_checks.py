"""Small-order arithmetic for Joint.md. No placements or families."""
from math import comb


def survivors(n):
    genuine = sum(((n-1)//d+2)**2//4-3 for d in range(1, (n-1)//2+1))
    pairs = n-1-(3*n+2)//10
    return comb(n, 2)+2-pairs-genuine


def block(n, k):
    # A central k-site subinterval. Enlarge symmetrically by one if necessary.
    N = n+1
    a = (N+1-k)//2
    h = comb(k, 2)
    budget = h*(n-2)
    return (N-2*a >= 2 and
            budget <= min(a*a, N*N//4-(N-a)**2//4, N*N//4-3-(n-2)))


def short(n, k, m):
    assert block(n, k)
    return survivors(n)-comb(n-k, 2)*(n-2)//comb(m-1, 2)


if __name__ == "__main__":
    assert min(survivors(n) for n in range(13, 128)) == 2
    assert all(32*survivors(n) > n*n for n in range(26, 128))
    assert all(16*survivors(n) > n*n for n in range(98, 401))
    assert block(13, 3) and survivors(13) == 2
    assert survivors(100) == 653 and short(100, 6, 39) == 44
    print("Finite ranges checked. At 100 at least 44 survivors have size at most 38.")
