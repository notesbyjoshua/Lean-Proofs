from math import gcd
from time import perf_counter


def verify():
    n = 54
    phi = [0] * (n + 1)
    noncoprime = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        phi[i] = phi[i - 1] + sum(gcd(i, j) == 1 for j in range(1, i + 1))
        for j in range(1, n + 1):
            noncoprime[i][j] = (noncoprime[i - 1][j] + noncoprime[i][j - 1]
                               - noncoprime[i - 1][j - 1] + (gcd(i, j) > 1))
    for m in range(2, 26):
        assert 4 * phi[m] >= m * m + 2 * m
    count, maximum, equality = 0, -n * n, []
    for t in range(2, 24):
        for l in range(2, t + 1):
            for m in range(7 * t // 3 + 1, n + 1):
                surplus = noncoprime[l][m] - phi[l] + l - phi[m] + m + t * (t + 1) // 2
                assert surplus <= 0
                count += 1
                maximum = max(maximum, surplus)
                if surplus == 0:
                    equality.append((t, l, m))
    assert (count, maximum, equality) == (4306, 0, [(2, 2, 5), (2, 2, 6)])
    print(f"Checked {count} capacity triples; maximum {maximum}; equality {equality}.")


if __name__ == "__main__":
    start = perf_counter()
    verify()
    print(f"Wall seconds: {perf_counter() - start:.3f}")
