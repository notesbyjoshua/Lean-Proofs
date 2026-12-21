"""Deterministic checks of the run proof on individual sets. No family search."""
from random import Random


def check(points):
    s = len(points)
    runs = {}
    counts = [0] * 8
    for a in points:
        for v in points:
            d = v - a
            if d <= 0:
                continue
            t = 2
            while a + t * d in points:
                if t < 7:
                    counts[t + 1] += 1
                t += 1
            if t >= 3 and a - d not in points:
                runs[a, d] = list(range(a, a + t * d, d))

    g = (s - 1) * (s - 2) // 2 - counts[3] - counts[4] - counts[6] + counts[7]
    is_short_ap = s <= 2 or (s <= 7 and counts[s] == 1)
    assert g >= 0 and (g == 0) == is_short_ap, points
    assert s < 9 or g >= 2, points
    b = sum(len(r) < 6 for r in runs.values())
    assert g == (s - 1) * (s - 2) // 2 - 2 * counts[3] + b
    for j in {(s - 1) // 2, s // 2}:
        x = sorted(points)[j]
        parents = {}
        for key, r in runs.items():
            if len(r) < 6:
                continue
            a, d = key
            children = []
            if x < r[3]:
                children.append((r[1], 2 * d))
            if x > r[-4]:
                children.append((r[-2], 2 * d))
            if not children:
                children = [(v, 2 * d) for v in r[:2] if (v - x) % (2 * d)]
            for v, step in children:
                while v - step in points:
                    v -= step
                child = v, step
                assert child in runs and x not in runs[child][1:-1]
                assert parents.setdefault(child, key) == key
        assert sum(x in r[1:-1] for r in runs.values()) <= b
        if g == 0:
            for y in sorted(points)[max(0, j - 1):j + 2]:
                if y != x:
                    steps = sorted(d for (_, d), r in runs.items() if y in r[1:-1])
                    assert steps == [abs(y - x) << i for i in range(len(steps))]


if __name__ == "__main__":
    rng = Random(272)
    examples = [set(range(n)) for n in range(1, 81)]
    for _ in range(1500):
        core = {rng.randrange(-30, 31) for _ in range(rng.randint(1, 20))}
        for _ in range(rng.randrange(4)):
            a, d = rng.randint(-30, 0), rng.randint(1, 6)
            core.update(a + i * d for i in range(rng.randint(3, 18)))
        examples.append(core)
    for points in examples:
        check(points)
    print(f"Passed {len(examples)} tests on individual sets")
