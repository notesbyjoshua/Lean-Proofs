#!/usr/bin/env python3
"""Small exploratory screen: AP members through c compatible with one avoider B.

This enumerates subsets B of [13]\\{c}, not admissible families.  Its output is
only a source of candidate finite lemmas; it is not a proof certificate.
"""

from collections import defaultdict


N = 13


def progressions():
    out = set()
    for first in range(1, N + 1):
        for step in range(1, N):
            for length in range(3, N + 1):
                last = first + (length - 1) * step
                if last > N:
                    break
                out.add(frozenset(first + i * step for i in range(length)))
    return out


def is_ap(points):
    if not points:
        return False
    if len(points) <= 2:
        return True
    ordered = sorted(points)
    step = ordered[1] - ordered[0]
    return all(x == ordered[0] + i * step for i, x in enumerate(ordered))


def main():
    aps = progressions()
    best = defaultdict(lambda: (-1, None, None))
    for center in range(1, N + 1):
        rooted = [a for a in aps if center in a]
        other_points = [x for x in range(1, N + 1) if x != center]
        for mask in range(1 << len(other_points)):
            avoider = frozenset(
                x for i, x in enumerate(other_points) if mask >> i & 1
            )
            compatible = sum(
                bool(intersection) and is_ap(intersection)
                for a in rooted
                if (intersection := a & avoider)
            )
            size = len(avoider)
            if compatible > best[size][0]:
                best[size] = (compatible, center, sorted(avoider))

    print("|B|  max rooted APs compatible with B  center  one maximizing B")
    for size, (count, center, avoider) in sorted(best.items()):
        print(f"{size:>3}  {count:>6}                         {center:>2}      {avoider}")


if __name__ == "__main__":
    main()
