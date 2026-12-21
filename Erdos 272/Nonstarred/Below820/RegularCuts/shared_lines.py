"""Shared residue lines in the secondary term of the regular interval proof."""
from functools import cache

import widths

separate = widths.secondary


@cache
def joint(N, b, s):
    old = separate(N, b, s)
    if b <= 2:
        return old
    p = b-1
    t = max(2, s)
    num = max(2*p, p-1+2*t) + max(p, t)
    cap = (N-1)*num//(2*(t-1))
    return min(old, cap + (N+b-1 if s <= 2 else 0))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    widths.secondary = joint
    ranges = dict(widths.ranges)
    ranges["both"] = ranges["both"] + [820, 820]
    for mode, limits in ranges.items():
        for b, last in enumerate(limits, 1):
            if b < 3:
                continue
            first = last
            while first > 13 and b*b <= 4*(first-1-b):
                try:
                    widths.cover(first-1, first-1, b, 1, (first-b)//2, mode)
                except ArithmeticError:
                    break
                first -= 1
            if first < last:
                boxes=widths.cover(first, last-1, b, 1, (last-b)//2, mode)
                print(mode, b, first, last-1, boxes)
