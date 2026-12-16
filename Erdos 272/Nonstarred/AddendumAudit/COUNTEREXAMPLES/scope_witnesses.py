"""Verify the small scope witnesses and the symbolic missing-hypothesis family."""
from itertools import combinations
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'CHECKS'))
from adversarial import hull, is_ap, rank_witness
from finite_test import harmonic_upper

rank = json.loads((Path(__file__).parent / 'rank-obstruction.json').read_text())
assert rank_witness() == rank

triangle = [{1,2},{1,3},{2,3}]
assert all(len(a & b) == 1 for a,b in combinations(triangle,2))
assert not set.intersection(*triangle)

center = 1
rooted = [{1,3},{1,4}]
avoiders = [{3,4,5},{3,4,6}]
family = rooted + avoiders
assert not set.intersection(*family)
assert all(is_ap(a & b) for a,b in combinations(family,2))
v = set.union(*rooted) - {center}
assert len({frozenset(v - b) for b in avoiders}) == 1

# Signed coordinates 0..3840, translate by one for a ground [n].
def member(a, b, c):
    return set(range(0,30*a+1,2)) | set(range(0,30*b+1,3)) | set(range(0,30*c+1,5))

n = 3841
assert 128**3 > 2*n*harmonic_upper(n)**2 + 4*n*harmonic_upper(n)
for p in (2,3,5):
    # Last element contributed exclusively by p recovers its index.
    last = [max(z for z in range(0,30*i+1,p) if all(z % q for q in (2,3,5) if q!=p))
            for i in range(1,129)]
    assert len(set(last)) == 128
a = member(1,2,3)
assert not is_ap(a) and all(hull({0,30,z}) <= a for z in a)
assert member(1,1,1) < member(2,2,2) and not is_ap(member(1,1,1))
print('Rank, interval-core, distinct-trace, and missing-admissibility examples checked')
