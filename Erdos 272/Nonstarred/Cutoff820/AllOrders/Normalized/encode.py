"""Translate the two preorder witness files into typed Lean data on stdout.

No soundness depends on this parser. NormalizedTree checks the domain, splits,
inherited prices and terminal inequalities. The values supplied for the family
bounds must still be justified separately.
"""
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent


def lit(xs):
    return "⟨" + ", ".join(map(str, xs)) + "⟩"


def encode(name, fiber=False):
    node_type = "Cover" if fiber else "Tree"
    root_type = "Root" if fiber else "Group"
    directory = here / "Fiber" if fiber else here
    lines = iter((directory / (name + ".tree")).read_text().splitlines())
    groups = []
    indices = iter(range(10000))

    def read(l, n, a, A, b, B):
        B = min(B, isqrt((729*n-1)//400))
        A, b = min(A, B), max(a, b)
        if A < a or B < b:
            return f"(.empty {B})"
        tag, *data = next(lines).split()
        if tag != "B" or list(map(int, data[:6])) != [l, n, a, A, b, B]:
            raise ValueError(data)
        p, cap, goal, w = map(int, data[6:])
        end = max(p, goal-w)
        records = []
        tag, *args = next(lines).split()
        while tag == "I":
            row = list(map(int, args))
            records.append(lit(row))
            end = row[1]
            tag, *args = next(lines).split()
        node = lit([lit([l, n, a, A, b, B]), p, cap, goal, w,
                    "[" + ",\n     ".join(records) + "]", end])
        if tag == "E":
            term = ".leaf " + node
        else:
            m, = map(int, args)
            axis, i = {"N": ("board", 0), "R": ("first", 2), "S": ("second", 4)}[tag]
            lo = [l, n, a, A, b, B]
            hi = lo.copy()
            lo[i+1], hi[i] = m, m+1
            term = f".fork {node}\n    .{axis} {m} {read(*lo)} {read(*hi)}"
        label = name + str(next(indices))
        print(f"private def {label} : {node_type} :=\n  {term}\n")
        return label

    for line in lines:
        tag, l, n = line.split()
        if tag != "G":
            raise ValueError(line)
        groups.append(lit([int(l), int(n), read(int(l), int(n), 4, 162, 4, 162)]))
    print(f"def {name} : List {root_type} :=\n  [" + ",\n   ".join(groups) + "]\n")


def regression():
    print("""import Nonstarred.Cutoff820.AllOrders.NormalizedTree

-- Generated with python3 Normalized/encode.py. See NormalizedTree for the scope of the check.
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
""")
    encode("direct")
    encode("bridge")
    print("""set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem direct_checked : forestCheck 1000 820 direct = true := by decide +kernel
theorem bridge_checked : forestCheck 14400 1000 bridge = true := by decide +kernel

theorem window {n r s x y T : ℕ} (hl : 820 ≤ n) (hn : n < 14400)
    (ha : 4 ≤ r) (hr : r ≤ s) (hs : 400*s^2 < 729*n)
    (hv : Supported (if n < 1000 then direct else bridge) n r s (n^2) x y T) :
    x+y ≤ T := by
  have hb : s ≤ 162 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 163 ≤ s by omega) 2
    omega
  split at hv
  · exact forest_sound direct_checked hl (by omega) ha hr hb hs hv
  · exact forest_sound bridge_checked (by omega) hn ha hr hb hs hv

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized""")

def integer():
    print("""import Nonstarred.Cutoff820.AllOrders.FiberTree

-- Generated with python3 Normalized/encode.py --fiber
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
""")
    encode("direct", True)
    encode("wide", True)
    print("""set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem direct_checked : checkRoots 1000 820 direct = true := by decide +kernel
theorem wide_checked : checkRoots 14400 1000 wide = true := by decide +kernel

theorem window {n r s P C T : ℕ} (hl : 820 ≤ n) (hn : n < 14400)
    (ha : 4 ≤ r) (hr : r ≤ s) (hs : 400*s^2 < 729*n)
    (hv : Verified (if n < 1000 then direct else wide) n r s P C T) :
    P+C ≤ T := by
  have hb : s ≤ 162 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 163 ≤ s by omega) 2
    omega
  split at hv
  · exact roots_sound direct_checked hl (by omega) ha hr hb hs hv
  · exact roots_sound wide_checked (by omega) hn ha hr hb hs hv

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber""")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--fiber", action="store_true")
    if parser.parse_args().fiber:
        integer()
    else:
        regression()
