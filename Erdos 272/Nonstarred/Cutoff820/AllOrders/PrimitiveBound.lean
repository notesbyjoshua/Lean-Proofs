import Nonstarred.Cutoff820.AllOrders.Rectangle

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

/-- All unordered primitive pairs in the two arms, before exclusions. -/
def pairs (a b : ℕ) : ℕ :=
  (box a a).card / 2 + (box b b).card / 2 + (box a b).card

/-- Allow all three possible AP triples and every crossing, even the boundary pair. -/
def reserve (a b r : ℕ) : ℕ :=
  pairs a b - 3 - (cop (Ioc 0 r) (Ioc r b)).card

theorem primitive_sieve (a b r : ℕ) (hr : r ≤ b) :
    30/100*((a : ℚ)+b)^2 - 64/100*r*((b : ℚ)-r) - 3*((a : ℚ)+b) - 4 ≤
    (reserve a b r : ℚ) := by
  have h : (box a a).card + (box b b).card + 2*(box a b).card ≤
      2*reserve a b r + 8 + 2*(cop (Ioc 0 r) (Ioc r b)).card := by
    unfold reserve pairs
    omega
  have h' : ((box a a).card : ℚ) + (box b b).card + 2*(box a b).card ≤
      2*(reserve a b r : ℚ) + 8 + 2*(cop (Ioc 0 r) (Ioc r b)).card := by
    exact_mod_cast h
  linarith only [rectangle a a,rectangle b b,rectangle a b,crossing hr,h',
    Nat.cast_nonneg (α := ℚ) a,Nat.cast_nonneg (α := ℚ) b]

#print axioms primitive_sieve
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
