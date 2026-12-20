import Nonstarred.Cutoff820.AllOrders.DenseChecks
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.SmallChecks
open DenseChecks

def cap24 (n d : Nat) :=
  let m := (n-1)/d
  ((2*m+5-48)^2 + 1 - 2*(m+3-48)^2)/8

def test24 (n : Nat) :=
  addUp (cap24 n) ((n-1)/23) + 2024 + (2*((n+820)*24/1000)+2)*n ≤ n*(n-1)/2

instance (n : Nat) : Decidable (test24 n) := by unfold test24; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem checked (n : Nat) (hn : 820 ≤ n) (hu : n < 1200) : test24 n := by
  have h : sweep (fun i => test24 (820+i)) 379 = true := by decide +kernel
  have hh := swept _ _ h (n-820) (by omega)
  rwa [show 820+(n-820) = n by omega] at hh

#print axioms checked
end Erdos272.Nonstarred.Cutoff820.AllOrders.SmallChecks
