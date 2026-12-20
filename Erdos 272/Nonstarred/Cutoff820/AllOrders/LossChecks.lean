import Nonstarred.Cutoff820.AllOrders.DenseChecks
open Erdos272.Nonstarred.Cutoff820.AllOrders.DenseChecks
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Loss

def keep (far : Bool) (p : Nat) : Prop :=
  (if far then p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 15 ∨ p = 25
   else p = 2 ∨ p = 3 ∨ p = 5) ∨
  (7 ≤ p ∧ p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0)

instance (f : Bool) (p : Nat) : Decidable (keep f p) := by unfold keep; infer_instance

def mask (f : Bool) (g : Nat → Nat) (p : Nat) := if keep f p then g p else 0
def rr (p : Nat) := (999999/p)+1
def pairs (k p : Nat) :=
  let a := (k+p-1)/p
  a*(a-1)/2

def comp (f : Bool) (k : Nat) : Prop :=
  let h := addUp (mask f (pairs k)) 160
  if f then 4*(k+1)^2 + 10*h ≤ 5*(k*(k-1))
  else k^2 + 4*h ≤ 2*(k*(k-1))

instance (f : Bool) (k : Nat) : Decidable (comp f k) := by unfold comp; dsimp; infer_instance

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem finite (f : Bool) (k : Nat) (hl : (if f then 38 else 16) ≤ k) (hu : k ≤ 160) :
    comp f k := by
  cases f with
  | false =>
    have h : sweep (fun i => comp false (16+i)) 144 = true := by decide +kernel
    simp at hl
    have he := swept _ _ h (k-16) (by omega)
    rwa [show 16+(k-16)=k by omega] at he
  | true =>
    have h : sweep (fun i => comp true (38+i)) 122 = true := by decide +kernel
    simp at hl
    have he := swept _ _ h (k-38) (by omega)
    rwa [show 38+(k-38)=k by omega] at he

theorem sums (f : Bool) :
    addUp (mask f (fun p => rr (p*p))) 160 ≤ (if f then 123000 else 453000) ∧
    addUp (mask f rr) 160 ≤ 2000000 := by
  cases f <;> decide +kernel

#print axioms finite
#print axioms sums
end Erdos272.Nonstarred.Cutoff820.AllOrders.Loss
