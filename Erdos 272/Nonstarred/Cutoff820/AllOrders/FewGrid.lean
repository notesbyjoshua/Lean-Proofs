import Init
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Few

def Q : Nat := 1000000

structure Box where
  a : Nat
  b : Nat
  l : Nat
  r : Nat

def height (C : Box) (d : Nat) := ((Q-2*C.l)/d+1-C.a)

def total (C : Box) : Nat → Nat
  | 0 => 0
  | k+1 => total C k + (height C (k+2))^2

def stock (C : Box) := 129*C.r*(Q-C.r)+100*total C 15

def valid (C : Box) (v : Nat) :=
  decide (2*C.r ≤ Q ∧ C.b ≤ Q ∧ 2*Q*C.b ≤ 2*Q*v+C.b^2)

def direct (C : Box) (v : Nat) :=
  decide (50*stock C + 2500*Q^2 + 10000*Q*v ≤ 4859*Q^2)

def joint (C : Box) (v t k z : Nat) :=
  decide (5*Q^3 ≤ 1640*C.a^2*z ∧ 4*k ≤ Q+4*v ∧
    (Q+4*v)*(Q^2+4*t*C.b+2*t^2) + Q*(Q+4*v-(2*C.l+2*C.a+2*t))^2 ≤
      (Q+4*v)*(4*Q*k) ∧
    50*stock C + 10000*Q*k + 2500*z*(Q+4*v) ≤ 4859*Q^2+10000*z*k)

inductive Tree where
  | d (v : Nat)
  | j (v t k z : Nat)
  | s (m : Nat) (u v : Tree)
  | x (m : Nat) (u v : Tree)

def check : Tree → Box → Bool
  | .d v,C => valid C v && direct C v
  | .j v t k z,C => valid C v && joint C v t k z
  | .s m u v,C => check u {C with b := m} && check v {C with a := m}
  | .x m u v,C => check u {C with r := m} && check v {C with l := m}

def initial : Box := ⟨75000,300000,0,500000⟩
end Erdos272.Nonstarred.Cutoff820.AllOrders.Few
