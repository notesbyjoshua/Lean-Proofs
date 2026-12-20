import Init

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid

-- Integral units for the three coordinates. The split points are supplied
-- explicitly. Soundness does not depend on how they were chosen.
def Q : Nat := 7036874417766400
def N := 819*Q
def D : Nat := 768398400

structure Cell where
  a : Nat
  b : Nat
  l : Nat
  r : Nat
  i : Nat
  j : Nat

def clip (m i j : Nat) := min (2*j) (max (2*i) m)
def area (m w k : Nat) := (2*m-k)^2 - (w-k)^2 - (2*m-w-k)^2

def X4 (C : Cell) :=
  let w := clip (N-C.i) C.l C.r
  w * (2*(N-C.i)-w)

def Q2 (C : Cell) :=
  let m := N-C.l
  min (area m (clip m C.i C.j) (2*C.a)) (2*(N-C.b-C.l)^2)

def A8 (C : Cell) (d : Nat) :=
  let m := N-C.l + d*Q
  area m (clip m C.i C.j) ((2*C.a-Q)*d) + (d*Q)^2

def S8 (C : Cell) (odd : Bool) (d : Nat) :=
  if d = 2 ∧ odd = false then 0 else
  let m := N + 2*d*Q
  area m m ((2*C.a-Q)*d) + (d*Q)^2

def term (C : Cell) (odd : Bool) (x d : Nat) :=
  (D/(d*d))*max (A8 C d) (S8 C odd d - 2*x)

def total (C : Cell) (odd : Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total C odd x k + term C odd x (k+2)

def first (C : Cell) (odd : Bool) : Bool :=
  let x := X4 C
  decide (D*(658*x+18400*N*Q+1600*C.b*N) + 200*(D*A8 C 1 + total C odd x 10)
    ≤ D*(800*C.b^2+800*N^2))

def second (C : Cell) (odd : Bool) (z t K : Nat) : Bool :=
  let v := if odd then 100-2*t else 0
  decide (z*N ≤ 100*C.i ∧
    200*total C odd 0 10 + D*(4800*N*Q + 16*K*N*Q + t*(20*N*Q+2*Q2 C) +
      v*(16*N*Q+(N-C.l)^2)) ≤ D*(1600*C.l*Q + 8*t*(N-C.b)^2 + 2*v*N^2))

def valid (C : Cell) := decide (Q ≤ C.a ∧ C.b ≤ N ∧ C.l+C.i ≤ N)

inductive Tree where
  | f
  | s (z t K : Nat)
  | len (m : Nat) (u v : Tree)
  | left (m : Nat) (u v : Tree)
  | pivot (m : Nat) (u v : Tree)

def menu (z t K : Nat) := decide ((z = 0 ∧ t = 14 ∧ K = 120) ∨
  (z = 2 ∧ t = 17 ∧ K = 100) ∨ (z = 8 ∧ t = 22 ∧ K = 140) ∨
  (z = 11 ∧ t = 25 ∧ K = 140) ∨ (z = 14 ∧ t = 28 ∧ K = 150) ∨
  (z = 19 ∧ t = 33 ∧ K = 160) ∨ (z = 21 ∧ t = 35 ∧ K = 150) ∨
  (z = 27 ∧ t = 42 ∧ K = 150) ∨ (z = 34 ∧ t = 50 ∧ K = 140))

def check (odd : Bool) : Tree → Cell → Bool
  | .f, C => valid C && first C odd
  | .s z t K, C => valid C && menu z t K && second C odd z t K
  | .len m u v, C => check odd u {C with b := m} && check odd v {C with a := m}
  | .left m u v, C => check odd u {C with r := m} && check odd v {C with l := m}
  | .pivot m u v, C => check odd u {C with j := m} && check odd v {C with i := m}

def initial : Cell := ⟨17*N/200,7*N/25,0,N,0,N⟩
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid
