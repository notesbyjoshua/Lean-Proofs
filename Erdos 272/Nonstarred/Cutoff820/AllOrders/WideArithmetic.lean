import Init

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide

/-- For quotients at least five the entire loss from lengths below four
is six. The tail uses the increments at quotients 3, 4, 5, 6, ... -/
def full (q : Nat) := Nat.sub (Nat.div (Nat.mul (Nat.add q 2) (Nat.add q 2)) 4) 6

def first (M : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (first M k) (full (Nat.div M (Nat.add k 2)))

def rest (M T : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (rest M T k) (Nat.mul (Nat.div (Nat.add k 8) 2)
      (Nat.sub (Nat.div M (Nat.add k 6)) T))

def short (M T : Nat) :=
  (M/3-T) + 2*(M/4-T) + 3*(M/5-T)

def pivot (M : Nat) := if M < 2400 then 40 else if M < 4900 then 60 else
  if M < 8500 then 80 else 110

def compute (M T : Nat) :=
  first M (T-1) + short M T + rest M T (M/(T+1)-5)

def digit (code offset : Nat) :=
  Nat.land (Nat.shiftRight code (Nat.mul offset 32)) 4294967295

def test (s : Nat → Nat) : Nat → Nat → Bool
  | _, 0 => true
  | n, k+1 => Nat.beq (s n) (compute (n-1) (pivot (n-1))) && test s (n+1) k

theorem joinTests {s : Nat → Nat} {l a b : Nat} (h : test s l a)
    (u : test s (l+a) b) : test s l (a+b) := by
  induction a generalizing l with
  | zero => rw [Nat.zero_add]; exact u
  | succ a ih =>
    rw [test,Bool.and_eq_true] at h
    rw [Nat.succ_add,test,Bool.and_eq_true]
    exact ⟨h.1,ih h.2 (by rw [show l+1+a = l+(a+1) by omega]; exact u)⟩

theorem test_sound {s : Nat → Nat} {l k n : Nat} (hc : test s l k)
    (hl : l ≤ n) (hu : n < l+k) : s n = compute (n-1) (pivot (n-1)) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [test,Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le hl with rfl|ht
    · exact Nat.eq_of_beq_eq_true hc.1
    exact ih hc.2 ht (by omega)

#print axioms joinTests
#print axioms test_sound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide
