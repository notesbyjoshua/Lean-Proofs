import Nonstarred.Cutoff820.AllOrders.FiberRate
import Nonstarred.Cutoff820.AllOrders.WideBase

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide

structure Plan where
  l : ℕ
  N : ℕ
  a : ℕ
  H : ℕ
  spans : List (ℕ × ℕ)

def penalty (a : ℕ) := (a^3+2*a-3*a^2)/6

def gainOK (a l gain : ℕ) : Bool :=
  Nat.beq gain 0 || Nat.ble (simpleStock l a + penalty a + gain) (base l)

/-- The gain is a lower bound for the saving relative to stock at 4.
The subtraction is performed before the budget comparison. -/
def prices (H gain : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k+1 => Nat.ble (Nat.mul H (Nat.mul n n))
      (Nat.mul 1000000000 (Nat.sub (Nat.div (Nat.mul n (Nat.pred n)) 2)
        (Nat.sub (base n) gain))) && prices H gain (n+1) k

def scan (N a H : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | l, [] => Nat.ble (N+1) l
  | l, (stop,gain)::xs => Nat.ble l stop && Nat.ble stop N &&
    gainOK a l gain && prices H gain l (stop+1-l) && scan N a H (stop+1) xs

def Plan.check (p : Plan) : Bool :=
  Nat.ble 1000 p.l && Nat.ble p.N 14399 && Nat.ble 4 p.a && scan p.N p.a p.H p.l p.spans

theorem prices_sound {n l k H gain : ℕ} (h : prices H gain l k) (hl : l ≤ n)
    (hu : n < l+k) : H*n^2 ≤ 1000000000*(n*(n-1)/2-(base n-gain)) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [prices,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl|ht
    · rw [sq,← Nat.pred_eq_sub_one]
      exact Nat.le_of_ble_eq_true h.1
    exact ih h.2 ht (by omega)

theorem scan_sound {n l N a H : ℕ} {xs : List (ℕ × ℕ)}
    (h : scan N a H l xs) (hl : l ≤ n) (hu : n ≤ N) :
    ∃ v gain, l ≤ v ∧ v ≤ n ∧ gainOK a v gain ∧
      H*n^2 ≤ 1000000000*(n*(n-1)/2-(base n-gain)) := by
  induction xs generalizing l with
  | nil =>
    rw [scan] at h
    have := Nat.le_of_ble_eq_true h
    omega
  | cons y ys ih =>
    obtain ⟨z,gain⟩ := y
    simp only [scan,Bool.and_eq_true] at h
    have hz := Nat.le_of_ble_eq_true h.1.1.1.1
    rcases le_or_gt n z with ht|ht
    · exact ⟨l,gain,le_rfl,hl,h.1.1.2,prices_sound h.1.2 hl (by omega)⟩
    obtain ⟨v,j,hv,he⟩ := ih h.2 ht
    exact ⟨v,j,by omega,he⟩

#print axioms prices_sound
#print axioms scan_sound
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Wide
