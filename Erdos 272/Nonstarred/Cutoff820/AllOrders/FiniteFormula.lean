import Nonstarred.Cutoff820.AllOrders.FiniteStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

def triangleSum (x : ℕ) := x*(x+1)/2

theorem triangle_step (x : ℕ) : triangleSum (x+1) = triangleSum x + (x+1) := by
  unfold triangleSum
  rw [show (x+1)*(x+1+1) = x*(x+1) + 2*(x+1) by ring]
  omega

theorem triangle_diff (m k : ℕ) :
    triangleSum (m+1-k) = triangleSum (m+1-(k+1)) + (m+1-k) := by
  by_cases h : k ≤ m
  · rw [show m+1-k = m+1-(k+1)+1 by omega, triangle_step]
  rw [show m+1-k = 0 by omega,show m+1-(k+1)=0 by omega,Nat.add_zero]

/-- Closed form of the interval stock used by both finite verifiers.
The lower length is positive so that the formula also works on an empty board. -/
theorem stock_identity (n k : ℕ) (hk : 1 ≤ k) :
    lengthStock n k + triangleSum (n/2+1-k) + triangleSum ((n-1)/2+1-k) =
    triangleSum (n+1-k) := by
  generalize he : n+1-k = i
  induction i generalizing k with
  | zero =>
    have hm : n < k := by omega
    rw [lengthStock,Icc_eq_empty_of_lt hm,sum_empty,show n/2+1-k=0 by omega,
      show (n-1)/2+1-k=0 by omega]
    rfl
  | succ i ih =>
    have hl : k ≤ n := by omega
    have recu := ih (k+1) (by omega) (by omega)
    have hs : lengthStock n k = min k (n+1-k) + lengthStock n (k+1) := by
      have eq : Icc k n = insert k (Icc (k+1) n) := by
        ext x
        simp only [mem_insert,mem_Icc]
        omega
      rw [lengthStock,eq,sum_insert (by simp),lengthStock]
    rw [hs,triangle_diff (n/2) k,triangle_diff ((n-1)/2) k,triangle_step]
    omega

def stockValue (n k : ℕ) :=
  triangleSum (n+1-k) - triangleSum (n/2+1-k) - triangleSum ((n-1)/2+1-k)

theorem stock_eval (n k : ℕ) (hk : 1 ≤ k) : lengthStock n k = stockValue n k := by
  unfold stockValue
  have := stock_identity n k hk
  omega

theorem stock_mono {n m : ℕ} (k : ℕ) (hm : m ≤ n) : lengthStock m k ≤ lengthStock n k := by
  unfold lengthStock
  refine le_trans (sum_le_sum (s := Icc k m) (g := fun i => min i (n+1-i)) ?_) ?_
  · intro i _
    change min i (m+1-i) ≤ min i (n+1-i)
    omega
  apply sum_le_sum_of_subset
  exact fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hm⟩

/-- One evaluation at the predecessor certifies a lower bound on the
union. No correctness assumption on the binary search is needed. -/
theorem long_union_lower {n m L N p : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hm : 1 ≤ m) (hl : m ≤ L)
    (hs : ∀ A ∈ ordinaryRows F, m ≤ A.card) (hp : p ≤ (ordinaryRows F).card)
    (h : N = 0 ∨ stockValue n m + stockValue (N-1) L < p + stockValue n L) :
    N ≤ ((longOrdinary F L).biUnion id).card := by
  rcases h with rfl|h
  · exact Nat.zero_le _
  rw [← stock_eval _ _ hm,← stock_eval _ _ (hm.trans hl),← stock_eval _ _ (hm.trans hl)] at h
  by_contra! he
  have := stock_mono L (Nat.le_sub_one_of_lt he)
  have := long_stock hF hl hs
  omega

#print axioms long_union_lower
#print axioms stock_eval
#print axioms stock_mono
end Erdos272.Nonstarred.Cutoff820.AllOrders
