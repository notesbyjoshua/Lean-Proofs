import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-! An interval of length n-i has at most min(n-i,i+1) starts.
Indexing by i lets the cutoff vary with the board. -/
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset

def stock (n k : ℕ) := ∑ j ∈ Icc k n, min j (n+1-j)
def heights (n k : ℕ) := (range (n+1)).filter (fun i => i+k ≤ n)
def cost (n a i : ℕ) := min (n-i) (i+1-a)
def cutoff (n m w : ℕ) := max m (n-w)

variable {l n a k m w : ℕ}

theorem reverse_stock (hk : 1 ≤ k) (n a : ℕ) :
    stock (n-a) k = ∑ i ∈ heights n k, cost n a i := by
  let V := (heights n k).filter (fun i => a ≤ i)
  have he : ∑ i ∈ V, cost n a i = ∑ i ∈ heights n k, cost n a i := by
    apply sum_subset (filter_subset _ _)
    intro i hi ho
    have h : i < a := lt_of_not_ge fun h => ho (mem_filter.mpr ⟨hi,h⟩)
    simp [cost,show i+1-a=0 by omega]
  rw [← he,stock]
  symm
  apply sum_bij (fun i _ => n-i)
  · intro i hi
    simp only [V,heights,mem_filter,mem_range,mem_Icc] at *
    omega
  · intro i hi j hj e
    simp only [V,heights,mem_filter,mem_range] at hi hj
    omega
  · intro j hj
    refine ⟨n-j,?_,?_⟩
    · simp only [V,heights,mem_filter,mem_range,mem_Icc] at *
      omega
    · simp only [mem_Icc] at hj
      omega
  intro i hi
  simp only [V,heights,mem_filter,mem_range] at hi
  unfold cost
  omega

theorem stock_diff (hk : 1 ≤ k) (n a : ℕ) :
    stock n k - stock (n-a) k =
      ∑ i ∈ heights n k, (cost n 0 i-cost n a i) := by
  have h := reverse_stock hk n 0
  rw [Nat.sub_zero] at h
  rw [h,reverse_stock hk n a]
  have ht : (∑ i ∈ heights n k, (cost n 0 i-cost n a i)) +
      ∑ i ∈ heights n k, cost n a i = ∑ i ∈ heights n k, cost n 0 i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply Nat.sub_add_cancel
    unfold cost
    omega
  omega

theorem stock_diff_mono (hl : l ≤ n) (hm : 1 ≤ m) (w a : ℕ) :
    stock l (cutoff l m w) - stock (l-a) (cutoff l m w) ≤
    stock n (cutoff n m w) - stock (n-a) (cutoff n m w) := by
  have h (t : ℕ) : 1 ≤ cutoff t m w := hm.trans (le_max_left _ _)
  rw [stock_diff (h l),stock_diff (h n)]
  have hs : heights l (cutoff l m w) ⊆ heights n (cutoff n m w) := by
    intro i hi
    simp only [heights,mem_filter,mem_range,cutoff] at *
    omega
  apply le_trans _ (sum_le_sum_of_subset hs)
  apply sum_le_sum
  intro i _
  unfold cost
  omega

theorem constant_diff_mono (hl : l ≤ n) (hk : 1 ≤ k) (a : ℕ) :
    stock l k - stock (l-a) k ≤ stock n k - stock (n-a) k := by
  simpa only [cutoff,Nat.sub_eq_zero_of_le hl,Nat.sub_self,max_eq_left (Nat.zero_le k)] using
    stock_diff_mono hl hk n a

theorem stock_mono (hl : l ≤ n) (k : ℕ) : stock l k ≤ stock n k := by
  unfold stock
  have hs : Icc k l ⊆ Icc k n :=
    fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hl⟩
  apply le_trans _ (sum_le_sum_of_subset hs)
  apply sum_le_sum
  intro i _
  omega

/-- A single strict comparison at b-1 suffices. Even if l-a is zero,
the positive need implicit in that comparison excludes the empty union. -/
theorem exterior_bound {Δ b : ℕ} (hl : l ≤ n) (hm : 1 ≤ m)
    (hd : stock n (cutoff n m w) ≤ stock (n-a) (cutoff n m w)+Δ)
    (hb : stock (b-1) (cutoff l m w)+Δ < stock l (cutoff l m w)) :
    a ≤ l-b := by
  have ht := stock_diff_mono hl hm w a
  have he : stock (b-1) (cutoff l m w) < stock (l-a) (cutoff l m w) := by omega
  by_contra! ha
  exact (not_le_of_gt he) (stock_mono (show l-a ≤ b-1 by omega) _)

/-- Constant-cutoff version of the lower endpoint rectangle comparison. -/
theorem rectangle_lift {P Q j : ℕ} (hl : l ≤ n) (hk : 1 ≤ k)
    (hP : P + stock n k ≤ Q + stock l k)
    (hQ : Q ≤ stock (n-j) k + w*j) :
    P ≤ stock (l-j) k + w*j := by
  have hd := constant_diff_mono hl hk j
  have hn := stock_mono (Nat.sub_le n j) k
  have := stock_mono (Nat.sub_le l j) k
  omega

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
