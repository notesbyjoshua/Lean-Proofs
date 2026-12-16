import Nonstarred.OneSidedAllocationLean.ClassTwoEndpoints
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos272.Nonstarred

open Finset

theorem class_two_three_lists {R n l p : ℕ} {A I D : Finset ℕ}
    (hRl : R < l) (hlp : l ≤ p) (hpn : p ≤ n+1)
    (hA : A ⊆ Ioc R l) (hI : I ⊆ Ico l p) (hD : D ⊆ Icc p n) :
    A.card+I.card+D.card ≤ n-R+1 := by
  have ha := card_le_card hA
  have hi := card_le_card hI
  have hd := card_le_card hD
  rw [Nat.card_Ioc] at ha
  rw [Nat.card_Ico] at hi
  rw [Nat.card_Icc] at hd
  omega

theorem class_two_grouped_list_budget {n q m x : ℕ} (A I D : ℕ → ℕ)
    (hm : m+1 ≤ q) (hq : q ≤ n) (hcount : ∀ j ∈ range m, A j+I (j+1)+D (j+1) ≤ x+1)
    (hA : A m ≤ n) (hI : I 0 ≤ n) (hD : D 0 ≤ n)
    {free : ℕ} (hfree : free ≤ (q-(m+1))*x) :
    free+(∑ j ∈ range (m+1), (A j+I j+D j)) ≤ q*x+4*n := by
  have h := sum_le_sum hcount
  rw [sum_const,nsmul_eq_mul,card_range] at h
  simp only [sum_add_distrib] at h ⊢
  rw [sum_range_succ A, sum_range_succ' I, sum_range_succ' D]
  have hmul : m*x+(q-(m+1))*x+x = q*x := by
    have he : (m+(q-(m+1)))+1 = q := by omega
    calc
      _ = ((m+(q-(m+1)))+1)*x := by ring
      _ = _ := by rw [he]
  rw [Nat.cast_id,Nat.mul_add,mul_one] at h
  omega

#print axioms class_two_three_lists
#print axioms class_two_grouped_list_budget

end Erdos272.Nonstarred
