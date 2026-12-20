import Mathlib.Tactic.IntervalCases
import Nonstarred.Cutoff820.AllOrders.Completion
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

theorem box_sum (a b : ℕ) :
    (box a b).card = ∑ i ∈ Ioc 0 a, ∑ j ∈ Ioc 0 b, if Nat.Coprime i j then 1 else 0 := by
  rw [← sum_product', sum_boole, Nat.cast_id]
  rfl

theorem box_cell (a b : ℕ) :
    (box (a+1) (b+1)).card + (box a b).card =
    (box (a+1) b).card + (box a (b+1)).card + (Nat.gcd (a+1) (b+1) == 1).toNat := by
  have hi (k : ℕ) : Ioc 0 (k+1) = insert (k+1) (Ioc 0 k) := by
    ext; simp only [mem_Ioc,mem_insert]; omega
  rw [box_sum,box_sum,box_sum,box_sum,hi a,sum_insert (by simp),sum_insert (by simp)]
  have hj : (∑ j ∈ Ioc 0 (b+1), if Nat.Coprime (a+1) j then 1 else 0 : ℕ) =
      (Nat.gcd (a+1) (b+1) == 1).toNat +
        ∑ j ∈ Ioc 0 b, if Nat.Coprime (a+1) j then 1 else 0 := by
    rw [hi b,sum_insert (by simp)]
    by_cases h : Nat.gcd (a+1) (b+1) = 1
    · simp [Nat.Coprime,h]
    · simp [Nat.Coprime,h]
  rw [hj]
  omega

theorem removed_le (b w : ℕ) (hw : w ≤ b) :
    (removed b w).card ≤ (w-1)*(b-(w-1))-1 := by
  rw [removed_card hw]
  split
  · rw [cross_partition (show w-1 ≤ b by omega),Nat.add_sub_cancel_left]
    apply Nat.sub_le_sub_right
    unfold cop
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero]
  · exact Nat.zero_le _

theorem cost_le (a b w : ℕ) (hw : w ≤ b) :
    pairs a b - apLoss a b ≤ fullPairs a b w + ((w-1)*(b-(w-1))-1) := by
  have h := removed_le b w hw
  rw [removed_card hw] at h
  unfold fullPairs
  dsimp only
  omega

theorem slots_zero (a b : ℕ) (hh : 3 ≤ a+b) :
    (slots a b 0).card = (a+1)*(b+1) + (2-a)*(3-a)/2 + (2-b)*(3-b)/2 - 6 := by
  let S := Icc 0 a ×ˢ Icc 0 b
  let T := S.filter (fun p => ¬ 3 ≤ p.1+p.2)
  have ht : T = ((Icc 0 (min a 2)) ×ˢ Icc 0 (min b 2)).filter (fun p => ¬ 3 ≤ p.1+p.2) := by
    ext ⟨x,y⟩
    simp only [T,S,mem_filter,mem_product,mem_Icc,le_min_iff]
    omega
  have hc : (slots a b 0).card + T.card = (a+1)*(b+1) := by
    rw [← show S.card = (a+1)*(b+1) by simp [S,Nat.card_Icc]]
    exact filter_card_add_filter_neg_card_eq_card _
  rw [ht] at hc
  have t (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) (hij : 2 ≤ i+j) :
      (((Icc 0 i) ×ˢ Icc 0 j).filter (fun p => ¬ 3 ≤ p.1+p.2)).card +
        (2-i)*(3-i)/2 + (2-j)*(3-j)/2 = 6 := by
    interval_cases i <;> interval_cases j <;> first | omega | decide
  have h := t (min a 2) (min b 2) (by omega) (by omega) (by omega)
  have e (x : ℕ) : (2-min x 2)*(3-min x 2)/2 = (2-x)*(3-x)/2 := by
    rcases le_total x 2 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,show 2-x = 0 by omega]; simp
  rw [e,e] at h
  omega

theorem slots_two (a b : ℕ) (hb : 2 ≤ b) :
    (slots a b 2).card + 1 ≤ (a+1)*(b-1) := by
  let S := Icc 0 a ×ˢ Icc 2 b
  have he : (0,2) ∉ slots a b 2 := by simp [slots]
  have sub : insert (0,2) (slots a b 2) ⊆ S :=
    insert_subset (mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩)
      (filter_subset _ _)
  have h := card_le_card sub
  rw [card_insert_of_not_mem he] at h
  simpa only [S,card_product,Nat.card_Icc,Nat.sub_zero,show b+1-2 = b-1 by omega] using h

#print axioms box_cell
#print axioms slots_zero
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
