import Nonstarred.Cutoff820.ShortCore820.ExactException
import Nonstarred.Cutoff820.CoreThreshold.SideScalar

namespace Erdos272.Nonstarred.Cutoff820
open Finset

private theorem sum_shifted (a r : ℕ) :
    (∑ k ∈ Ico 2 (r+2), a/k) = tally (fun d => a/(d+1)) r := by
  induction r with
  | zero => simp [tally]
  | succ r ih =>
    rw [sum_Ico_succ_top (show 2 ≤ r+2 by omega),ih,tally]

private theorem side_total_eq {a n : ℕ} (h : a < n) :
    (∑ k ∈ Icc 2 n, a/k) = sideTotal a := by
  unfold sideTotal
  rw [← sum_shifted]
  symm
  apply sum_subset
  · intro k hk
    simp only [mem_Icc,mem_Ico] at *
    omega
  · intro k hk hne
    simp only [mem_Icc,mem_Ico] at *
    exact Nat.div_eq_of_lt (by omega)

private theorem two_side_division {n c d : ℕ} (hc : c ∈ Icc 1 n) :
    (∑ s : Bool, sideLength n c s/d) ≤ (n-1)/d := by
  have h := Nat.add_div_le_add_div (c-1) (n-c) d
  rw [show c-1+(n-c)=n-1 by obtain ⟨_,_⟩ := mem_Icc.mp hc; omega] at h
  rw [show (univ : Finset Bool) = {false,true} by decide,sum_pair (by decide)]
  simpa [sideLength] using h

private theorem divisible_slot_floor (n c d : ℕ) (s : Bool) :
    (divisibleSlotsAt n c d s).card ≤ 2*(sideLength n c s/d) := by
  unfold divisibleSlotsAt
  refine card_image_le.trans_eq ?_
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  change (univ : Finset Bool).card * _ = _
  rw [show (univ : Finset Bool).card = 2 by decide]

private theorem prime_slot_floor (n c : ℕ) (p : ℕ × ℕ) (s : Bool) :
    (primeSlotsAt n c p s).card ≤ sideLength n c s/(p.1*p.2) := by
  unfold primeSlotsAt
  exact card_image_le.trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])

theorem side_slots_bound {n c : ℕ} (hn : 820 ≤ n) (hh : n < 886)
    (hl : 150 < c) (hr : c ≤ n-150) :
    (exceptionSlots n c n).card + sideCredit n ≤ floorExceptionBound n := by
  classical
  have hc : c ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,by omega⟩
  have hd (k : ℕ) :
      ((univ : Finset Bool).biUnion (divisibleSlotsAt n c k)).card ≤
        2*((c-1)/k+(n-c)/k) := by
    apply card_biUnion_le.trans
    refine (sum_le_sum (fun s _ => divisible_slot_floor n c k s)).trans ?_
    rw [← mul_sum,show (univ : Finset Bool) = {false,true} by decide,sum_pair (by decide)]
    simp [sideLength]
  have hp (p : ℕ × ℕ) :
      ((univ : Finset Bool).biUnion (primeSlotsAt n c p)).card ≤ (n-1)/(p.1*p.2) :=
    card_biUnion_le.trans ((sum_le_sum (fun s _ => prime_slot_floor n c p s)).trans
      (two_side_division hc))
  have hdiv : (divisibleExceptionSlots n c).card ≤
      2*((∑ k ∈ Icc 2 n, (c-1)/k)+(∑ k ∈ Icc 2 n, (n-c)/k)) := by
    unfold divisibleExceptionSlots
    apply card_biUnion_le.trans
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum (fun k _ => hd k)
  have hprime : (primeExceptionSlots n c n).card ≤ ∑ p ∈ primeIndexPairs n, (n-1)/(p.1*p.2) :=
    card_biUnion_le.trans (sum_le_sum (fun p _ => hp p))
  have ht := (card_union_le _ _).trans (Nat.add_le_add hdiv hprime)
  rw [side_total_eq (by omega : c-1 < n),side_total_eq (by omega : n-c < n)] at ht
  have hs := side_saving (a := c-1) (b := n-c) hn hh (by omega) (by omega) (by omega)
  unfold exceptionSlots floorExceptionBound
  rw [side_total_eq (by omega : n-1 < n)]
  omega

#print axioms side_slots_bound
end Erdos272.Nonstarred.Cutoff820
