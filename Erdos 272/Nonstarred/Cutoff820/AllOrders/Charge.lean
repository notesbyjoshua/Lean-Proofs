import Nonstarred.Cutoff820.AllOrders.RemainingCases
import Nonstarred.Cutoff820.AllOrders.LossPrice

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n s c : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}

noncomputable def underpaid (s c : ℕ) (F : Finset (Finset ℕ)) :=
  (crookedOff F c).filter (fun A => 5*(intrinsic A).card < 2*s^2)

theorem underpaid_one (hn : 820 ≤ n) (hc : c ∈ shortCore n F (s-1))
    (hl : 729*n ≤ 400*s^2) (ha : A ∈ underpaid s c F) :
    A ∈ F ∧ 39 ≤ s ∧ s ≤ A.card ∧ deficit A = 1 ∧ 7*s^2 ≤ 30*(intrinsic A).card := by
  obtain ⟨hh,ht⟩ := mem_filter.mp ha
  obtain ⟨hh,ho⟩ := mem_filter.mp hh
  obtain ⟨ha,hap⟩ := mem_filter.mp hh
  have hs : 39 ≤ s := by
    by_contra! he
    have := Nat.pow_le_pow_left (show s ≤ 38 by omega) 2
    omega
  have hm : s ≤ A.card := by
    by_contra! he
    exact ho ((mem_shortCore.mp hc).2 A ha (by omega))
  have hd := (fee_lower hap (by decide : 2 ≤ 39) (hs.trans hm) 1).1
  obtain ⟨hp,hq⟩ := omitter_price (hs.trans hm) hd
  have := Nat.pow_le_pow_left hm 2
  unfold deficit at *
  exact ⟨ha,hs,hm,by omega,by omega⟩

theorem charge_of_count (hn : 820 ≤ n) (hc : c ∈ shortCore n F (s-1))
    (hl : 729*n ≤ 400*s^2) (he : 5*(underpaid s c F).card ≤ 3*n) :
    OmitterCharge n s c F := by
  have h : ∑ _A ∈ crookedOff F c, 12*s^2 ≤ ∑ A ∈ crookedOff F c,
      (30*(intrinsic A).card + if 5*(intrinsic A).card < 2*s^2 then 5*s^2 else 0) := by
    apply sum_le_sum
    intro A ha
    split
    · rename_i ht
      have := (underpaid_one hn hc hl (A := A) (mem_filter.mpr ⟨ha,ht⟩)).2.2.2.2
      omega
    · omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,← mul_sum,
    smul_eq_mul,smul_eq_mul] at h
  unfold OmitterCharge
  unfold underpaid at he
  linarith only [h,Nat.mul_le_mul_right (s^2) he]

theorem few_of_count (hn : 820 ≤ n) (hF : Admissible n F)
    (hfew : (shortRows F).card ≤ n-1) (hc : c ∈ shortCore n F (s-1))
    (hb : B ∈ F) (ho : c ∉ B) (hsize : B.card = s)
    (hl : 729*n ≤ 400*s^2) (hu : 2*s^2 ≤ 5*n)
    (he : 5*(underpaid s c F).card ≤ 3*n) : F.card ≤ n.choose 2 := by
  exact few_ceiling hn hF hfew (mem_shortCore.mp hc).1 hb ho hsize hl hu
    (charge_of_count hn hc hl he)

#print axioms underpaid_one
#print axioms charge_of_count
#print axioms few_of_count
end Erdos272.Nonstarred.Cutoff820.AllOrders
