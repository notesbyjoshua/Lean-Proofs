import Nonstarred.OneSidedAssemblyLean.ExceptionCounting

namespace Erdos272.Nonstarred.Cutoff820

open Finset

/-- A floor sum independent of the position of the root. -/
def floorExceptionBound (n : ℕ) : ℕ :=
  2 * (∑ k ∈ Icc 2 n, (n-1)/k) +
    ∑ p ∈ primeIndexPairs n, (n-1)/(p.1*p.2)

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

theorem exception_slots_floor_bound {n c : ℕ} (hc : c ∈ Icc 1 n) :
    (exceptionSlots n c n).card ≤ floorExceptionBound n := by
  classical
  have hd (k : ℕ) :
      ((univ : Finset Bool).biUnion (divisibleSlotsAt n c k)).card ≤ 2*((n-1)/k) := by
    apply card_biUnion_le.trans
    refine (sum_le_sum (fun s _ => divisible_slot_floor n c k s)).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left 2 (two_side_division hc)
  have hp (p : ℕ × ℕ) :
      ((univ : Finset Bool).biUnion (primeSlotsAt n c p)).card ≤ (n-1)/(p.1*p.2) :=
    card_biUnion_le.trans ((sum_le_sum (fun s _ => prime_slot_floor n c p s)).trans
      (two_side_division hc))
  have hdiv :
      (divisibleExceptionSlots n c).card ≤ 2 * (∑ k ∈ Icc 2 n, (n-1)/k) := by
    unfold divisibleExceptionSlots
    apply card_biUnion_le.trans
    rw [mul_sum]
    exact sum_le_sum (fun k _ => hd k)
  have hprime : (primeExceptionSlots n c n).card ≤ ∑ p ∈ primeIndexPairs n, (n-1)/(p.1*p.2) :=
    card_biUnion_le.trans (sum_le_sum (fun p _ => hp p))
  exact (card_union_le _ _).trans (Nat.add_le_add hdiv hprime)

theorem floor_exception_mono {a b : ℕ} (hab : a ≤ b) :
    floorExceptionBound a ≤ floorExceptionBound b := by
  have hN := Nat.sub_le_sub_right hab 1
  have hI : ∀ k : ℕ, Icc k a ⊆ Icc k b :=
    fun _ _ hx => mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans hab⟩
  have hP : primeIndexPairs a ⊆ primeIndexPairs b := by
    have he : primeSteps a ⊆ primeSteps b :=
      fun _ hp => mem_filter.mpr ⟨hI 1 (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    intro p hp
    obtain ⟨hm,hlt⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨he hl,he hr⟩,hlt⟩
  unfold floorExceptionBound
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    exact (sum_le_sum (fun _ _ => Nat.div_le_div_right hN)).trans
      (sum_le_sum_of_subset_of_nonneg (hI 2) (fun _ _ _ => Nat.zero_le _))
  · exact (sum_le_sum (fun _ _ => Nat.div_le_div_right hN)).trans
      (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => Nat.zero_le _))

#print axioms exception_slots_floor_bound

end Erdos272.Nonstarred.Cutoff820
