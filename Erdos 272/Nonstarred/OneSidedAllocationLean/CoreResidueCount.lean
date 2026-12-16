import Nonstarred.OneSidedAllocationLean.CoreOutsideDepth

namespace Erdos272.Nonstarred

open Finset

theorem selected_core_residue_cardinality {n d L h r : ℕ}
    {F S : Finset (Finset ℕ)} (hF : Admissible n F) (hS : S ⊆ F)
    (hd : 0 < d) (hdn : d ≤ n)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hz : ∀ A ∈ S, (A \ P A).Nonempty) (hr : ∀ A ∈ S, a A % d = r) :
    S.card*L ≤ n*(n/d) := by
  let Z := Icc 1 n
  let V := fun z => S.filter fun A => z ∈ A \ P A
  have hcover : S ⊆ Z.biUnion V := by
    intro A hA
    obtain ⟨z,hzA⟩ := hz A hA
    have hzG : z ∈ Z := mem_Icc.mpr (hF.1.1.1 A (hS hA) z (mem_sdiff.mp hzA).1)
    exact mem_biUnion.mpr ⟨z,hzG,mem_filter.mpr ⟨hA,hzA⟩⟩
  have hm (z : ℕ) : (V z).card*L ≤ n/d :=
    selected_core_outside_multiplicity_in_residue hF ((filter_subset _ _).trans hS) hd hdn
      P a k (fun A hA => hcore A (mem_filter.mp hA).1)
      (fun A hA => hrep A (mem_filter.mp hA).1)
      (fun A hA => hclose A (mem_filter.mp hA).1)
      (fun A hA => hlen A (mem_filter.mp hA).1)
      (fun A hA => (mem_filter.mp hA).2)
      (fun A hA => hr A (mem_filter.mp hA).1)
  have hsum : S.card ≤ ∑ z ∈ Z, (V z).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hs : (∑ z ∈ Z, (V z).card*L) ≤ ∑ _ ∈ Z, n/d :=
    sum_le_sum (fun z _ => hm z)
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hs
  have hZ : Z.card = n := by simp [Z,Nat.card_Icc]
  simpa only [hZ,Nat.cast_id] using (Nat.mul_le_mul_right L hsum).trans hs

#print axioms selected_core_residue_cardinality

end Erdos272.Nonstarred
