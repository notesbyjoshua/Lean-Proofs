import Nonstarred.Cutoff820.AllOrders.Branches
import Nonstarred.Cutoff820.AllOrders.DenseStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

theorem dense_small (n c : ℕ) {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 820 ≤ n) (hF : Admissible n F) (hc : c ∈ shortCore n F 3)
    (hd : n-1 < (shortRows F).card)
    (hb : B ∈ F) (hom : c ∉ B)
    (hs : 25*B.card ≤ 2*n ∨ (1350 ≤ n ∧ 200*B.card ≤ 17*n)) :
    F.card ≤ n.choose 2+1 := by
  let P := F.filter (fun A => A.card = 2)
  let T := F.filter (fun A => A.card = 3)
  let X := rootedMembers (crookedMembers F) c
  let Y := crookedOff F c
  let G := F.filter (fun A => 3 ≤ A.card ∧ NonemptyAP A)
  obtain ⟨hc,hroot⟩ := mem_shortCore.mp hc
  have hst : shortRows F ⊆ P ∪ T := by
    intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have := row_min hF A ha
    simp only [P,T,mem_union,mem_filter,ha,true_and]
    omega
  have hpt := lt_of_lt_of_le hd ((card_le_card hst).trans (card_union_le P T))
  have hy : P.card + Y.card ≤ 3*n-5 := by
    refine many_short_sharp (by omega) hc hF hpt ?_ ?_ (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨ha,hroot A ha (by omega),h⟩
    · intro A ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨ha,hroot A ha h.le,h⟩
  have hstock : G.card ≤ genuineStock n :=
    genuine_ap_stock_bound hF (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hsum := dense_comparison hn hs (rooted_contact hF hc hb hom)
  have hsub : F ⊆ G ∪ X ∪ (P ∪ Y) := by
    intro A ha
    have hlo := row_min hF A ha
    by_cases ht : A.card = 2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,ht⟩))
    by_cases hap : NonemptyAP A
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,by omega,hap⟩))
    have hk : A ∈ crookedMembers F := mem_filter.mpr ⟨ha,hap⟩
    by_cases he : c ∈ A
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,he⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hk,he⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (card_union_le G X) (card_union_le P Y)).trans
      ((Nat.add_le_add (Nat.add_le_add_right hstock _) hy).trans hsum)))

#print axioms dense_small

theorem dense_obstruction {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F) (hbig : n.choose 2+1 < F.card)
    (hd : n-1 < (shortRows F).card) :
    ∃ c ∈ shortCore n F 3, ∀ B ∈ F, c ∉ B →
      2*n < 25*B.card ∧ (1350 ≤ n → 17*n < 200*B.card) := by
  obtain ⟨_,s,c,_,_,hs,_,_,_,hc,_⟩ := counterexample_prices hn hF hbig
  have h := shortCore_antitone (by omega : 3 ≤ s-1) hc
  refine ⟨c,h,?_⟩
  intro B hb hom
  have bad := mt (dense_small n c hn hF h hd hb hom) (not_le_of_gt hbig)
  omega

#print axioms dense_obstruction
end Erdos272.Nonstarred.Cutoff820.AllOrders
