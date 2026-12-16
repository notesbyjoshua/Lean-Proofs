import Nonstarred.NearStarLean.RootedBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos272.Nonstarred

open Finset

theorem pair_catalogue_endpoint_deletion {G X : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hQ : Q ⊆ G.powersetCard 2) :
    (Q.filter fun S => (S∩X).Nonempty).card ≤ X.card*G.card := by
  let P := fun x => Q.filter fun S => x ∈ S
  let T := Q.filter fun S => (S∩X).Nonempty
  have ht : T ⊆ X.biUnion P := by
    intro S hS
    obtain ⟨hSQ,x,hx⟩ := mem_filter.mp hS
    obtain ⟨hxS,hxX⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,hxX,mem_filter.mpr ⟨hSQ,hxS⟩⟩
  have hP (x : ℕ) : (P x).card ≤ G.card := by
    have hp : (P x).card ≤ (G.powersetCard 1).card := by
      apply card_le_card_of_injOn (fun S => S.erase x)
      · intro S hS
        obtain ⟨hSQ,hx⟩ := mem_filter.mp hS
        obtain ⟨hSG,hcard⟩ := mem_powersetCard.mp (hQ hSQ)
        exact mem_powersetCard.mpr ⟨fun y hy => hSG (mem_erase.mp hy).2,
          by rw [card_erase_of_mem hx,hcard]⟩
      · intro S hS V hV he
        change S.erase x = V.erase x at he
        rw [← insert_erase (mem_filter.mp hS).2,← insert_erase (mem_filter.mp hV).2,he]
    simpa [card_powersetCard] using hp
  exact (card_le_card ht).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => hP x))

theorem two_endpoint_defective_charge_deletion {n c L R : ℕ} {Q : Finset (Finset ℕ)}
    (hc : c ∈ Icc 1 n) (hQ : Q ⊆ (noncentralGround n c).powersetCard 2) :
    (Q.filter fun S => (S∩{L,R}).Nonempty).card ≤ 2*n := by
  have h := pair_catalogue_endpoint_deletion (X := {L,R}) hQ
  have hX : ({L,R} : Finset ℕ).card ≤ 2 := card_insert_le _ _
  have hg : (noncentralGround n c).card ≤ n := by
    unfold noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc]
    omega
  exact h.trans (Nat.mul_le_mul hX hg)

#print axioms pair_catalogue_endpoint_deletion
#print axioms two_endpoint_defective_charge_deletion

end Erdos272.Nonstarred
