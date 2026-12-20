import Nonstarred.Cutoff820.AllOrders.Shared
import Nonstarred.Cutoff820.AllOrders.Contacts

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {n x y : ℕ} {F S : Finset (Finset ℕ)} {U K L : Finset ℕ}

theorem shared_or_singleton (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (board : ∀ A ∈ S, A ⊆ U) (fixed : ∀ A ∈ S, K ⊆ A)
    (hk : 2 ≤ K.card) (hu : K ⊆ U) :
    S.card + K.card ≤ U.card + 1 := by
  classical
  by_cases h : 2 ≤ S.card
  · have hf := hs.trans (show crookedMembers F ⊆ F from filter_subset _ _)
    exact (shared_sites hk (fun A ha B hb => hF.1.1.2 A (hf ha) B (hf hb))
      board fixed (fun _ ha => (mem_filter.mp (hs ha)).2) h).trans (Nat.le_succ _)
  have := card_le_card hu
  omega

/-- A row missing a vertex must contain every neighbour in the triple graph. -/
theorem missed_vertex (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (board : ∀ A ∈ S, A ⊆ U) (hx : x ∈ U) (hk : 2 ≤ K.card)
    (hu : K ⊆ U.erase x) (fixed : ∀ A ∈ S, x ∉ A → K ⊆ A) :
    (S.filter (fun A => x ∉ A)).card + K.card ≤ U.card := by
  let T := S.filter (fun A => x ∉ A)
  have sub : T ⊆ S := filter_subset _ _
  have h := shared_or_singleton (U := U.erase x) hF (sub.trans hs)
    (fun A ha z hz => mem_erase.mpr ⟨fun e => (mem_filter.mp ha).2 (e ▸ hz),
      board A (sub ha) hz⟩)
    (fun A ha => fixed A (sub ha) (mem_filter.mp ha).2) hk hu
  rw [card_erase_of_mem hx,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)] at h
  exact h

theorem endpoint_degrees (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (board : ∀ A ∈ S, A ⊆ U) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hk : 2 ≤ K.card) (hl : 2 ≤ L.card)
    (hku : K ⊆ U.erase x) (hlu : L ⊆ U.erase y)
    (fx : ∀ A ∈ S, x ∉ A → K ⊆ A) (fy : ∀ A ∈ S, y ∉ A → L ⊆ A) :
    S.card + K.card + L.card + 2 ≤ 3 * U.card := by
  let T := S.filter (fun A => x ∈ A ∧ y ∈ A)
  let X := S.filter (fun A => x ∉ A)
  let Y := S.filter (fun A => y ∉ A)
  have ht : T ⊆ S := filter_subset _ _
  have a := jain_pair hF (ht.trans hs) hxy (fun _ ha => (mem_filter.mp ha).2)
    (fun A ha => board A (ht ha))
  have b : X.card + K.card ≤ U.card := missed_vertex hF hs board hx hk hku fx
  have c : Y.card + L.card ≤ U.card := missed_vertex hF hs board hy hl hlu fy
  have sub : S ⊆ T ∪ (X ∪ Y) := by
    intro A ha
    simp only [T,X,Y,mem_union,mem_filter]
    tauto
  have d := card_le_card sub
  have e := card_union_le T (X ∪ Y)
  have f := card_union_le X Y
  have g := hk.trans (card_le_card (hku.trans (erase_subset _ _)))
  omega

#print axioms endpoint_degrees
end Erdos272.Nonstarred.Cutoff820.AllOrders
