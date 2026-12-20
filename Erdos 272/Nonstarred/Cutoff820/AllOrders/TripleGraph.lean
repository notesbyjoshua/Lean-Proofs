import Nonstarred.Cutoff820.AllOrders.HighEdge
import Nonstarred.Cutoff820.AllOrders.Degrees

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {n c : ℕ} {F S E : Finset (Finset ℕ)} {U : Finset ℕ}

private theorem neighbours (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (ha : ∀ A ∈ S, c ∉ A) (hu : ∀ e ∈ E, e ⊆ U) (he : ∀ e ∈ E, e.card = 2)
    (ht : ∀ e ∈ E, insert c e ∈ F) (x : ℕ) :
    ∃ K ⊆ U.erase x, deg E x ≤ K.card ∧ ∀ A ∈ S, x ∉ A → K ⊆ A := by
  classical
  let K := (U.erase x).filter (fun z => ({x,z} : Finset ℕ) ∈ E)
  refine ⟨K,filter_subset _ _,?_,?_⟩
  · suffices E.filter (fun e => x ∈ e) ⊆ K.image (fun z => ({x,z} : Finset ℕ)) from
      (card_le_card this).trans card_image_le
    intro e h
    obtain ⟨h',hx⟩ := mem_filter.mp h
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (he e h')
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr
        ⟨hab.symm,hu _ h' (by simp)⟩,h'⟩,rfl⟩
    · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_erase.mpr
        ⟨hab,hu _ h' (by simp)⟩,by rwa [pair_comm]⟩,pair_comm _ _⟩
  · intro A h hx z hz
    have hf : S ⊆ F := hs.trans (filter_subset _ _)
    obtain ⟨u,hh⟩ := admissible_members_meet hF (hf h) (ht {x,z} (mem_filter.mp hz).2)
    simp only [mem_inter,mem_insert,mem_singleton] at hh
    rcases hh with ⟨h',rfl|rfl|rfl⟩
    · exact (ha A h h').elim
    · exact (hx h').elim
    · exact h'

/-- The large-omitter degree estimate, with denominators cleared. -/
theorem triple_graph (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (ha : ∀ A ∈ S, c ∉ A) (board : ∀ A ∈ S, A ⊆ U)
    (hu : ∀ e ∈ E, e ⊆ U) (he : ∀ e ∈ E, e.card = 2)
    (ht : ∀ e ∈ E, insert c e ∈ F) (hn : 0 < U.card) (hd : U.card ≤ E.card) :
    U.card * (S.card + 2) + 4 * E.card ≤ 3 * U.card ^ 2 := by
  obtain ⟨e,h,hh,hb⟩ := high_edge hu he hn hd
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (he e h)
  have hx : x ∈ ({x,y} : Finset ℕ) := by simp
  have hy : y ∈ ({x,y} : Finset ℕ) := by simp
  obtain ⟨K,hk,hk',fx⟩ := neighbours hF hs ha hu he ht x
  obtain ⟨L,hl,hl',fy⟩ := neighbours hF hs ha hu he ht y
  have a := endpoint_degrees hF hs board (hu _ h hx) (hu _ h hy) hxy
    ((hh x hx).trans hk') ((hh y hy).trans hl') hk hl fx fy
  rw [sum_insert (by simp [hxy]),sum_singleton] at hb
  have b := Nat.mul_le_mul_left U.card
    (show S.card + 2 + (deg E x + deg E y) ≤ 3 * U.card by omega)
  rw [Nat.mul_add,show U.card * (3*U.card) = 3*U.card^2 by ring] at b
  exact (Nat.add_le_add_left hb _).trans b

#print axioms triple_graph

/-- Pair labels P and missing triple edges m. No divisibility assumptions on N. -/
theorem pair_omitter_budget {P : Finset ℕ} {m : ℕ}
    (hF : Admissible n F) (hs : S ⊆ crookedMembers F)
    (ha : ∀ A ∈ S, c ∉ A) (board : ∀ A ∈ S, A ⊆ U)
    (hu : ∀ e ∈ E, e ⊆ U) (he : ∀ e ∈ E, e.card = 2)
    (ht : ∀ e ∈ E, insert c e ∈ F) (hn : 0 < U.card)
    (hp : P ⊆ U) (hpairs : ∀ x ∈ P, ({c,x} : Finset ℕ) ∈ F)
    (hd : U.card < P.card + E.card) (hm : 2*(m+E.card) + U.card = U.card^2) :
    U.card * (P.card + S.card) ≤ U.card * (U.card+1) + 4*m := by
  classical
  by_cases h : 2 ≤ P.card
  · have hf : S ⊆ F := hs.trans (filter_subset _ _)
    have fixed (A) (hA : A ∈ S) : P ⊆ A := by
      intro x hx
      obtain ⟨z,hz⟩ := admissible_members_meet hF (hf hA) (hpairs x hx)
      simp only [mem_inter,mem_insert,mem_singleton] at hz
      rcases hz with ⟨h',rfl|rfl⟩
      · exact (ha A hA h').elim
      · exact h'
    have b := shared_or_singleton hF hs board fixed h hp
    rw [Nat.add_comm P.card]
    exact (Nat.mul_le_mul_left _ b).trans (Nat.le_add_right _ _)
  · have a := triple_graph hF hs ha board hu he ht hn (by omega)
    have b := Nat.mul_le_mul_left U.card (show P.card ≤ 1 by omega)
    nlinarith

#print axioms pair_omitter_budget
end Erdos272.Nonstarred.Cutoff820.AllOrders
