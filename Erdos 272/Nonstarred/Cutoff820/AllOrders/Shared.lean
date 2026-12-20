import Nonstarred.Cutoff820.AllOrders.Jain
import Nonstarred.EndpointAnchors.EndpointBounds

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {S : Finset (Finset ℕ)} {K U : Finset ℕ}

theorem common_progression (hk : K.Nonempty)
    (meet : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → NonemptyAP (A ∩ B))
    (fixed : ∀ A ∈ S, K ⊆ A) (hs : 2 ≤ S.card) :
    ∃ P, NonemptyAP P ∧ K ⊆ P ∧ ∀ A ∈ S, P ⊆ A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert A T ha ih =>
    rw [card_insert_of_not_mem ha] at hs
    obtain ⟨B,hb⟩ := card_pos.mp (show 0 < T.card by omega)
    have hA := mem_insert_self A T
    have hT : T ⊆ insert A T := subset_insert _ _
    have hap := meet A hA B (hT hb) (fun e => ha (e ▸ hb))
    have hsub := subset_inter (fixed A hA) (fixed B (hT hb))
    by_cases ht : 2 ≤ T.card
    · obtain ⟨P,hp,hkp,hpt⟩ := ih (fun C hc D hd => meet C (hT hc) D (hT hd))
        (fun C hc => fixed C (hT hc)) ht
      have h := subset_inter hkp hsub
      refine ⟨_,nonemptyAP_inter hp hap (hk.mono h),h,?_⟩
      intro C hc
      rcases mem_insert.mp hc with rfl | hc
      · exact inter_subset_right.trans inter_subset_left
      · exact inter_subset_left.trans (hpt C hc)
    · have he : T = {B} :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by rw [card_singleton]; omega)
          |>.symm
      refine ⟨_,hap,hsub,?_⟩
      rw [he]
      intro C hc
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact inter_subset_left
      · exact inter_subset_right

/-- The exceptional singleton family can fill the board. -/
theorem shared_sites (hk : 2 ≤ K.card)
    (meet : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → NonemptyAP (A ∩ B))
    (board : ∀ A ∈ S, A ⊆ U) (fixed : ∀ A ∈ S, K ⊆ A)
    (crooked : ∀ A ∈ S, ¬ NonemptyAP A) (hs : 2 ≤ S.card) :
    S.card + K.card ≤ U.card := by
  obtain ⟨P,hp,hkp,hps⟩ := common_progression (card_pos.mp (by omega)) meet fixed hs
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have hpu := (hps A ha).trans (board A ha)
  have hle := card_le_card hkp
  have h := jain_board hp (hk.trans hle) meet board hps crooked
  rw [card_sdiff hpu] at h
  omega

#print axioms shared_sites
end Erdos272.Nonstarred.Cutoff820.AllOrders
