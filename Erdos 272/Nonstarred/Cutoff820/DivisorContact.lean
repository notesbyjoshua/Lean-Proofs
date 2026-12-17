import Nonstarred.Cutoff820.ContactPacking
import Nonstarred.Cutoff820.FixedGap

namespace Erdos272.Nonstarred.Cutoff820

open Finset

private theorem mem_contactSlots {U B p : Finset ℕ} {c : ℕ} :
    p ∈ contactSlots U c B ↔ p ⊆ U.erase c ∧ p.card = 2 ∧ (p ∩ B).Nonempty := by
  rw [contactSlots,mem_sdiff,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨hp,hcard⟩,hmiss⟩
    refine ⟨hp,hcard,?_⟩
    by_contra hn
    apply hmiss
    refine ⟨fun x hx => mem_sdiff.mpr ⟨hp hx,?_⟩,hcard⟩
    exact fun hB => hn ⟨x,mem_inter.mpr ⟨hx,hB⟩⟩
  · rintro ⟨hp,hcard,x,hx⟩
    exact ⟨⟨hp,hcard⟩,fun h => (mem_sdiff.mp (h.1 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2⟩

private theorem add_contact_site_budget {U B : Finset ℕ} {c b : ℕ}
    (hc : c ∈ U) (hb : b ∈ U) (hne : b ≠ c) :
    U.card - 2 + (contactSlots (U.erase b) c B).card ≤ (contactSlots U c (insert b B)).card := by
  let W := (U.erase c).erase b
  let E := W.image (fun x => ({b,x} : Finset ℕ))
  let H := contactSlots (U.erase b) c B
  have hW : W.card = U.card - 2 := by
    dsimp [W]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hb⟩),card_erase_of_mem hc]
    omega
  have hEcard : E.card = W.card := by
    apply card_image_of_injOn
    intro x hx y _ he
    change ({b,x} : Finset ℕ) = {b,y} at he
    have hm : x ∈ ({b,y} : Finset ℕ) := he ▸ (by simp)
    simpa [(mem_erase.mp hx).1] using hm
  have hE : E ⊆ contactSlots U c (insert b B) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hxne,hxU⟩ := mem_erase.mp hx
    apply mem_contactSlots.mpr
    refine ⟨?_,card_pair hxne.symm,⟨b,by simp⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_erase.mpr ⟨hne,hb⟩
    · exact (mem_singleton.mp hz).symm ▸ hxU
  have hH : H ⊆ contactSlots U c (insert b B) := by
    intro p hp
    obtain ⟨hsub,hcard,x,hx⟩ := mem_contactSlots.mp hp
    refine mem_contactSlots.mpr ⟨?_,hcard,⟨x,mem_inter.mpr
      ⟨(mem_inter.mp hx).1,mem_insert_of_mem (mem_inter.mp hx).2⟩⟩⟩
    intro z hz
    obtain ⟨hn,hzu⟩ := mem_erase.mp (hsub hz)
    exact mem_erase.mpr ⟨hn,erase_subset _ _ hzu⟩
  have hd : Disjoint E H := by
    rw [disjoint_left]
    intro p hp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    have hb' := (mem_contactSlots.mp h).1 (show b ∈ ({b,x} : Finset ℕ) by simp)
    exact not_mem_erase b U ((mem_erase.mp hb').2)
  have h := card_le_card (union_subset hE hH)
  rw [card_union_of_disjoint hd,hEcard,hW] at h
  exact h

theorem contact_count_of_divisor_chain_gaps {n c : ℕ} {F S : Finset (Finset ℕ)} {U B : Finset ℕ}
    (hF : Admissible n F) (hSF : S ⊆ F) (hcU : c ∈ U) (hBU : B ⊆ U) (hBc : c ∉ B)
    (hU : ∀ A ∈ S, A ⊆ U) (hc : ∀ A ∈ S, c ∈ A)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (hgap : ∀ b ∈ B, ∀ d e : ℕ, d ∣ max c b - min c b → e ∣ max c b - min c b →
      d ∣ e ∨ e ∣ d) :
    S.card ≤ (contactSlots U c B).card := by
  classical
  induction B using Finset.induction_on generalizing S U with
  | empty =>
      have hS : S = ∅ := not_nonempty_iff_eq_empty.mp (by
        rintro ⟨A,hA⟩
        simpa using hB A hA)
      simp [hS]
  | @insert b B hb ih =>
      let X := S.filter (fun A => b ∈ A)
      let Y := S.filter (fun A => b ∉ A)
      have hX : X ⊆ S := filter_subset _ _
      have hY : Y ⊆ S := filter_subset _ _
      have hbU := hBU (mem_insert_self b B)
      have hne : b ≠ c := fun he => hBc (he ▸ mem_insert_self b B)
      have hchain := hgap b (mem_insert_self b B)
      have hx : X.card ≤ U.card - 2 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact fixed_pair_divisor_chain_board_bound hF (hX.trans hSF) h
            (by simpa only [min_eq_right h.le,max_eq_left h.le] using hchain) hbU hcU
            (fun A hA => hU A (hX hA))
            (fun A hA => ⟨(mem_filter.mp hA).2,hc A (hX hA)⟩)
            (fun A hA => hNA A (hX hA))
        · exact fixed_pair_divisor_chain_board_bound hF (hX.trans hSF) h
            (by simpa only [min_eq_left h.le,max_eq_right h.le] using hchain) hcU hbU
            (fun A hA => hU A (hX hA))
            (fun A hA => ⟨hc A (hX hA),(mem_filter.mp hA).2⟩)
            (fun A hA => hNA A (hX hA))
      have hy : Y.card ≤ (contactSlots (U.erase b) c B).card := by
        apply ih (hY.trans hSF) (mem_erase.mpr ⟨hne.symm,hcU⟩)
        · intro z hz
          exact mem_erase.mpr ⟨fun h => hb (h ▸ hz),hBU (mem_insert_of_mem hz)⟩
        · exact fun h => hBc (mem_insert_of_mem h)
        · intro A hA z hz
          exact mem_erase.mpr ⟨fun h => (mem_filter.mp hA).2 (h ▸ hz),hU A (hY hA) hz⟩
        · exact fun A hA => hc A (hY hA)
        · intro A hA
          obtain ⟨z,hz⟩ := hB A (hY hA)
          obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
          exact ⟨z,mem_inter.mpr ⟨hzA,(mem_insert.mp hzB).resolve_left
            (fun h => (mem_filter.mp hA).2 (h ▸ hzA))⟩⟩
        · exact fun A hA => hNA A (hY hA)
        · exact fun x hx => hgap x (mem_insert_of_mem hx)
      have hs : X.card + Y.card = S.card := filter_card_add_filter_neg_card_eq_card _
      rw [← hs]
      exact (Nat.add_le_add hx hy).trans (add_contact_site_budget hcU hbU hne)

#print axioms contact_count_of_divisor_chain_gaps

end Erdos272.Nonstarred.Cutoff820
