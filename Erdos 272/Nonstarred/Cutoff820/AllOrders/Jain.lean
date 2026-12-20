import Nonstarred.Cutoff820.AllOrders.Payments

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

variable {U P : Finset ℕ} {S : Finset (Finset ℕ)} {u v m : ℕ}

theorem supported_bound (base : Base P u v m)
    (meet : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → NonemptyAP (A ∩ B))
    (board : ∀ A ∈ S, A ⊆ U) (fixed : ∀ A ∈ S, P ⊆ A)
    (crooked : ∀ A ∈ S, ¬ NonemptyAP A) (hs : ∀ A ∈ S, Supported A u v m) :
    S.card ≤ (U \ P).card := by
  classical
  have data A : ∃ i, A ∈ S → Pays A u v m i ∧ i ∈ supply U u v m := by
    by_cases h : A ∈ S
    · rcases select base (hs A h) (fixed A h) (crooked A h) with ⟨g,p,q,a⟩|⟨d,q,z,a⟩
      · exact ⟨_,fun _ => ⟨.inner a,inr_mem_disjSum.mpr (inner_mem base (board A h) a)⟩⟩
      · exact ⟨_,fun _ => ⟨.outer a,outer_mem base (board A h) a⟩⟩
    · exact ⟨.inl 0,fun ha => (h ha).elim⟩
  choose f hf using data
  refine (card_le_card_of_injOn f (fun A h => (hf A h).2) ?_).trans (supply_budget base)
  intro A ha B hb he
  exact unique_payment base (fixed A ha) (fixed B hb) (meet A ha B hb)
    (hf A ha).1 (hf B hb).1 he

/-- Jain's fixed-progression lemma on an arbitrary retained board.
The board need not be consecutive or contained in any prescribed interval. -/
theorem jain_board (hp : NonemptyAP P) (hl : 2 ≤ P.card)
    (meet : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → NonemptyAP (A ∩ B))
    (board : ∀ A ∈ S, A ⊆ U) (fixed : ∀ A ∈ S, P ⊆ A)
    (crooked : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ (U \ P).card := by
  classical
  obtain ⟨u,v,m,base⟩ := base_of_ap hp hl
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases hs : ∀ A ∈ S, Supported A u v m
    · exact supported_bound base meet board fixed crooked hs
    unfold Supported at hs
    push_neg at hs
    obtain ⟨A,ha,z,hz,hn⟩ := hs
    have hzp : z ∉ P := by
      intro h
      obtain ⟨h1,h2,h3⟩ := (base.mem z).mp h
      apply hn m
      exact ⟨dvd_refl _,h3,fun x hx hy hm =>
        fixed A ha ((base.mem x).mpr ⟨by omega,by omega,hm⟩)⟩
    have hzu := board A ha hz
    have hs : S.erase A ⊆ S := erase_subset _ _
    have hu (B) (hb : B ∈ S.erase A) : B ⊆ U.erase z := by
      intro x hx
      refine mem_erase.mpr ⟨?_,board B (hs hb) hx⟩
      rintro rfl
      obtain ⟨d,ht,_⟩ := common_track base (fixed A ha) (fixed B (hs hb))
        (meet A ha B (hs hb) (mem_erase.mp hb).1.symm) hz hx
      exact hn d ht
    have h := ih (S.erase A) (erase_ssubset ha)
      (fun C hc D hd => meet C (hs hc) D (hs hd)) hu
      (fun C hc => fixed C (hs hc)) (fun C hc => crooked C (hs hc))
    have he : U.erase z \ P = (U \ P).erase z := by
      ext x
      simp only [mem_erase,mem_sdiff,and_assoc]
    rw [card_erase_of_mem ha,he,card_erase_of_mem (mem_sdiff.mpr ⟨hzu,hzp⟩)] at h
    have := card_pos.mpr (show (U \ P).Nonempty from ⟨z,mem_sdiff.mpr ⟨hzu,hzp⟩⟩)
    omega

theorem jain_union (hp : NonemptyAP P) (hl : 2 ≤ P.card)
    (meet : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → NonemptyAP (A ∩ B))
    (fixed : ∀ A ∈ S, P ⊆ A) (crooked : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ (S.biUnion id \ P).card :=
  jain_board hp hl meet (fun A ha _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩) fixed crooked

#print axioms jain_board
#print axioms jain_union
end Erdos272.Nonstarred.Cutoff820.AllOrders
