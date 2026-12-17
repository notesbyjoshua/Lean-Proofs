import Nonstarred.OneSidedAssemblyLean.CenterAnchor

namespace Erdos272.Nonstarred.Cutoff820

open Finset

def contactSlots (U : Finset ℕ) (c : ℕ) (B : Finset ℕ) : Finset (Finset ℕ) :=
  ((U.erase c).powersetCard 2) \ (((U.erase c) \ B).powersetCard 2)

theorem contactSlots_card (U B : Finset ℕ) (c : ℕ) :
    (contactSlots U c B).card + ((U.erase c \ B).card.choose 2) =
      (U.erase c).card.choose 2 := by
  rw [← card_powersetCard, ← card_powersetCard]
  exact card_sdiff_add_card_eq_card (powersetCard_mono sdiff_subset)

def localExceptionSlots (n c t : ℕ) (U : Finset ℕ) : Finset (Finset ℕ) :=
  exceptionSlots n c t ∩ (U.erase c).powersetCard 2

private theorem defect_pair_on_board {A U : Finset ℕ} {c x y : ℕ}
    (hA : A ⊆ U) (hd : RootPairDefect A c x y) :
    ({x,y} : Finset ℕ) ∈ (U.erase c).powersetCard 2 := by
  obtain ⟨hxc,hyc⟩ := root_pair_defect_distinct hd
  have hsub := root_pair_defect_subset hd
  refine mem_powersetCard.mpr ⟨?_,card_pair hd.1.ne⟩
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem_erase.mpr ⟨hxc,hA (hsub (by simp))⟩
  · exact mem_erase.mpr ⟨hyc,hA (hsub (by simp))⟩

private theorem anchor_pair (b x : ℕ) :
    ({min b x,max b x} : Finset ℕ) = {b,x} := by
  rcases le_total b x with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,pair_comm]

private theorem contact_core_of_no_exception {n c b t : ℕ} {A : Finset ℕ}
    (hAG : A ⊆ Icc 1 n) (hNA : ¬ NonemptyAP A) (ht : A.card ≤ t)
    (hcA : c ∈ A) (hbA : b ∈ A) (hbc : b ≠ c) (hno : ¬ OwnsExceptionalPair n c t A) :
    ∃ P ⊆ A, NonemptyAP P ∧
      ∀ x ∈ A \ P, RootPairDefect A c (min b x) (max b x) := by
  have hsize : 3 ≤ A.card := by
    by_contra! hs
    exact hNA (nonemptyAP_of_card_le_two ⟨c,hcA⟩ (by omega))
  obtain ⟨P⟩ := actual_short_anchor_principle n t 0 A c b hAG (hNA)
    ht (by simpa using hsize) hcA hbA hbc hno
  have hcP : c ∈ P.core := by
    by_contra hn
    have hd := P.outside_defect c (mem_sdiff.mpr ⟨hcA,hn⟩)
    obtain ⟨hmin,hmax⟩ := root_pair_defect_distinct hd
    rcases le_total b c with h | h
    · exact hmax (max_eq_right h)
    · exact hmin (min_eq_right h)
  have hlen : 0 < P.len := by
    obtain ⟨i,hi,_⟩ := (P.representation c).mp hcP
    omega
  exact ⟨P.core,P.subset,⟨P.start,P.step,P.len,P.step_pos,hlen,P.representation⟩,P.outside_defect⟩

private noncomputable def ownedSlots (A : Finset ℕ) (c : ℕ)
    (T : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact T.filter (fun p => ∃ x y, RootPairDefect A c x y ∧ p = {x,y})

private theorem ownedSlots_sum_le {n c : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (T : Finset (Finset ℕ)) :
    (∑ A ∈ S, (ownedSlots A c T).card) ≤ T.card := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
  · rintro ⟨A,p⟩ hp
    exact (mem_filter.mp (mem_sigma.mp hp).2).1
  · rintro ⟨A,p⟩ hp ⟨D,q⟩ hq he
    obtain ⟨hA,hp⟩ := mem_sigma.mp hp
    obtain ⟨hD,hq⟩ := mem_sigma.mp hq
    obtain ⟨_,x,y,hxy,hp⟩ := mem_filter.mp hp
    obtain ⟨_,u,v,huv,hq⟩ := mem_filter.mp hq
    change p = q at he
    change p = {x,y} at hp
    change q = {u,v} at hq
    have he' := hp.symm.trans (he.trans hq)
    have hAD : A = D := root_pair_defect_private hF.1.1 (hSF hA) (hSF hD) hxy (by
      rw [he']
      exact root_pair_defect_subset huv)
    subst D
    exact congrArg (fun p : Finset ℕ => (⟨A,p⟩ : Σ _ : Finset ℕ, Finset ℕ)) he

private theorem outside_core_le_owned_hits {A U B P : Finset ℕ} {c b : ℕ}
    (hU : A ⊆ U) (hb : b ∈ B)
    (hdef : ∀ x ∈ A \ P, RootPairDefect A c (min b x) (max b x)) :
    (A \ P).card ≤ (ownedSlots A c (contactSlots U c B)).card := by
  classical
  apply card_le_card_of_injOn (fun x : ℕ => ({b,x} : Finset ℕ))
  · intro x hx
    have hd := hdef x hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,_,_,hd,(anchor_pair b x).symm⟩
    · rw [← anchor_pair]
      exact defect_pair_on_board hU hd
    · intro h
      exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 (by simp))).2 hb
  · intro x hx y _ he
    have hne : x ≠ b := by
      intro h
      have hd := (hdef x hx).1
      simp [h] at hd
    change ({b,x} : Finset ℕ) = {b,y} at he
    have hm : x ∈ ({b,y} : Finset ℕ) := he ▸ (by simp)
    simpa [hne] using hm

theorem arbitrary_board_contact_weight_disjoint {n c t j : ℕ} {F S : Finset (Finset ℕ)}
    {U B : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hc : ∀ A ∈ S, c ∈ A)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) (hBc : c ∉ B)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (w : Finset ℕ → ℕ) (hw : ∀ A ∈ S, w A ≤ j)
    (hdel : ∀ A ∈ S, ∀ P ⊆ A, NonemptyAP P → w A ≤ (A \ P).card) :
    (∑ A ∈ S, w A) ≤
      let H := contactSlots U c B
      let E := localExceptionSlots n c t U
      H.card + (j-1) * (E ∩ H).card + j * (E \ H).card := by
  classical
  let H := contactSlots U c B
  let E := localExceptionSlots n c t U
  let hits A := (ownedSlots A c H).card
  let common A := (ownedSlots A c (E ∩ H)).card
  let extra A := (ownedSlots A c (E \ H)).card
  have hrow A (hA : A ∈ S) : w A ≤ hits A + (j-1) * common A + j * extra A := by
    by_cases he : OwnsExceptionalPair n c t A
    · obtain ⟨x,y,hxy,hs⟩ := he
      have hcG := mem_Icc.mpr (hF.1.1.1 A (hSF hA) c (hc A hA))
      have hep : ({x,y} : Finset ℕ) ∈ E := mem_inter.mpr
        ⟨exceptional_shape_mem_slots hcG hs,defect_pair_on_board (hU A hA) hxy⟩
      by_cases hh : ({x,y} : Finset ℕ) ∈ H
      · have hhit : 1 ≤ hits A := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hh,x,y,hxy,rfl⟩⟩
        have heh : 1 ≤ common A := card_pos.mpr
          ⟨{x,y},mem_filter.mpr ⟨mem_inter.mpr ⟨hep,hh⟩,x,y,hxy,rfl⟩⟩
        have hmul := Nat.mul_le_mul_left (j-1) heh
        rw [Nat.mul_one] at hmul
        have hwA := hw A hA
        omega
      · have hex : 1 ≤ extra A := card_pos.mpr
          ⟨{x,y},mem_filter.mpr ⟨mem_sdiff.mpr ⟨hep,hh⟩,x,y,hxy,rfl⟩⟩
        have hmul := Nat.mul_le_mul_left j hex
        rw [Nat.mul_one] at hmul
        have hwA := hw A hA
        omega
    · obtain ⟨b,hb⟩ := hB A hA
      obtain ⟨hbA,hbB⟩ := mem_inter.mp hb
      have hAG : A ⊆ Icc 1 n := fun z hz => mem_Icc.mpr (hF.1.1.1 A (hSF hA) z hz)
      obtain ⟨P,hPA,hAP,hdef⟩ := contact_core_of_no_exception hAG (hNA A hA) (ht A hA)
        (hc A hA) hbA (fun h => hBc (h ▸ hbB)) he
      have hgood := (hdel A hA P hPA hAP).trans (outside_core_le_owned_hits (hU A hA) hbB hdef)
      exact hgood.trans (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  change (∑ A ∈ S, w A) ≤ H.card + (j-1) * (E ∩ H).card + j * (E \ H).card
  refine (sum_le_sum hrow).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add
    (Nat.add_le_add (ownedSlots_sum_le hF hSF H)
      (Nat.mul_le_mul_left _ (ownedSlots_sum_le hF hSF (E ∩ H))))
    (Nat.mul_le_mul_left _ (ownedSlots_sum_le hF hSF (E \ H)))

theorem arbitrary_board_contact_weight {n c t j : ℕ} {F S : Finset (Finset ℕ)}
    {U B : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hc : ∀ A ∈ S, c ∈ A)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) (hBc : c ∉ B)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    (w : Finset ℕ → ℕ) (hw : ∀ A ∈ S, w A ≤ j)
    (hdel : ∀ A ∈ S, ∀ P ⊆ A, NonemptyAP P → w A ≤ (A \ P).card) :
    (∑ A ∈ S, w A) ≤ (contactSlots U c B).card + j * (localExceptionSlots n c t U).card := by
  let H := contactSlots U c B
  let E := localExceptionSlots n c t U
  have h := arbitrary_board_contact_weight_disjoint hF hSF hU hc hB hBc ht hNA w hw hdel
  change (∑ A ∈ S, w A) ≤ H.card + (j-1) * (E ∩ H).card + j * (E \ H).card at h
  have hsplit : (E ∩ H).card + (E \ H).card = E.card := by
    rw [Nat.add_comm,← card_union_of_disjoint (disjoint_sdiff_inter E H),sdiff_union_inter]
  apply h.trans
  calc
    H.card + (j-1) * (E ∩ H).card + j * (E \ H).card
        ≤ H.card + j * (E ∩ H).card + j * (E \ H).card :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) _
    _ = H.card + j * E.card := by rw [Nat.add_assoc,← Nat.mul_add,hsplit]

theorem arbitrary_board_contact_count {n c t : ℕ} {F S : Finset (Finset ℕ)}
    {U B : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hc : ∀ A ∈ S, c ∈ A)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) (hBc : c ∉ B)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ (contactSlots U c B).card + (localExceptionSlots n c t U).card := by
  have h := arbitrary_board_contact_weight (j := 1) hF hSF hU hc hB hBc ht hNA (fun _ => 1)
    (fun _ _ => le_rfl) (fun A hA P hPA hAP => card_pos.mpr (by
      by_contra hn
      exact hNA A hA ((subset_antisymm
        (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)) hPA).symm ▸ hAP)))
  simpa using h

theorem arbitrary_board_contact_count_disjoint {n c t : ℕ} {F S : Finset (Finset ℕ)}
    {U B : Finset ℕ} (hF : Admissible n F) (hSF : S ⊆ F)
    (hU : ∀ A ∈ S, A ⊆ U) (hc : ∀ A ∈ S, c ∈ A)
    (hB : ∀ A ∈ S, (A ∩ B).Nonempty) (hBc : c ∉ B)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ (contactSlots U c B).card +
      (localExceptionSlots n c t U \ contactSlots U c B).card := by
  have h := arbitrary_board_contact_weight_disjoint (j := 1) hF hSF hU hc hB hBc ht hNA (fun _ => 1)
    (fun _ _ => le_rfl) (fun A hA P hPA hAP => card_pos.mpr (by
      by_contra hn
      exact hNA A hA ((subset_antisymm
        (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)) hPA).symm ▸ hAP)))
  simpa using h

private theorem contact_singleton_card {U : Finset ℕ} {c b : ℕ}
    (hc : c ∈ U) (hb : b ∈ U) (hne : b ≠ c) :
    (contactSlots U c {b}).card = U.card - 2 := by
  let V := U.erase c
  have hbV : b ∈ V := mem_erase.mpr ⟨hne,hb⟩
  have hv : V.card = U.card - 1 := card_erase_of_mem hc
  have hbcard := card_erase_add_one hbV
  have hchoose := Nat.choose_succ_succ (V.erase b).card 1
  rw [Nat.choose_one_right] at hchoose
  change ((V.erase b).card + 1).choose 2 = _ at hchoose
  rw [hbcard] at hchoose
  have hp := contactSlots_card U {b} c
  change (contactSlots U c {b}).card + (V \ {b}).card.choose 2 = V.card.choose 2 at hp
  rw [sdiff_singleton_eq_erase,hchoose] at hp
  calc
    (contactSlots U c {b}).card = (V.erase b).card := Nat.add_right_cancel hp
    _ = U.card - 2 := by omega

theorem arbitrary_board_fixed_pair_with_exceptions {n c b t : ℕ}
    {F S : Finset (Finset ℕ)} {U : Finset ℕ} (hF : Admissible n F)
    (hSF : S ⊆ F) (hne : b ≠ c) (hU : ∀ A ∈ S, A ⊆ U)
    (hc : ∀ A ∈ S, c ∈ A) (hb : ∀ A ∈ S, b ∈ A)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 + (localExceptionSlots n c t U).card := by
  by_cases hS : S.Nonempty
  · obtain ⟨A,hA⟩ := hS
    have hh := arbitrary_board_contact_count hF hSF hU hc
      (B := {b}) (fun D hD => ⟨b,mem_inter.mpr ⟨hb D hD,mem_singleton_self _⟩⟩)
      (by simpa [eq_comm] using hne) ht hNA
    rwa [contact_singleton_card (hU A hA (hc A hA)) (hU A hA (hb A hA)) hne] at hh
  · simp [not_nonempty_iff_eq_empty.mp hS]

theorem arbitrary_board_fixed_pair_with_unhit_exceptions {n c b t : ℕ}
    {F S : Finset (Finset ℕ)} {U : Finset ℕ} (hF : Admissible n F)
    (hSF : S ⊆ F) (hne : b ≠ c) (hU : ∀ A ∈ S, A ⊆ U)
    (hc : ∀ A ∈ S, c ∈ A) (hb : ∀ A ∈ S, b ∈ A)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A) :
    S.card ≤ U.card - 2 + (localExceptionSlots n c t U \ contactSlots U c {b}).card := by
  by_cases hS : S.Nonempty
  · obtain ⟨A,hA⟩ := hS
    have hh := arbitrary_board_contact_count_disjoint hF hSF hU hc
      (B := {b}) (fun D hD => ⟨b,mem_inter.mpr ⟨hb D hD,mem_singleton_self _⟩⟩)
      (by simpa [eq_comm] using hne) ht hNA
    calc
      S.card ≤ (contactSlots U c {b}).card +
          (localExceptionSlots n c t U \ contactSlots U c {b}).card := hh
      _ = _ := congrArg (fun k => k + (localExceptionSlots n c t U \ contactSlots U c {b}).card)
        (contact_singleton_card (hU A hA (hc A hA)) (hU A hA (hb A hA)) hne)
  · simp [not_nonempty_iff_eq_empty.mp hS]

theorem ordered_first_contact_weight {n t j : ℕ} {F S : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : Admissible n F) (hSF : S ⊆ F) (hU : ∀ A ∈ S, A ⊆ U)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    {I : Finset ℕ} (x : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hBF : ∀ i ∈ I, B i ∈ F) (hBx : ∀ i ∈ I, x i ∉ B i)
    (first : Finset ℕ → ℕ) (hfirst : ∀ A ∈ S, first A ∈ I)
    (hx : ∀ A ∈ S, x (first A) ∈ A)
    (hearlier : ∀ A ∈ S, ∀ i ∈ I, i < first A → x i ∉ A)
    (w : Finset ℕ → ℕ) (hw : ∀ A ∈ S, w A ≤ j)
    (hdel : ∀ A ∈ S, ∀ P ⊆ A, NonemptyAP P → w A ≤ (A \ P).card) :
    (∑ A ∈ S, w A) ≤ ∑ i ∈ I,
      let V := U \ ((I.filter (· < i)).image x)
      let H := contactSlots V (x i) (B i)
      let E := localExceptionSlots n (x i) t V
      H.card + (j-1) * (E ∩ H).card + j * (E \ H).card := by
  classical
  rw [← sum_fiberwise_of_maps_to hfirst w]
  apply sum_le_sum
  intro i hi
  dsimp only
  let R := S.filter (fun A => first A = i)
  have hR : R ⊆ S := filter_subset _ _
  have hcenter A (hA : A ∈ R) : x i ∈ A := (mem_filter.mp hA).2 ▸ hx A (hR hA)
  apply arbitrary_board_contact_weight_disjoint hF (hR.trans hSF) _ hcenter
    (fun A hA => admissible_pair_meets hF (hSF (hR hA)) (hBF i hi)) (hBx i hi)
    (fun A hA => ht A (hR hA)) (fun A hA => hNA A (hR hA)) w
    (fun A hA => hw A (hR hA)) (fun A hA => hdel A (hR hA))
  intro A hA p hp
  refine mem_sdiff.mpr ⟨hU A (hR hA) hp,?_⟩
  intro hin
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hin
  obtain ⟨hkI,hki⟩ := mem_filter.mp hk
  exact hearlier A (hR hA) k hkI ((mem_filter.mp hA).2.symm ▸ hki) hp

/-- Minimum number of deletions to a nonempty AP for a nonempty member. -/
noncomputable def apDeletionDistance (A : Finset ℕ) : ℕ := by
  classical
  exact A.card - (A.powerset.filter NonemptyAP).sup Finset.card

theorem apDeletionDistance_le {A P : Finset ℕ} (hP : P ⊆ A) (hAP : NonemptyAP P) :
    apDeletionDistance A ≤ (A \ P).card := by
  classical
  rw [apDeletionDistance,card_sdiff hP]
  exact Nat.sub_le_sub_left (le_sup (mem_filter.mpr ⟨mem_powerset.mpr hP,hAP⟩)) _

theorem apDeletionDistance_pos {A : Finset ℕ} (hne : A.Nonempty) (hNA : ¬ NonemptyAP A) :
    0 < apDeletionDistance A := by
  classical
  have ha := card_pos.mpr hne
  rw [apDeletionDistance]
  apply Nat.sub_pos_of_lt
  by_contra! h
  obtain ⟨P,hP,hcard⟩ := (Finset.le_sup_iff ha).mp h
  obtain ⟨hsub,hAP⟩ := mem_filter.mp hP
  exact hNA ((eq_of_subset_of_card_le (mem_powerset.mp hsub) hcard) ▸ hAP)

theorem ordered_first_contact_capped_deletions {n t j : ℕ}
    {F S : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : Admissible n F) (hSF : S ⊆ F) (hU : ∀ A ∈ S, A ⊆ U)
    (ht : ∀ A ∈ S, A.card ≤ t) (hNA : ∀ A ∈ S, ¬ NonemptyAP A)
    {I : Finset ℕ} (x : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hBF : ∀ i ∈ I, B i ∈ F) (hBx : ∀ i ∈ I, x i ∉ B i)
    (first : Finset ℕ → ℕ) (hfirst : ∀ A ∈ S, first A ∈ I)
    (hx : ∀ A ∈ S, x (first A) ∈ A)
    (hearlier : ∀ A ∈ S, ∀ i ∈ I, i < first A → x i ∉ A) :
    (∑ A ∈ S, min j (apDeletionDistance A)) ≤ ∑ i ∈ I,
      let V := U \ ((I.filter (· < i)).image x)
      let H := contactSlots V (x i) (B i)
      let E := localExceptionSlots n (x i) t V
      H.card + (j-1) * (E ∩ H).card + j * (E \ H).card :=
  ordered_first_contact_weight hF hSF hU ht hNA x B hBF hBx first hfirst hx hearlier
    (fun A => min j (apDeletionDistance A)) (fun _ _ => min_le_left _ _)
    (fun _ _ _ hsub hAP => (min_le_right _ _).trans (apDeletionDistance_le hsub hAP))

theorem fixed_pair_private_third_obstruction :
    let A : Finset ℕ := {1,3,4,5,7}
    (¬ NonemptyAP A) ∧ ¬ hittingDefect A {7} 1 := by
  dsimp only
  constructor
  · intro h
    have hp := tripleHull_subset_of_AP h (x := 1) (y := 3) (z := 4)
      (by decide) (by decide) (by decide)
    have hm : 2 ∈ tripleHull 1 3 4 := by decide
    exact (by decide : 2 ∉ ({1,3,4,5,7} : Finset ℕ)) (hp hm)
  · rintro ⟨x,y,z,hdef,hone,u,hu⟩
    have hx := hdef.1
    have hy := hdef.2.1
    have hxm := hdef.2.2.1
    have hym := hdef.2.2.2.1
    have hzm := hdef.2.2.2.2.1
    have hseven : 7 ∈ ({x,y,z} : Finset ℕ) := (mem_singleton.mp (mem_inter.mp hu).2) ▸ (mem_inter.mp hu).1
    simp only [mem_insert,mem_singleton] at hone hseven hxm hym hzm
    rcases hone with h | h | h <;> rcases hseven with h' | h' | h' <;>
      try omega
    subst x
    subst z
    rcases hym with h | h | h | h | h <;> subst y <;> try omega
    · exact hdef.2.2.2.2.2 (by decide)
    · exact hdef.2.2.2.2.2 (by decide)
    · exact hdef.2.2.2.2.2 (by decide)

#print axioms arbitrary_board_contact_weight
#print axioms arbitrary_board_contact_weight_disjoint
#print axioms arbitrary_board_contact_count_disjoint
#print axioms arbitrary_board_fixed_pair_with_exceptions
#print axioms arbitrary_board_fixed_pair_with_unhit_exceptions
#print axioms ordered_first_contact_weight
#print axioms ordered_first_contact_capped_deletions
#print axioms apDeletionDistance_pos
#print axioms fixed_pair_private_third_obstruction

end Erdos272.Nonstarred.Cutoff820
