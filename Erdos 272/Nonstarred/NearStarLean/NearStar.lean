import Nonstarred.NearStarLean.GlobalReserve
import Nonstarred.NearStarLean.GoodCharges

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem nearStar_of_right_core {n c h z : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hh : h ≤ n) (hn : 10*h ≤ 3*n+2)
    (hG : 3 ≤ (F.filter fun B => c ∉ B).card)
    (hsize : ∀ B ∈ F, c ∉ B → n ≤ B.card+h)
    (hcz : c < z) (hcore : ∀ B ∈ F, c ∉ B → z ∈ B) :
    F.card ≤ n.choose 2+1 := by
  classical
  let G := F.filter fun B => c ∉ B
  let I := intervalAvoiderEndpoints n F c
  have hlarge : ∀ B ∈ G, LargeAvoider n c h B := by
    intro B hB
    obtain ⟨hBF,hBc⟩ := mem_filter.mp hB
    exact ⟨fun x hx => mem_Icc.mpr (hF.1.1.1 B hBF x hx),hBc,hsize B hBF hBc⟩
  have hAP : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → NonemptyAP (A ∩ B) :=
    fun A hA B hB hne => hF.1.1.2 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne
  have hG' : 3 ≤ G.card := hG
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  have hh2 := largeAvoider_deficit_ge_two hc (hlarge A hA) (hlarge B hB) hne
  have hInt : ∀ A ∈ F, c ∉ A → ∀ B ∈ F, c ∉ B → A ≠ B → IsIntervalMember (A ∩ B) :=
    fun A hA hcA B hB hcB hne => largeAvoider_family_inter_is_interval hc hh2 hn hG
      hlarge hAP (mem_filter.mpr ⟨hA,hcA⟩) (mem_filter.mpr ⟨hB,hcB⟩) hne
  obtain ⟨X,hX,hXcard,hXprivate⟩ := crooked_avoider_private_charges hF (by omega) hcore hInt
  have endpoints : ∃ a l r b, c < a ∧ l ≤ r ∧ b ≤ n ∧ I ⊆ intervalBox a l r b ∧
      ∀ x ∈ intervalFringe a l r b, x ∈ omittedPoints n F c ∧
        ∃ B ∈ F, c ∉ B ∧ IsIntervalMember B ∧ x ∈ B := by
    by_cases hI : I.Nonempty
    · obtain ⟨a,l,r,b,hca,hlr,hbn,hbox,_,hfringe⟩ := actual_avoider_box hF hcz hcore hI
      exact ⟨a,l,r,b,hca,hlr,hbn,hbox,hfringe⟩
    · have he : I = ∅ := not_nonempty_iff_eq_empty.mp hI
      have hzn := (hF.1.1.1 _ (mem_filter.mp hA).1 z
        (hcore _ (mem_filter.mp hA).1 (mem_filter.mp hA).2)).2
      exact ⟨z,z,z,z,hcz,le_rfl,hzn,by simp [he],by simp [intervalFringe]⟩
  obtain ⟨a,l,r,b,hca,hlr,hbn,hbox,hfringe⟩ := endpoints
  have hIF : ∀ q ∈ I, Icc q.1 q.2 ∈ F := fun q hq => (mem_filter.mp hq).2.2.1
  have hI' : ∀ q ∈ I, Icc q.1 q.2 ∈ F ∧ c ∉ Icc q.1 q.2 :=
    fun q hq => (mem_filter.mp hq).2.2
  let R := reservedEndpoints a l r b I
  let V := R.image reservePair
  let E := exceptionalOwners F c R
  let P := globalAPCharges n c F
  let K := apSteps n
  let Kpos := K.filter fun d => (apSlots n c F d).card < (apCells n c F d).card
  let J := Kpos.image (goodWindowPair c)
  let overlap : ℕ → ℕ := fun d => (reservedAPSlots n c d F R).card
  obtain ⟨Z,hZR,hZI,hZE⟩ := exceptional_missing_count hF hca hlr hIF
  obtain ⟨Q,hQ,hQE,hQV,hQforbid,hQowner⟩ := ordinary_private_charges hF R
  have hR := reserved_endpoint_pairs (I := I) hca hlr hbn
  change V.card = R.card ∧ V ⊆ (noncentralGround n c).powersetCard 2 at hR
  have hVforbid : ∀ S ∈ V, insert c S ∉ F := by
    intro S hS
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
    exact reserved_triple_forbidden hF hI' hp
  have hpos : ∀ d ∈ Kpos, 0 < d ∧ centeredFive c d ∈ F := by
    intro d hd
    obtain ⟨hdK,hdP⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp hdK).1,positive_line_centeredFive
      (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
      (apSlots_cover n c F d) hdP⟩
  have hJ := positive_window_good_charges hF hcz hG hcore hInt hpos
  change J.card = Kpos.card ∧ J ⊆ (noncentralGround n c).powersetCard 2 ∧
    (∀ S ∈ J, NonemptyAP (insert c S) ∧ insert c S ∉ F) at hJ
  have hQP : Disjoint Q P := by
    rw [disjoint_left]
    intro S hSQ hSP
    obtain ⟨A,_,hnA,ho⟩ := hQowner S hSQ
    obtain ⟨_,_,_,B,hB,hAP,hsub⟩ := globalAPCharge_spec hF hSP
    exact hnA (ho B (mem_filter.mp (mem_filter.mp hB).1).1 hsub ▸ hAP)
  have hPVQ : Disjoint (P ∪ V) Q := by
    rw [disjoint_left]
    intro S hs hq
    rcases mem_union.mp hs with h | h
    · exact disjoint_left.mp hQP hq h
    · exact disjoint_left.mp hQV hq h
  have hJd : Disjoint ((P ∪ V) ∪ Q) J := by
    rw [disjoint_left]
    intro S hs hj
    rcases mem_union.mp hs with h | h
    · rcases mem_union.mp h with hp | hv
      · exact (globalAPCharge_spec hF hp).2.1 ((hJ.2.2 S hj).1)
      · obtain ⟨q,hq,heq⟩ := mem_image.mp hv
        obtain ⟨d,hd,he⟩ := mem_image.mp hj
        have hlow : a ≤ q.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hq).1).1).1
        have hmem : q.1 ∈ S := heq ▸ mem_insert_self _ _
        rw [← he] at hmem
        simp only [goodWindowPair,mem_insert,mem_singleton] at hmem
        omega
    · exact (hQforbid S h).2 ((hJ.2.2 S hj).1)
  let U := ((P ∪ V) ∪ Q) ∪ J
  have hU : U ⊆ (noncentralGround n c).powersetCard 2 :=
    union_subset (union_subset (union_subset (fun _ h => (globalAPCharge_spec hF h).1) hR.2) hQ) hJ.2.1
  have hUforbid : ∀ S ∈ U, insert c S ∉ F := by
    intro S hs
    rcases mem_union.mp hs with h | hj
    · rcases mem_union.mp h with h | hq
      · exact (mem_union.mp h).elim (fun hp => (globalAPCharge_spec hF hp).2.2.1) (hVforbid S)
      · exact (hQforbid S hq).1
    · exact (hJ.2.2 S hj).2
  have hL := line_catalogue_budget (K := K) (apCells n c F) (apSlots n c F) overlap
    (fun _ _ _ hp => (mem_filter.mp hp).2.1)
    (fun d _ => apSlots_cover n c F d) (by
      intro d hd hne
      exact global_line_reserve_capacity hF (mem_Icc.mp hd).1 hca hlr hbn hh hn
        (fun p hp => ⟨(mem_filter.mp hp).2.1,
          hca.trans_le (mem_Icc.mp (mem_product.mp (hbox hp)).1).1,
          hIF p hp, hsize _ (hIF p hp) (hI' p hp).2⟩)
        (card_pos.mp hne))
  have hDP := global_ap_demand (c := c) hF
  have hlargeSplit : (rootedAPs F c).card + (largeNonAPs F c).card = (rootedLarge F c).card :=
    filter_card_add_filter_neg_card_eq_card NonemptyAP
  have hPC := globalAPCharges_card (c := c) hF
  have hO := global_reserved_overlap (c := c) hF R
  have huC : U.card = (P ∪ V).card + Q.card + J.card := by
    dsimp only [U]
    rw [card_union_of_disjoint hJd,card_union_of_disjoint hPVQ]
  have huPV := card_union_add_card_inter P V
  have hCap : (rootedLarge F c).card + R.card ≤ U.card + Z.card := by
    change P.card = ∑ d ∈ K, (apSlots n c F d).card at hPC
    change (P ∩ V).card = ∑ d ∈ K, overlap d at hO
    change (rootedAPs F c).card ≤ ∑ d ∈ K, (apCells n c F d).card at hDP
    have hrC := hR.1
    have hjC := hJ.1
    change Q.card+E.card = (largeNonAPs F c).card at hQE
    change Z.card = E.card at hZE
    change (∑ d ∈ K, (apCells n c F d).card) + (∑ d ∈ K, overlap d) ≤
      (∑ d ∈ K, (apSlots n c F d).card) + Kpos.card at hL
    omega
  exact nearStar_bound_from_reserve_budget hF hc hbox hZR hZI
    (by rw [hXcard]; exact interval_avoider_split hF)
    (fringe_private_budget hlr hX hXprivate hfringe) hU hUforbid hCap

#print axioms nearStar_of_right_core

end Erdos272.Nonstarred
