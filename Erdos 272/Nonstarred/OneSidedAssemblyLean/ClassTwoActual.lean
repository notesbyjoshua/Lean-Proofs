import Nonstarred.OneSidedAllocationLean.ClassTwoGrouping
import Nonstarred.OneSidedAllocationLean.DeepGapMarks

namespace Erdos272.Nonstarred

open Finset

private def ends (V : Finset (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (V.filter fun p => p.1 = i).image Prod.snd

private theorem mem_ends {V : Finset (ℕ × ℕ)} {i p : ℕ} :
    p ∈ ends V i ↔ (i,p) ∈ V := by
  simp only [ends, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨h,ha⟩,hb⟩
    dsimp at ha hb
    subst a
    subst b
    exact h
  · intro h
    exact ⟨(i,p),⟨h,rfl⟩,rfl⟩

private theorem sum_end_cards {V : Finset (ℕ × ℕ)} {G : Finset ℕ}
    (hG : ∀ p ∈ V, p.1 ∈ G) : (∑ i ∈ G, (ends V i).card) = V.card := by
  rw [card_eq_sum_card_fiberwise hG]
  apply sum_congr rfl
  intro i _
  apply card_image_of_injOn
  intro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
  have ha := (mem_filter.mp hab).2
  have ha' := (mem_filter.mp hab').2
  exact Prod.ext (ha.trans ha'.symm) he

theorem actual_class_two_grouping {n c L R : ℕ} {F : Finset (Finset ℕ)}
    {V W : Finset (ℕ × ℕ)} (owner : ℕ × ℕ → Finset ℕ)
    (hn : R ≤ n) (hc : c ≤ L) (hLR : L ≤ R) (hF : Admissible n F)
    (hV : V ⊆ Ioc c L ×ˢ Ioc R n) (hW : W ⊆ Ioc c L ×ˢ Ioc R n)
    (hI : ∀ p ∈ V, Icc p.1 p.2 ∈ F)
    (hWowner : ∀ p ∈ W, owner p ∈ F ∧ c ∈ owner p ∧ p.1 ∈ owner p ∧
      ((owner p ∩ Icc p.1 p.2 = {p.1,p.2}) ∨ ¬ NonemptyAP (owner p ∩ Icc p.1 p.2))) :
    V.card+W.card ≤ (L-c)*(n-R)+4*n := by
  classical
  let G := Ioc c L
  let J := Ioc R n
  let K := V.image Prod.fst
  let A := fun i => (ends W i).filter fun p => owner (i,p) ∩ Icc i p = {i,p}
  let I := ends V
  let D := fun i => (ends W i).filter fun p => owner (i,p) ∩ Icc i p ≠ {i,p}
  let f := fun i => (A i).card+(I i).card+(D i).card
  have hK : K ⊆ G := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (hV hp)).1
  have hIne (i : ℕ) (hi : i ∈ K) : (I i).Nonempty := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hi
    exact ⟨p.2,mem_ends.mpr (by cases p; simpa [← he] using hp)⟩
  have hE (i : ℕ) : ends W i ⊆ J := fun p hp => (mem_product.mp (hW (mem_ends.mp hp))).2
  have hI' (i : ℕ) : I i ⊆ J := fun p hp => (mem_product.mp (hV (mem_ends.mp hp))).2
  have hpart (i : ℕ) : (A i).card+(D i).card = (ends W i).card :=
    filter_card_add_filter_neg_card_eq_card _
  have hzero {i : ℕ} (hi : i ∉ K) : (I i).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    exact hi (mem_image.mpr ⟨(i,p),mem_ends.mp hp,rfl⟩)
  have htot : (∑ i ∈ G, f i) = V.card+W.card := by
    have hf (i : ℕ) : f i = (I i).card+(ends W i).card := by
      change (A i).card+(I i).card+(D i).card = _
      rw [← hpart i]
      ac_rfl
    rw [sum_congr rfl (fun i _ => hf i),sum_add_distrib,
      sum_end_cards (fun p hp => (mem_product.mp (hV hp)).1),
      sum_end_cards (fun p hp => (mem_product.mp (hW hp)).1)]
  have hfree : (∑ i ∈ G \ K, f i) ≤ (L-c-K.card)*(n-R) := by
    have hs : (∑ i ∈ G \ K, f i) ≤ ∑ _ ∈ G \ K, (n-R) := by
      apply sum_le_sum
      intro i hi
      have h := card_le_card (hE i)
      rw [Nat.card_Ioc] at h
      change (A i).card+(I i).card+(D i).card ≤ n-R
      have hz := hzero (mem_sdiff.mp hi).2
      have hp := hpart i
      omega
    have he := card_sdiff_add_card_eq_card hK
    change (G \ K).card+K.card = G.card at he
    have hG : G.card = L-c := Nat.card_Ioc c L
    have hdf : (G \ K).card = L-c-K.card := by omega
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,hdf] using hs
  rw [← htot,← sum_sdiff hK]
  by_cases hK0 : K.Nonempty
  · let m := K.card-1
    let start := orderedPoint K
    have hm : m+1 = K.card := by have := card_pos.mpr hK0; dsimp [m]; omega
    have hseq : ∀ j < m+1, start j ∈ K := fun j hj => ordered_point_mem (hm ▸ hj)
    have hcover : (range (m+1)).image start = K := by
      ext i
      constructor
      · rintro hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact hseq j (mem_range.mp hj)
      · intro hi
        have hh : i ∈ Set.range (K.orderEmbOfFin rfl) := by
          rw [K.range_orderEmbOfFin rfl]
          exact hi
        obtain ⟨j,rfl⟩ := hh
        exact mem_image.mpr ⟨j.val,mem_range.mpr (hm.symm ▸ j.isLt),
          by simp only [start,orderedPoint,dif_pos j.isLt]⟩
    have hinj : Set.InjOn start (↑(range (m+1)) : Set ℕ) := by
      intro a ha b hb he
      have h₁ : a < K.card := hm ▸ mem_range.mp ha
      have h₂ : b < K.card := hm ▸ mem_range.mp hb
      rcases lt_trichotomy a b with h | h | h
      · exact ((ordered_point_strict (A := K) h h₂).ne he).elim
      · exact h
      · exact ((ordered_point_strict (A := K) h h₁).ne he.symm).elim
    have hgroup (j : ℕ) (hj : j ∈ range m) :
        (A (start j)).card+(I (start (j+1))).card+(D (start (j+1))).card ≤ n-R+1 := by
      let i := start j
      let u := start (j+1)
      have hji := mem_range.mp hj
      have hui : i < u := ordered_point_strict (by omega) (show j+1 < K.card by omega)
      have hu : u ∈ K := hseq _ (by omega)
      have hic : c < i := (mem_Ioc.mp (hK (hseq _ (by omega)))).1
      have huc : c < u := (mem_Ioc.mp (hK hu)).1
      have huL := (mem_Ioc.mp (hK hu)).2
      have hin := hIne u hu
      let l := (I u).min' hin
      have hl : l ∈ I u := min'_mem _ _
      have hRl := (mem_Ioc.mp (hI' u hl)).1
      let p := (D u).min.getD (n+1)
      have hclass (w : ℕ) (hw : w ∈ D u) : ∀ v ∈ I u, v < w := by
        intro v hv
        obtain ⟨hw',hnone⟩ := mem_filter.mp hw
        have ho := hWowner _ (mem_ends.mp hw')
        have hNA := ho.2.2.2.resolve_left hnone
        have hvF := hI _ (mem_ends.mp hv)
        have huw : u ≤ w := by have := (mem_Ioc.mp (hE u hw')).1; omega
        have hne : owner (u,w) ≠ Icc u v := by
          intro he
          have := (mem_Icc.mp (he ▸ ho.2.1)).1
          omega
        exact class_two_non_ap_end_bound hF ho.1 hvF huw ho.2.2.1 hne hNA
      have hpSpec (hp : (D u).Nonempty) : p = (D u).min' hp := by
        simp only [p,← coe_min' hp]
        rfl
      have hpEmpty (hp : ¬ (D u).Nonempty) : p = n+1 := by
        dsimp only [p]
        rw [not_nonempty_iff_eq_empty.mp hp]
        rfl
      have hpI : ∀ v ∈ I u, v < p := by
        intro v hv
        by_cases hp : (D u).Nonempty
        · rw [hpSpec hp]; exact hclass _ (min'_mem _ _) v hv
        · rw [hpEmpty hp]; have := (mem_Ioc.mp (hI' u hv)).2; omega
      have hpN : p ≤ n+1 := by
        by_cases hp : (D u).Nonempty
        · rw [hpSpec hp]
          have hs := (mem_filter.mp (min'_mem (D u) hp)).1
          have := (mem_Ioc.mp (hE u hs)).2
          omega
        · rw [hpEmpty hp]
      apply class_two_three_lists hRl (hpI l hl).le hpN
      · intro w hw
        obtain ⟨hw',hpair⟩ := mem_filter.mp hw
        have hwJ := (mem_Ioc.mp (hE i hw')).1
        have ho := hWowner _ (mem_ends.mp hw')
        exact mem_Ioc.mpr ⟨hwJ,class_two_pair_only_end_bound hF ho.1 (hI _ (mem_ends.mp hl))
          hui (by omega) ho.2.2.1 hpair⟩
      · exact fun w hw => mem_Ico.mpr ⟨min'_le _ _ hw,hpI w hw⟩
      · intro w hw
        have hinD : (D u).Nonempty := ⟨w,hw⟩
        exact mem_Icc.mpr ⟨by rw [hpSpec hinD]; exact min'_le _ _ hw,
          (mem_Ioc.mp (hE u (mem_filter.mp hw).1)).2⟩
    have hbound (i : ℕ) : (A i).card ≤ n ∧ (I i).card ≤ n ∧ (D i).card ≤ n := by
      have hE' := card_le_card (hE i)
      have hI'' := card_le_card (hI' i)
      rw [Nat.card_Ioc] at hE' hI''
      have hp := hpart i
      omega
    have hmG : m+1 ≤ L-c := by
      rw [hm,← Nat.card_Ioc]; exact card_le_card hK
    have hfree' : (∑ i ∈ G \ K, f i) ≤ (L-c-(m+1))*(n-R) := by simpa only [hm] using hfree
    have h := class_two_grouped_list_budget
      (fun j => (A (start j)).card) (fun j => (I (start j)).card) (fun j => (D (start j)).card)
      hmG (show L-c ≤ n by omega) hgroup (hbound (start m)).1
      (hbound (start 0)).2.1 (hbound (start 0)).2.2 hfree'
    rw [← hcover,sum_image hinj]
    simpa only [hcover,f] using h
  · have he := not_nonempty_iff_eq_empty.mp hK0
    simp only [he,card_empty,Nat.sub_zero] at hfree
    rw [he,sum_empty,add_zero]
    exact hfree.trans (Nat.le_add_right _ _)

#print axioms actual_class_two_grouping

end Erdos272.Nonstarred
