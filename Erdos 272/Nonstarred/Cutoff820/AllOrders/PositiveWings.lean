import Nonstarred.Cutoff820.AllOrders.FamilyPitch
import Nonstarred.Cutoff820.AllOrders.Geometry

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical
variable {n c Z : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}

private theorem two_choose (a : ℕ) : 2*a.choose 2 + a = a^2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

theorem omitted_square (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hw : W ∈ F) (ho : c ∉ W) :
    let V := noncentralGround n c
    (n-1-W.card)^2 ≤ 2*(missing V (edges F V c)).card + (n-1) := by
  intro V
  have hv : V.card = n-1 := by
    unfold V noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  have hsub : (V \ W).powersetCard 2 ⊆ missing V (edges F V c) := by
    intro e he
    refine mem_sdiff.mpr ⟨powersetCard_mono sdiff_subset he,fun h => ?_⟩
    obtain ⟨x,hmeet⟩ := admissible_members_meet hF hw (mem_filter.mp h).2
    obtain ⟨hx,h'⟩ := mem_inter.mp hmeet
    rcases mem_insert.mp h' with rfl | h'
    · exact ho hx
    · exact (mem_sdiff.mp ((mem_powersetCard.mp he).1 h')).2 hx
  have h := card_le_card hsub
  rw [card_powersetCard] at h
  have hl := le_card_sdiff W V
  have hu := card_le_card (show V \ W ⊆ V from sdiff_subset)
  have hs : n-1-W.card ≤ (V \ W).card := by omega
  have hm := Nat.pow_le_pow_left hs 2
  have := two_choose (V \ W).card
  omega

private theorem optimize_wings (S L a b D : ℕ)
    (hs : S^2 ≤ D + 2*(a*b)) (ht : (L+(a+b))^2 ≤ D + 2*(a*b)) :
    2*S^2 ≤ 2*D + (S-L)^2 := by
  have hsq : 4*(a*b) ≤ (a+b)^2 := by nlinarith only [sq_nonneg ((a : ℤ)-b)]
  rcases le_total (a+b) (S-L) with h|h
  · linarith only [hs,hsq,Nat.pow_le_pow_left h 2]
  · have hh : S ≤ L+(S-L) := by omega
    nlinarith only [ht,hsq,Nat.pow_le_pow_left hh 2,Nat.pow_le_pow_left h 2,
      Nat.mul_le_mul_left L h]

private theorem positive_interval (hp : Pivot F (c+Z)) {x y : ℕ}
    (h : ordinaryOff F c x y) : c < x := by
  obtain ⟨_,_,v,hv,_,hl⟩ := hp _ h.1
  have := mem_Icc.mp hv
  have hn := h.2
  rw [mem_Icc] at hn
  omega

set_option maxHeartbeats 1000000 in
theorem positive_wings (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hp : Pivot F (c+Z))
    (hw : W ∈ F) (ho : c ∉ W) :
    let V := noncentralGround n c
    let M := missing V (edges F V c) \ positiveQ n c F
    2*(n-1-W.card)^2 ≤ 4*M.card + 2*(n-1) + (n-1-W.card-(c-1))^2 := by
  intro V M
  let Q := positiveQ n c F
  let L := leftSites F V c
  let R := rightSites F V c
  let A := L.filter (c < ·)
  let Y := L ∪ R
  let P := (A ×ˢ R).image (fun p => ({p.1,p.2} : Finset ℕ))
  have hv : V.card = n-1 := by
    unfold V noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  have hq : Q ⊆ enclosures F V c := filter_subset _ _
  have hm : M.card + Q.card = (missing V (edges F V c)).card :=
    card_sdiff_add_card_eq_card (hq.trans (enclosure_missing hF))
  have hs := omitted_square hF hc hw ho
  change _ ≤ 2*(missing V (edges F V c)).card + (n-1) at hs
  by_cases hem : Q.Nonempty
  case neg =>
    have : Q.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hem)
    omega
  have hQP : Q ⊆ P := by
    intro e he
    have hpos := (mem_filter.mp he).2
    obtain ⟨x,hx,y,hy,rfl⟩ := enclosure_cross e (hq he)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,hpos x (by simp)⟩,hy⟩,rfl⟩
  have hP : P.card ≤ A.card*R.card := card_image_le.trans_eq (card_product _ _)
  have hY : Y ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
  have hlen : c-1+(A.card+R.card) ≤ Y.card := by
    obtain ⟨e,he⟩ := hem
    obtain ⟨_,_,_,a,b,_,hi,_,_⟩ := mem_filter.mp (hq he)
    have hx := positive_interval hp hi
    have sub : Icc 1 (c-1) ∪ A ⊆ L := by
      intro x h
      rcases mem_union.mp h with h|h
      · have := mem_Icc.mp h
        have := mem_Icc.mp hc
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,
          a,b,hi,by omega⟩
      · exact (mem_filter.mp h).1
    have dis : Disjoint (Icc 1 (c-1)) A := by
      apply disjoint_left.mpr
      intro x h h'
      have := mem_Icc.mp h
      have := (mem_filter.mp h').2
      omega
    have h := card_le_card sub
    rw [card_union_of_disjoint dis,Nat.card_Icc,Nat.add_sub_cancel] at h
    unfold Y
    rw [card_union_of_disjoint (show Disjoint L R from wings_disjoint hF)]
    omega
  have hcover : Y.powersetCard 2 ⊆ M ∪ P := by
    intro e he
    have hev := powersetCard_mono hY he
    by_cases h : e ∈ Q
    · exact mem_union_right _ (hQP h)
    by_cases hedge : e ∈ edges F V c
    case neg => exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hev,hedge⟩,h⟩)
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    have hr : (e ∩ R).Nonempty := by
      by_contra hn
      have hl : e ⊆ L := fun x hx => (mem_union.mp (hsub hx)).resolve_right
        (fun hh => hn ⟨x,mem_inter.mpr ⟨hx,hh⟩⟩)
      exact (mem_sdiff.mp (left_missing hF (mem_powersetCard.mpr ⟨hl,hcard⟩))).2 hedge
    let y := (e ∩ R).min' hr
    obtain ⟨hy,hy'⟩ := mem_inter.mp (min'_mem (e ∩ R) hr)
    obtain ⟨_,a,b,hi,hby⟩ := mem_filter.mp hy'
    obtain ⟨x,hx⟩ := admissible_members_meet hF hi.1 (mem_filter.mp hedge).2
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    have hxe := (mem_insert.mp hx').resolve_left (fun h => hi.2 (h ▸ hx))
    have hxy : x < y := (mem_Icc.mp hx).2.trans_lt hby
    have hxl : x ∈ L := (mem_union.mp (hsub hxe)).resolve_right (fun hxr =>
      not_le_of_gt hxy (min'_le _ x (mem_inter.mpr ⟨hxe,hxr⟩)))
    have eq : ({x,y} : Finset ℕ) = e := by
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨hxe,hy⟩
      · rw [hcard,card_pair hxy.ne]
    exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨mem_filter.mpr ⟨hxl,(positive_interval hp hi).trans_le (mem_Icc.mp hx).1⟩,hy'⟩,eq⟩)
  have hb := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_powersetCard] at hb
  have h₁ := card_le_card hQP
  have h₂ := card_le_card hY
  have h₃ := Nat.pow_le_pow_left hlen 2
  have h₄ := two_choose Y.card
  have h₅ := optimize_wings (n-1-W.card) (c-1) A.card R.card (2*M.card+(n-1))
    (by omega) (by omega)
  omega

#print axioms positive_wings
end Erdos272.Nonstarred.Cutoff820.AllOrders
