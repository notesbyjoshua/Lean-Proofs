import Nonstarred.Cutoff820.AllOrders.Occupation
import Nonstarred.Cutoff820.AllOrders.DoubleStep
import Nonstarred.Cutoff820.AllOrders.FarLines

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

noncomputable def rootIntervals (F : Finset (Finset ℕ)) (c : ℕ) :=
  (ordinaryRows F).filter (fun A => c ∈ A)

variable {n c Z : ℕ} {F : Finset (Finset ℕ)}

set_option maxHeartbeats 1500000 in
/-- Charge every uncovered mixed pair to its absent endpoint slot. The
union of all rooted intervals may be empty, including when Z is positive. -/
theorem mixed_slots (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hp : Pivot F (c+Z)) :
    ∃ m L R : ℕ, m ≤ n-1 ∧ (L+R+Z ≤ m+2 ∨ L*R = 0) ∧
      (rootIntervals F c).card ≤ L*R ∧
      2*(rootedLargeCrooked F c).card + m.choose 2 + (rootIntervals F c).card ≤
        (n-1).choose 2 + 3*(n-1)/4 + L*R := by
  let S := rootIntervals F c
  let U := S.biUnion id
  let V := noncentralGround n c
  let M := missing V (edges F V c)
  let C := coveredPairs n c F
  let K := U.erase c
  let A := U.filter (fun x => x ≤ c)
  let B := U.filter (fun y => c+Z ≤ y)
  let D := A ×ˢ B
  let H := D.filter (fun p => Icc p.1 p.2 ∈ S)
  let J := D \ H
  have spec (T) (ht : T ∈ S) : T ∈ F ∧ c ∈ T ∧ c+Z ∈ T ∧ ∃ a b, T = Icc a b := by
    obtain ⟨ht,hct⟩ := mem_filter.mp ht
    obtain ⟨hf,a,b,rfl⟩ := mem_filter.mp ht
    obtain ⟨i,hi,j,hj,hi',hj'⟩ := hp _ hf
    exact ⟨hf,hct,mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hi',hj'.trans (mem_Icc.mp hj).2⟩,a,b,rfl⟩
  have hu (T) (ht : T ∈ S) : T ⊆ U := fun _ h => mem_biUnion.mpr ⟨T,ht,h⟩
  have hk : K ⊆ V := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨T,ht,hxt⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨hne,mem_Icc.mpr (hF.1.1.1 T (spec T ht).1 x hxt)⟩
  have hV : V.card = n-1 := by
    unfold V noncentralGround
    rw [card_erase_of_mem hc,Nat.card_Icc,Nat.add_sub_cancel]
  have hJ : S.card + J.card ≤ A.card * B.card := by
    have hs : S ⊆ H.image (fun p => Icc p.1 p.2) := by
      intro T ht
      obtain ⟨_,hl,hr,x,y,rfl⟩ := spec T ht
      obtain ⟨hx,hy⟩ := mem_Icc.mp hl
      have hxy := hx.trans hy
      have h₁ : x ∈ A := mem_filter.mpr ⟨hu _ ht (mem_Icc.mpr ⟨le_rfl,hxy⟩),hx⟩
      have h₂ : y ∈ B := mem_filter.mpr ⟨hu _ ht (mem_Icc.mpr ⟨hxy,le_rfl⟩),(mem_Icc.mp hr).2⟩
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,ht⟩,rfl⟩
    have he : J.card + H.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have := (card_le_card hs).trans card_image_le
    rw [show D.card = A.card * B.card from card_product _ _] at he
    omega
  have hlen : A.card + B.card + Z ≤ K.card+2 ∨ A.card * B.card = 0 := by
    rcases S.eq_empty_or_nonempty with h|⟨T,ht⟩
    · right
      simp [A,U,h]
    left
    obtain ⟨_,hl,hr,x,y,rfl⟩ := spec T ht
    have h₀ : c ∈ U := hu _ ht hl
    have h₁ := (mem_Icc.mp hl).1
    have h₂ := (mem_Icc.mp hr).2
    have hK : K.card = U.card-1 := card_erase_of_mem h₀
    by_cases hZ : Z = 0
    · have hi : A ∩ B ⊆ {c} := by
        intro t ht
        obtain ⟨ha,hb⟩ := mem_inter.mp ht
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        exact mem_singleton.mpr (by omega)
      have hj := card_le_card hi
      rw [card_singleton] at hj
      have := card_le_card (show A ∪ B ⊆ U from union_subset (filter_subset _ _) (filter_subset _ _))
      have := card_union_add_card_inter A B
      omega
    let W := Ico (c+1) (c+Z)
    have hw : W ⊆ U := by
      intro t h
      obtain ⟨ha,hb⟩ := mem_Ico.mp h
      exact hu _ ht (mem_Icc.mpr ⟨by omega,by omega⟩)
    have he : Disjoint A B := by
      apply disjoint_left.mpr
      intro t ha hb
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    have he' : Disjoint (A ∪ B) W := by
      apply disjoint_left.mpr
      intro t h h'
      obtain ⟨ha,hb⟩ := mem_Ico.mp h'
      rcases mem_union.mp h with h|h <;> have := (mem_filter.mp h).2 <;> omega
    have hh := card_le_card (show A ∪ B ∪ W ⊆ U from
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) hw)
    rw [card_union_of_disjoint he',card_union_of_disjoint he,show W.card = c+Z-(c+1) from Nat.card_Ico _ _] at hh
    omega
  have hcover : K.powersetCard 2 ⊆ edges F V c ∪ C ∪ J.image (fun p => ({p.1,p.2} : Finset ℕ)) := by
    intro e he
    by_cases h : e ∈ edges F V c
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases g : e ∈ C
    · exact mem_union_left _ (mem_union_right _ g)
    have hm : e ∈ M := mem_sdiff.mpr ⟨powersetCard_mono hk he,h⟩
    have hbad (T) (ht : T ∈ S) (hs : e ⊆ T) : False :=
      g (mem_filter.mpr ⟨hm,T,(spec T ht).1,interval_ap hF (mem_filter.mp ht).1,
        insert_subset (spec T ht).2.1 hs⟩)
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    obtain ⟨x,y,hxy,rfl⟩ := sorted_pair hcard
    have hx := (mem_erase.mp (hsub (show x ∈ ({x,y} : Finset ℕ) by simp))).2
    have hy := (mem_erase.mp (hsub (show y ∈ ({x,y} : Finset ℕ) by simp))).2
    have h₁ : x ≤ c := by
      by_contra! ht
      obtain ⟨T,hT,hy'⟩ := mem_biUnion.mp hy
      obtain ⟨_,hl,_,a,b,rfl⟩ := spec T hT
      change y ∈ Icc a b at hy'
      have := (mem_Icc.mp hl).1
      have := (mem_Icc.mp hy').2
      exact hbad _ hT (insert_subset (mem_Icc.mpr ⟨by omega,by omega⟩) (singleton_subset_iff.mpr hy'))
    have h₂ : c+Z ≤ y := by
      by_contra! ht
      obtain ⟨T,hT,hx'⟩ := mem_biUnion.mp hx
      obtain ⟨_,_,hr,a,b,rfl⟩ := spec T hT
      change x ∈ Icc a b at hx'
      have := (mem_Icc.mp hr).2
      have := (mem_Icc.mp hx').1
      exact hbad _ hT (insert_subset hx' (singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega,by omega⟩)))
    refine mem_union_right _ (mem_image.mpr ⟨(x,y),mem_sdiff.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,h₁⟩,mem_filter.mpr ⟨hy,h₂⟩⟩,?_⟩,rfl⟩)
    intro hg
    exact hbad _ (mem_filter.mp hg).2 (insert_subset (mem_Icc.mpr ⟨le_rfl,hxy.le⟩)
      (singleton_subset_iff.mpr (mem_Icc.mpr ⟨hxy.le,le_rfl⟩)))
  have hcount := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  rw [card_powersetCard] at hcount
  have hm : M.card + (edges F V c).card = (n-1).choose 2 := by
    unfold M missing
    rw [card_sdiff_add_card_eq_card (show edges F V c ⊆ V.powersetCard 2 from filter_subset _ _),
      card_powersetCard,hV]
  have hd := sharp_deficiency_budget hF hc (C := rootedLargeCrooked F c) (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.2) (fun _ h => (mem_filter.mp h).2.1)
  change 2*(rootedLargeCrooked F c).card + C.card ≤ M.card + 3*(n-1)/4 at hd
  refine ⟨K.card,A.card,B.card,(card_le_card hk).trans_eq hV,hlen,?_,?_⟩
  · exact Nat.le_of_add_right_le hJ
  · change 2*(rootedLargeCrooked F c).card + K.card.choose 2 + S.card ≤ _
    omega

#print axioms mixed_slots
end Erdos272.Nonstarred.Cutoff820.AllOrders
