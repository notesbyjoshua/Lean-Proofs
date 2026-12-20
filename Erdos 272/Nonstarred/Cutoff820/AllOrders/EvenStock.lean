import Nonstarred.Cutoff820.AllOrders.OddContact
import Nonstarred.Cutoff820.AllOrders.FamilyPitch

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset Primitive
open scoped Classical

variable {n c : ℕ} {F : Finset (Finset ℕ)} {W : Finset ℕ}

def evenSites (n c : ℕ) := (noncentralGround n c).filter (fun x => 2 ∣ gapSize c x)

theorem even_supply (hc : c ∈ Icc 1 n) : n-1 ≤ 2*(evenSites n c).card + 2 := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hc
  let L := (evenSites n c).filter (· < c)
  let R := (evenSites n c).filter (c < ·)
  have h₁ : (Icc 1 ((c-1)/2)).card ≤ L.card := by
    apply card_le_card_of_injOn (fun i => c-2*i)
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,
        by unfold gapSize; omega⟩,by omega⟩
    · intro i hi j hj h
      change c-2*i = c-2*j at h
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      omega
  have h₂ : (Icc 1 ((n-c)/2)).card ≤ R.card := by
    apply card_le_card_of_injOn (fun i => c+2*i)
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,
        by unfold gapSize; omega⟩,by omega⟩
    · intro i _ j _ h
      change c+2*i = c+2*j at h
      omega
  have hd : Disjoint L R :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2.asymm (mem_filter.mp h').2
  have h := card_le_card (show L ∪ R ⊆ evenSites n c from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd] at h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h₁ h₂
  omega

theorem even_crossings (hF : Admissible n F) :
    16*((positiveQ n c F).filter (EvenPair c)).card ≤ (n-c)^2 := by
  let V := noncentralGround n c
  let A := (leftSites F V c).filter fun x => c < x ∧ 2 ∣ gapSize c x
  let B := (rightSites F V c).filter fun x => c < x ∧ 2 ∣ gapSize c x
  have hd : Disjoint A B := Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (wings_disjoint hF)
  have hs : A ∪ B ⊆ (evenSites n c).filter (c < ·) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨h,hx,hg⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,hg⟩,hx⟩
    · obtain ⟨h,hx,hg⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,hg⟩,hx⟩
  have ht : (A ∪ B).card ≤ (Icc 1 ((n-c)/2)).card := by
    have info (x) (hx : x ∈ A ∪ B) : c < x ∧ x ≤ n ∧ 2 ∣ x-c := by
      obtain ⟨hx,hl⟩ := mem_filter.mp (hs hx)
      obtain ⟨hx,hg⟩ := mem_filter.mp hx
      have := mem_Icc.mp (mem_erase.mp hx).2
      unfold gapSize at hg
      omega
    apply card_le_card_of_injOn (fun x => (x-c)/2)
    · intro x hx
      have := info x hx
      exact mem_Icc.mpr (by omega)
    · intro x hx y hy he
      change (x-c)/2 = (y-c)/2 at he
      have := info x hx
      have := info y hy
      omega
  rw [card_union_of_disjoint hd,Nat.card_Icc,Nat.add_sub_cancel] at ht
  have sub : (positiveQ n c F).filter (EvenPair c) ⊆
      (A ×ˢ B).image (fun p => ({p.1,p.2} : Finset ℕ)) := by
    intro e he
    obtain ⟨he,hp⟩ := mem_filter.mp he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨x,hx,y,hy,rfl⟩ := enclosure_cross e he
    exact mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,hc x (by simp),hp x (by simp)⟩,
       mem_filter.mpr ⟨hy,hc y (by simp),hp y (by simp)⟩⟩,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_product] at h
  have hsq : 4*(A.card*B.card) ≤ (A.card+B.card)^2 := by
    nlinarith only [sq_nonneg ((A.card : ℤ)-B.card)]
  have h₁ : 2*(A.card+B.card) ≤ n-c := by omega
  nlinarith only [h,hsq,Nat.mul_le_mul h₁ h₁]

private theorem choose2 (a : ℕ) : 2*a.choose 2 + a = a^2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
    nlinarith

theorem even_stock (hn : 820 ≤ n) (hc : c ∈ Icc 1 n) (hF : Admissible n F)
    (hw : W ∈ F) (ho : ∀ t ∈ W, ¬ 2 ∣ gapSize c t) :
    let M := missing (noncentralGround n c) (edges F (noncentralGround n c) c)
    let E := (M \ positiveQ n c F).filter (EvenPair c)
    2*(n-1)^2 ≤ 16*E.card + (n-c)^2 + 16*(n-1) := by
  intro M E
  have sub : (evenSites n c).powersetCard 2 ⊆ E ∪ (positiveQ n c F).filter (EvenPair c) := by
    intro e he
    have hp : EvenPair c e := fun _ h => (mem_filter.mp ((mem_powersetCard.mp he).1 h)).2
    by_cases h : e ∈ positiveQ n c F
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hp⟩)
    have hm : e ∈ M := even_missing hF hw ho (mem_filter.mpr
      ⟨powersetCard_mono (filter_subset _ _) he,hp⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,h⟩,hp⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard] at h
  have h₁ := even_supply hc
  have mul := Nat.mul_le_mul_left (n-1+2*(evenSites n c).card+2-8) h₁
  have e := Nat.sub_add_cancel (by omega : 8 ≤ n-1+2*(evenSites n c).card+2)
  nlinarith only [h,even_crossings (c := c) hF,choose2 (evenSites n c).card,mul,
    congrArg (fun t => t*(n-1)) e,congrArg (fun t => t*(2*(evenSites n c).card+2)) e,
    Nat.zero_le (evenSites n c).card]

#print axioms even_stock
end Erdos272.Nonstarred.Cutoff820.AllOrders
