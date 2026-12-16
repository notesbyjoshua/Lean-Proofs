import Nonstarred.NearStarLean.PrimitiveSupply
import Nonstarred.TotientTail
import Nonstarred.Counting
import Nonstarred.SharperCapacity
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset

def PositiveSlots (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 m ×ˢ Icc 1 m).filter fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2).erase (1,2)

theorem positiveSlots_card {m : ℕ} (hm : 2 ≤ m) :
    (PositiveSlots m).card + 2 = totientSum m := by
  let C := (Icc 1 m ×ˢ Icc 1 m).filter fun p => Nat.Coprime p.1 p.2
  let U := C.filter fun p => p.1 < p.2
  let L := C.filter fun p => p.2 < p.1
  have hswap : U.card = L.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
    · rintro ⟨x,y⟩ hp
      simp only [U,C,mem_filter,mem_product] at hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1.2,hp.1.1.1⟩,
        hp.1.2.symm⟩,hp.2⟩
    · rintro ⟨x,y⟩ hp
      simp only [L,C,mem_filter,mem_product] at hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1.2,hp.1.1.1⟩,
        hp.1.2.symm⟩,hp.2⟩
  have he : C = insert (1,1) (U ∪ L) := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      rcases lt_trichotomy x y with h | h | h
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
      · have hxy := (mem_filter.mp hp).2
        subst y
        have hx : x = 1 := by simpa [Nat.Coprime] using hxy
        subst x
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    · intro hp
      rcases mem_insert.mp hp with h | h
      · cases h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_Icc.mpr ⟨by omega,by omega⟩⟩, by decide⟩
      · exact (mem_union.mp h).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  have hd : Disjoint U L := by
    rw [disjoint_left]
    intro p hp hq
    exact (not_lt_of_gt (mem_filter.mp hp).2) (mem_filter.mp hq).2
  have hn : (1,1) ∉ U ∪ L := by
    simp [U,L]
  have hC : C.card = 1+2*U.card := by
    rw [he, card_insert_of_not_mem hn, card_union_of_disjoint hd, ← hswap]
    omega
  have hc : C.card + (noncoprimeSquare m).card = m^2 := by
    dsimp [C,noncoprimeSquare,noncoprimeRectangle]
    rw [filter_card_add_filter_neg_card_eq_card]
    simp [card_product, sq]
  have ht := noncoprimeSquare_card_add_totientSum m (by omega)
  have hp : (1,2) ∈ U := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,hm⟩⟩,by decide⟩,by decide⟩
  have heq : PositiveSlots m = U.erase (1,2) := by
    ext p
    simp only [PositiveSlots,U,C,mem_erase,mem_filter]
    tauto
  rw [heq,card_erase_of_mem hp]
  have hu : 0 < U.card := card_pos.mpr ⟨_,hp⟩
  omega

def lineCovers (D : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ D, ∀ w : ℤ × ℤ, PrimitiveBadSlot w →
    -(p.1 : ℤ) ≤ w.1 → w.2 ≤ (p.2 : ℤ) → w ∈ P

private theorem positiveSlot_spec {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ PositiveSlots m) :
    1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ m ∧ Nat.Coprime p.1 p.2 ∧ p ≠ (1,2) := by
  obtain ⟨hne,h⟩ := mem_erase.mp hp
  obtain ⟨hbox,hlt,hcp⟩ := mem_filter.mp h
  exact ⟨(mem_Icc.mp (mem_product.mp hbox).1).1,hlt,
    (mem_Icc.mp (mem_product.mp hbox).2).2,hcp,hne⟩

private theorem positiveSlot_bad {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ PositiveSlots m) :
    PrimitiveBadSlot ((p.1 : ℤ),(p.2 : ℤ)) := by
  obtain ⟨hp1,hlt,hp2,hco,hne⟩ := positiveSlot_spec hp
  have hm : p.1*2 ≠ p.2 := by
    intro h
    have hdiv : p.1 ∣ p.2 := ⟨2,h.symm⟩
    have h1 := Nat.dvd_gcd (dvd_refl p.1) hdiv
    rw [show p.1.gcd p.2 = 1 from hco] at h1
    have he := Nat.dvd_one.mp h1
    exact hne (Prod.ext he (by omega))
  simp only [PrimitiveBadSlot, Int.natAbs_natCast]
  refine ⟨by omega,by omega,by omega,hco,?_,by omega,by omega⟩
  intro h
  apply hm
  omega

theorem thick_line_budget {l r : ℕ} {D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hl : 2 ≤ l) (hr : 2 ≤ r)
    (hsize : ∀ p ∈ D, 3 ≤ p.1+p.2)
    (hbox : ∀ p ∈ D, p.1 ≤ l ∧ p.2 ≤ r)
    (hleft : ∃ p ∈ D, p.1 = l) (hright : ∃ p ∈ D, p.2 = r)
    (hcover : lineCovers D P) :
    D.card + totientSum l + totientSum r ≤
      P.card + (noncoprimeRectangle l r).card + l+r := by
  let A := D.filter fun p => p.1 = 0
  let B := D.filter fun p => p.2 = 0
  let M := D.filter fun p => 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2
  let J := noncoprimeRectangle l r
  have ha : A.card ≤ r-2 := by
    have h := card_le_card_of_injOn Prod.snd (s := A) (t := Icc 3 r) (by
      intro p hp
      obtain ⟨hp,hzero⟩ := mem_filter.mp hp
      have hs := hsize p hp
      exact mem_Icc.mpr ⟨by omega,(hbox p hp).2⟩) (by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
    rw [Nat.card_Icc] at h
    omega
  have hb : B.card ≤ l-2 := by
    have h := card_le_card_of_injOn Prod.fst (s := B) (t := Icc 3 l) (by
      intro p hp
      obtain ⟨hp,hzero⟩ := mem_filter.mp hp
      have hs := hsize p hp
      exact mem_Icc.mpr ⟨by omega,(hbox p hp).1⟩) (by
      intro x hx y hy he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    rw [Nat.card_Icc] at h
    omega
  have hD : D ⊆ A ∪ B ∪ M ∪ J := by
    intro p hp
    by_cases h₁ : p.1 = 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h₁⟩)))
    by_cases h₂ : p.2 = 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₂⟩)))
    by_cases h₃ : Nat.Coprime p.1 p.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,by omega,by omega,h₃⟩))
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,(hbox p hp).1⟩,
          mem_Icc.mpr ⟨by omega,(hbox p hp).2⟩⟩,h₃⟩)
  have hDC := (card_le_card hD).trans (card_union_le _ _)
  have hdAB := card_union_le A B
  have hdABM := card_union_le (A ∪ B) M
  let neg : ℕ × ℕ → ℤ × ℤ := fun p => (-(p.2 : ℤ),-(p.1 : ℤ))
  let pos : ℕ × ℕ → ℤ × ℤ := fun p => (p.1,p.2)
  let mix : ℕ × ℕ → ℤ × ℤ := fun p => (-(p.1 : ℤ),p.2)
  let N := (PositiveSlots l).image neg
  let R := (PositiveSlots r).image pos
  let X := M.image mix
  obtain ⟨L,hL,hLl⟩ := hleft
  obtain ⟨W,hW,hWr⟩ := hright
  have hN : N ⊆ P := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    have h := positiveSlot_bad hp
    obtain ⟨_,_,hpl,_,_⟩ := positiveSlot_spec hp
    apply hcover L hL
    · simp only [PrimitiveBadSlot, Int.natAbs_neg, Int.natAbs_natCast] at h ⊢
      dsimp [neg]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      refine ⟨by omega,by omega,by omega,h.2.2.2.1.symm,?_,?_,?_⟩
      · have := h.2.2.2.2.2.2
        omega
      · have := h.2.2.2.2.2.1
        omega
      · have := h.2.2.2.2.1
        omega
    · dsimp [neg]; omega
    · dsimp [neg]; omega
  have hR : R ⊆ P := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,hpr,_,_⟩ := positiveSlot_spec hp
    exact hcover W hW _ (positiveSlot_bad hp) (by dsimp [pos]; omega) (by dsimp [pos]; omega)
  have hX : X ⊆ P := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,h₁,h₂,hcp⟩ := mem_filter.mp hp
    have hs := hsize p hp
    have hne : p.1 ≠ p.2 := by
      intro he
      have hh : p.1 = 1 := by simpa [← he, Nat.Coprime] using hcp
      omega
    apply hcover p hp
    · dsimp [mix,PrimitiveBadSlot]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨by omega,by omega,by omega,hcp,by omega,by omega,by omega⟩
    · rfl
    · rfl
  have hnCard : N.card = (PositiveSlots l).card :=
    card_image_of_injective _ (fun p q he => Prod.ext
      (by have := congrArg Prod.snd he; dsimp [neg] at this; omega)
      (by have := congrArg Prod.fst he; dsimp [neg] at this; omega))
  have hrCard : R.card = (PositiveSlots r).card :=
    card_image_of_injective _ (fun p q he => Prod.ext
      (by have := congrArg Prod.fst he; dsimp [pos] at this; omega)
      (by have := congrArg Prod.snd he; dsimp [pos] at this; omega))
  have hxCard : X.card = M.card :=
    card_image_of_injective _ (fun p q he => Prod.ext
      (by have := congrArg Prod.fst he; dsimp [mix] at this; omega)
      (by have := congrArg Prod.snd he; dsimp [mix] at this; omega))
  have hnSign {w : ℤ × ℤ} (hw : w ∈ N) : w.2 < 0 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    have := (positiveSlot_spec hp).1
    dsimp [neg]
    omega
  have hrSign {w : ℤ × ℤ} (hw : w ∈ R) : 0 < w.1 ∧ 0 < w.2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨h₁,h₂,_,_,_⟩ := positiveSlot_spec hp
    dsimp [pos]
    omega
  have hxSign {w : ℤ × ℤ} (hw : w ∈ X) : w.1 < 0 ∧ 0 < w.2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    have ⟨_,h₁,h₂,_⟩ := mem_filter.mp hp
    dsimp [mix]
    omega
  have hd₁ : Disjoint N R := disjoint_left.mpr (fun _ hn hr => (not_lt_of_ge (hrSign hr).2.le) (hnSign hn))
  have hd₂ : Disjoint (N ∪ R) X := by
    rw [disjoint_left]
    intro w hw hx
    rcases mem_union.mp hw with h | h
    · exact (not_lt_of_ge (hxSign hx).2.le) (hnSign h)
    · exact (not_lt_of_ge (hrSign h).1.le) (hxSign hx).1
  have hP := card_le_card (union_subset (union_subset hN hR) hX)
  rw [card_union_of_disjoint hd₂,card_union_of_disjoint hd₁,hnCard,hrCard,hxCard] at hP
  have hL := positiveSlots_card hl
  have hR := positiveSlots_card hr
  change D.card + totientSum l + totientSum r ≤ P.card + J.card+l+r
  omega


private theorem rectangle_half_bound {l r : ℕ} (hl : 2 ≤ l) (hr : 2 ≤ r) :
    (noncoprimeRectangle l r).card + l+r ≤ totientSum l + totientSum r +1 := by
  have rect {a b : ℕ} (hab : a ≤ b) :
      2*(noncoprimeRectangle a b).card ≤
        (noncoprimeSquare a).card + (noncoprimeSquare b).card := by
    simpa [noncoprimeSquare, noncoprimeRectangle] using
      twice_count_rectangle_le_sum_squares
        (fun p : ℕ × ℕ => ¬ Nat.Coprime p.1 p.2)
        (fun x y => not_congr ⟨Nat.Coprime.symm,Nat.Coprime.symm⟩)
        (Icc_subset_Icc le_rfl hab : Icc 1 a ⊆ Icc 1 b)
  have hrect : 2*(noncoprimeRectangle l r).card ≤
      (noncoprimeSquare l).card + (noncoprimeSquare r).card := by
    rcases le_total l r with h | h
    · exact rect h
    · have he : (noncoprimeRectangle l r).card = (noncoprimeRectangle r l).card := by
        refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
        · intro p hp
          obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
          obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
          exact mem_filter.mpr ⟨mem_product.mpr ⟨h₄,h₃⟩,fun h : Nat.Coprime _ _ => h₂ h.symm⟩
        · intro p hp
          obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
          obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
          exact mem_filter.mpr ⟨mem_product.mpr ⟨h₄,h₃⟩,fun h : Nat.Coprime _ _ => h₂ h.symm⟩
      rw [he, Nat.add_comm]
      exact rect h
  have hL := noncoprimeSquare_card_add_totientSum l (by omega)
  have hR := noncoprimeSquare_card_add_totientSum r (by omega)
  have hlt := totientSum_bound hl
  have hrt := totientSum_bound hr
  omega

theorem line_defect_one {D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hsize : ∀ p ∈ D, 3 ≤ p.1+p.2) (hcover : lineCovers D P) :
    D.card ≤ P.card+1 := by
  by_cases hthin : ∀ p ∈ D, ThinCell p
  · exact (thin_line_demand_le_supply hthin hcover).trans (Nat.le_succ _)
  push_neg at hthin
  obtain ⟨p,hp,hnot⟩ := hthin
  have hmin : 1 < min p.1 p.2 := by
    by_contra! hh
    exact hnot ⟨hsize p hp,hh⟩
  obtain ⟨x,hx,hxl⟩ := exists_max_image D Prod.fst ⟨p,hp⟩
  obtain ⟨y,hy,hyr⟩ := exists_max_image D Prod.snd ⟨p,hp⟩
  have hl : 2 ≤ x.1 := by have hp' := hxl p hp; omega
  have hr : 2 ≤ y.2 := by have hp' := hyr p hp; omega
  have hb := thick_line_budget hl hr hsize (fun p hp => ⟨hxl p hp,hyr p hp⟩)
    ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hcover
  have ht := rectangle_half_bound hl hr
  omega

theorem positive_line_windows {D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hsize : ∀ p ∈ D, 3 ≤ p.1+p.2) (hcover : lineCovers D P)
    (hpositive : P.card < D.card) :
    (2,1) ∈ D ∧ (1,2) ∈ D ∧ (2,2) ∈ D := by
  by_cases hthin : ∀ p ∈ D, ThinCell p
  · exact (not_lt_of_ge (thin_line_demand_le_supply hthin hcover) hpositive).elim
  push_neg at hthin
  obtain ⟨p,hp,hnot⟩ := hthin
  have hp' : 1 < min p.1 p.2 := by
    by_contra! hh
    exact hnot ⟨hsize p hp,hh⟩
  have hpi : 2 ≤ p.1 ∧ 2 ≤ p.2 := le_min_iff.mp hp'
  have addWindow (w : ℕ × ℕ) (hl : w.1 ≤ 2) (hr : w.2 ≤ 2) (hs : 3 ≤ w.1+w.2) :
      w ∈ D := by
    by_contra hn
    have hC : lineCovers (insert w D) P := by
      intro q hq z hz h₁ h₂
      rcases mem_insert.mp hq with rfl | hq
      · exact hcover p hp z hz (by omega) (by omega)
      · exact hcover q hq z hz h₁ h₂
    have h := line_defect_one (D := insert w D) (fun q hq =>
      (mem_insert.mp hq).elim (fun h => h.symm ▸ hs) (fun h => hsize q h)) hC
    rw [card_insert_of_not_mem hn] at h
    omega
  exact ⟨addWindow (2,1) (by decide) (by decide) (by decide),
    addWindow (1,2) (by decide) (by decide) (by decide),
    addWindow (2,2) (by decide) (by decide) (by decide)⟩

theorem thick_line_reserve_capacity {l r t q : ℕ} {D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hl : 2 ≤ l) (hr : 2 ≤ r) (hlt : l ≤ t) (htr : 7*t < 3*r)
    (hsize : ∀ p ∈ D, 3 ≤ p.1+p.2)
    (hbox : ∀ p ∈ D, p.1 ≤ l ∧ p.2 ≤ r)
    (hleft : ∃ p ∈ D, p.1 = l) (hright : ∃ p ∈ D, p.2 = r)
    (hcover : lineCovers D P) (hq : 2*q ≤ t*(t+1)) :
    D.card+q ≤ P.card := by
  have h := thick_line_budget hl hr hsize hbox hleft hright hcover
  have ht := sharperCapacity hl hlt htr
  omega

#print axioms positiveSlots_card
#print axioms thick_line_budget
#print axioms line_defect_one
#print axioms positive_line_windows
#print axioms thick_line_reserve_capacity

end Erdos272.Nonstarred
