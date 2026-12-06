import Optional.SetStatement
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos272.Nonstarred

open Finset

def Admissible (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  SetValidNonempty n F ∧ ∀ x : ℕ, ∃ A ∈ F, x ∉ A

def ExactValue (n m : ℕ) : Prop :=
  (∃ F, Admissible n F ∧ F.card = m) ∧
    ∀ F, Admissible n F → F.card ≤ m

theorem nonemptyAP_of_card_le_two {S : Finset ℕ} (hne : S.Nonempty) (h : S.card ≤ 2) :
    NonemptyAP S := by
  have hp := card_pos.mpr hne
  have hs : S.card = 1 ∨ S.card = 2 := by omega
  rcases hs with hs | hs
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hs
    refine ⟨a, 1, 1, by decide, by decide, ?_⟩
    intro x
    simp
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs
    suffices aux : ∀ a b : ℕ, a < b → NonemptyAP {a, b} by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact aux a b hlt
      · simpa [pair_comm] using aux b a hlt
    intro a b hab
    refine ⟨a, b - a, 2, by omega, by decide, ?_⟩
    intro x
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp; omega⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · simp
      · right; simp; omega

theorem lowerBound (n : ℕ) (hn : 3 ≤ n) :
    ∃ F, Admissible n F ∧ F.card = n.choose 2 + 1 := by
  let B := Icc 2 n
  let P := B.powersetCard 1 ∪ B.powersetCard 2
  let R := P.image (insert 1)
  have hB : 1 ∉ B := by simp [B]
  have hmem : ∀ S ∈ P, S ⊆ B ∧ (S.card = 1 ∨ S.card = 2) := by
    intro S hs
    simp only [P, mem_union, mem_powersetCard] at hs
    exact ⟨hs.elim And.left And.left, hs.elim (Or.inl ∘ And.right) (Or.inr ∘ And.right)⟩
  have hR : ∀ A ∈ R, ∃ S ∈ P, A = insert 1 S := by
    intro A ha
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    exact ⟨S, hs, rfl⟩
  have hBR : B ∉ R := by
    intro hb
    obtain ⟨S, _, he⟩ := hR B hb
    exact hB (he ▸ mem_insert_self 1 S)
  refine ⟨insert B R, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · constructor
    · intro A ha x hx
      rcases mem_insert.mp ha with rfl | ha
      · have := mem_Icc.mp hx
        omega
      · obtain ⟨S, hs, rfl⟩ := hR A ha
        rcases mem_insert.mp hx with rfl | hx
        · omega
        · have := mem_Icc.mp ((hmem S hs).1 hx)
          omega
    · have cross : ∀ A ∈ R, NonemptyAP (A ∩ B) := by
        intro A ha
        obtain ⟨S, hs, rfl⟩ := hR A ha
        have h := hmem S hs
        have he : insert 1 S ∩ B = S := by
          ext x
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | hx, hb⟩
            · exact (hB hb).elim
            · exact hx
          · intro hx
            exact ⟨Or.inr hx, h.1 hx⟩
        rw [he]
        apply nonemptyAP_of_card_le_two (card_pos.mp _) <;> omega
      intro A ha D hd hne
      rcases mem_insert.mp ha with rfl | ha
      · rcases mem_insert.mp hd with rfl | hd
        · exact (hne rfl).elim
        · simpa [inter_comm] using cross D hd
      rcases mem_insert.mp hd with rfl | hd
      · exact cross A ha
      obtain ⟨S, hs, rfl⟩ := hR A ha
      obtain ⟨T, ht, rfl⟩ := hR D hd
      have hs1 : 1 ∉ S := fun hx => hB ((hmem S hs).1 hx)
      have ht1 : 1 ∉ T := fun hx => hB ((hmem T ht).1 hx)
      have hs3 : (insert 1 S).card ≤ 3 := by
        rw [card_insert_of_not_mem hs1]
        have := (hmem S hs).2
        omega
      have ht3 : (insert 1 T).card ≤ 3 := by
        rw [card_insert_of_not_mem ht1]
        have := (hmem T ht).2
        omega
      refine nonemptyAP_of_card_le_two ⟨1, by simp⟩ ?_
      by_contra h
      have eS : insert 1 S ∩ insert 1 T = insert 1 S :=
        eq_of_subset_of_card_le inter_subset_left (by omega)
      have eT : insert 1 S ∩ insert 1 T = insert 1 T :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (eS.symm.trans eT)
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ne_empty_of_mem (a := 2) (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · obtain ⟨S, _, rfl⟩ := hR A ha
      exact ne_empty_of_mem (mem_insert_self 1 S)
  · intro x
    by_cases hx : x = 1
    · exact ⟨B, mem_insert_self B R, hx.symm ▸ hB⟩
    have h23 : 2 ∈ B ∧ 3 ∈ B := by simp [B]; omega
    let y := if x = 2 then 3 else 2
    have hyB : y ∈ B := by dsimp [y]; split <;> tauto
    have hyx : x ≠ y := by dsimp [y]; split <;> omega
    have hP : {y} ∈ P := mem_union_left _ (mem_powersetCard.mpr (by simp [hyB]))
    exact ⟨insert 1 {y}, mem_insert_of_mem (mem_image.mpr ⟨{y}, hP, rfl⟩), by simp [hx, hyx]⟩
  · have hcardR : R.card = P.card := by
      apply card_image_iff.mpr
      intro S hs T ht h
      have hs1 : 1 ∉ S := fun hx => hB ((hmem S hs).1 hx)
      have ht1 : 1 ∉ T := fun hx => hB ((hmem T ht).1 hx)
      simpa [erase_insert hs1, erase_insert ht1] using congrArg (fun U : Finset ℕ => U.erase 1) h
    have hd : Disjoint (B.powersetCard 1) (B.powersetCard 2) := by
      rw [disjoint_left]
      simp only [mem_powersetCard]
      rintro S ⟨_, h1⟩ ⟨_, h2⟩
      omega
    rw [card_insert_of_not_mem hBR, hcardR]
    change (B.powersetCard 1 ∪ B.powersetCard 2).card + 1 = _
    rw [card_union_of_disjoint hd, card_powersetCard, card_powersetCard]
    have hcard : B.card + 1 = n := by simp [B]; omega
    rw [← hcard, Nat.choose_succ_succ']

theorem one_lt_card_of_mem {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) {A : Finset ℕ} (hA : A ∈ F) : 1 < A.card := by
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (hF.1.2 A hA))
  by_contra h
  obtain ⟨a, rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  obtain ⟨B, hB, haB⟩ := hF.2 a
  have hne : ({a} : Finset ℕ) ≠ B := fun he => haB (he ▸ mem_singleton_self a)
  have hap := hF.1.1.2 {a} hA B hB hne
  have hempty : ({a} : Finset ℕ) ∩ B = ∅ := by
    ext x
    constructor
    · intro hx
      have he := mem_singleton.mp (mem_inter.mp hx).1
      exact (haB (he ▸ (mem_inter.mp hx).2)).elim
    · simp
  exact nonemptyAP_ne_empty hap hempty

theorem exactThree : ExactValue 3 4 := by
  refine ⟨by simpa using lowerBound 3 (by decide), ?_⟩
  intro F hF
  let G := Icc 1 (3 : ℕ)
  let P := G.powersetCard 2 ∪ G.powersetCard 3
  have hcP : P.card = 4 := by decide
  rw [← hcP]
  apply card_le_card
  intro A hA
  have hs : A ⊆ G := fun a ha => mem_Icc.mpr (hF.1.1.1 A hA a ha)
  have h₁ := one_lt_card_of_mem hF hA
  have h₃ : A.card ≤ 3 := (card_le_card hs).trans (by decide)
  have hc : A.card = 2 ∨ A.card = 3 := by omega
  rcases hc with hc | hc
  · exact mem_union_left _ (mem_powersetCard.mpr ⟨hs,hc⟩)
  · exact mem_union_right _ (mem_powersetCard.mpr ⟨hs,hc⟩)

#print axioms lowerBound
#print axioms exactThree

end Erdos272.Nonstarred
