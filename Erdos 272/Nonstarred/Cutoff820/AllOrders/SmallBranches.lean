import Nonstarred.Cutoff820.AllOrders.SmallBudget

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {n c r s : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}

theorem other_omitter (hr : (shortCore n F r).card ≤ 1) (hrs : r ≤ s)
    (he : shortCore n F s = ∅) (hc : c ∈ shortCore n F (s-1))
    {y : ℕ} (hy : y ∈ Icc 1 n) (hne : y ≠ c) :
    ∃ A ∈ F, y ∉ A ∧ A.card ≤ r := by
  by_contra! h
  have hy' : y ∈ shortCore n F r := mem_shortCore.mpr ⟨hy,by
    intro A ha hl
    by_contra hn
    exact not_le_of_gt (h A ha hn) hl⟩
  rcases hrs.eq_or_lt with h'|h'
  · rw [h',he] at hy'
    simp at hy'
  · exact not_lt_of_ge hr (one_lt_card.mpr ⟨y,hy',c,shortCore_antitone (by omega : r ≤ s-1) hc,hne⟩)

theorem six_contacts (hF : Admissible n F) (hrs : r ≤ s) (hr : r ≤ 6)
    (hcore : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hc : c ∈ shortCore n F (s-1)) (hb : B ∈ F) (hcb : c ∉ B) (hsize : B.card = s)
    (hn : 820 ≤ n) (hs : 6 < s) :
    (crookedMembers F).card ≤ (s + max 24 r + 1)*n := by
  have hK : ∃ K ∈ F, K.card ≤ r := by
    by_contra! h
    have hsub : Icc 1 n ⊆ shortCore n F r := by
      intro t ht
      exact mem_shortCore.mpr ⟨ht,fun A ha hl => (not_le_of_gt (h A ha) hl).elim⟩
    have := (card_le_card hsub).trans hcore
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    omega
  obtain ⟨K,hk,hk'⟩ := hK
  let R := rootedMembers (crookedMembers F)
  let V := (Icc 1 n).erase c
  let Y (y : ℕ) := (R y).filter (fun A => c ∉ A)
  have hsub : crookedMembers F ⊆ R c ∪ (K.erase c).biUnion Y := by
    intro A ha
    obtain ⟨x,hx⟩ := admissible_members_meet hF (mem_filter.mp ha).1 hk
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    by_cases e : c ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨fun eq => e (eq ▸ hx),hx'⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hx⟩,e⟩⟩)
  have hX : (R c).card ≤ s*n := by
    have h := rooted_contact hF (mem_shortCore.mp hc).1 hb hcb
    rw [hsize] at h
    exact (Nat.le_of_add_right_le h).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hY : ((K.erase c).biUnion Y).card ≤ 25*n := by
    have h : ∀ y ∈ K.erase c, (Y y).card ≤ 5*n := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      have hy' := mem_Icc.mpr (hF.1.1.1 K hk y hy)
      obtain ⟨A,ha,hom,hl⟩ := other_omitter hcore hrs he hc hy' hne
      have hsub : Y y ⊆ crookedMembers F := (filter_subset _ _).trans (filter_subset _ _)
      have hu (P) (hp : P ∈ Y y) : P ⊆ V := by
        intro z hz
        exact mem_erase.mpr ⟨fun eq => (mem_filter.mp hp).2 (eq ▸ hz),on_board hF hsub P hp hz⟩
      have hle := omitter_contact hF hsub hu (mem_erase.mpr ⟨hne,hy'⟩)
        (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2) ha hom
      have hca := (mem_shortCore.mp hc).2 A ha (by omega)
      have h₁ : A ∩ V ⊆ A.erase c :=
        fun _ h => mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp h).2).1,(mem_inter.mp h).1⟩
      have hcard := card_le_card h₁
      rw [card_erase_of_mem hca] at hcard
      have hv : V.card ≤ n := (card_le_card (erase_subset _ _)).trans
        (by rw [Nat.card_Icc]; omega)
      exact (Nat.le_of_add_right_le hle).trans (Nat.mul_le_mul (by omega) (by omega))
    have hcK := (mem_shortCore.mp hc).2 K hk (by omega)
    have h₂ : (K.erase c).card ≤ 5 := by rw [card_erase_of_mem hcK]; omega
    have hsum : ((K.erase c).biUnion Y).card ≤ ∑ _y ∈ K.erase c, 5*n :=
      card_biUnion_le.trans (sum_le_sum h)
    rw [sum_const,smul_eq_mul] at hsum
    exact hsum.trans ((Nat.mul_le_mul_right _ h₂).trans (by omega))
  have h₃ := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  have := Nat.mul_le_mul_right n (le_max_left 24 r)
  omega

theorem two_short_contacts (hF : Admissible n F) (hrs : r ≤ s) (hr : 4 ≤ r)
    (hsn : s < n-1) (hcore : (shortCore n F r).card ≤ 1) (he : shortCore n F s = ∅)
    (hc : c ∈ shortCore n F (s-1)) (hb : B ∈ F) (hcb : c ∉ B) (hsize : B.card = s)
    (hfirst : ∀ j < r, 1 < (shortCore n F j).card)
    (hcase : (∃ A ∈ F, A.card = 2) ∨ 1 < (shortRows F).card) :
    (crookedMembers F).card ≤ (s + max 24 r + 1)*n := by
  have hc₃ := shortCore_antitone (by omega : 3 ≤ s-1) hc
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (hfirst 3 hr)
  have hh : ∃ y ∈ shortCore n F 3, y ≠ c := by
    by_cases h : u = c
    · exact ⟨v,hv,by omega⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨y,hy,hyc⟩ := hh
  have hx := (mem_shortCore.mp hc₃).1
  have hy' := (mem_shortCore.mp hy).1
  obtain ⟨D,hd,hom,hdr⟩ := other_omitter hcore hrs he hc hy' hyc
  have hsub (A) (ha : A ∈ F) (hl : A.card ≤ 3) : ({c,y} : Finset ℕ) ⊆ A :=
    insert_subset ((mem_shortCore.mp hc₃).2 A ha hl)
      (singleton_subset_iff.mpr ((mem_shortCore.mp hy).2 A ha hl))
  have key : ({c,y} : Finset ℕ) ∈ F ∨
      ∃ z w, z ≠ w ∧ ({c,y,z} : Finset ℕ) ∈ F ∧ ({c,y,w} : Finset ℕ) ∈ F := by
    by_cases hp : ({c,y} : Finset ℕ) ∈ F
    · exact Or.inl hp
    have np (A) (ha : A ∈ F) (hl : A.card = 2) : False :=
      by
        have eq := eq_of_subset_of_card_le (hsub A ha (by omega)) (by rw [card_pair hyc.symm,hl])
        exact hp (by rw [eq]; exact ha)
    obtain ⟨A,ha,E,he',hne'⟩ := one_lt_card.mp
      (hcase.resolve_left (by rintro ⟨A,ha,hl⟩; exact np A ha hl))
    have triple (T) (ht : T ∈ shortRows F) : ∃ z, T = ({c,y,z} : Finset ℕ) := by
      obtain ⟨ht,hl⟩ := mem_filter.mp ht
      have h₁ := hsub T ht hl
      have h₂ : T.card ≠ 2 := np T ht
      change T.card ≤ 3 at hl
      have h₃ := row_min hF T ht
      have hdif : (T \ {c,y}).card = 1 := by
        have hi := card_sdiff_add_card_eq_card h₁
        rw [card_pair hyc.symm] at hi
        omega
      obtain ⟨z,hz⟩ := card_eq_one.mp hdif
      refine ⟨z,?_⟩
      have eq := union_sdiff_of_subset h₁
      rw [hz] at eq
      simpa using eq.symm
    obtain ⟨z,rfl⟩ := triple _ ha
    obtain ⟨w,rfl⟩ := triple _ he'
    exact Or.inr ⟨z,w,fun h => hne' (by rw [h]),(mem_filter.mp ha).1,(mem_filter.mp he').1⟩
  have h := two_sites hF hx hy' hyc.symm hb hcb hsize.le (lt_of_lt_of_le hsn (Nat.sub_le n 1)) hd hom hdr
    (lt_of_le_of_lt hrs hsn) key
  have h₁ : contactBudget n s ≤ s*n := (Nat.sub_le _ _).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h₂ : contactBudget (n-1) r ≤ max 24 r*n := (Nat.sub_le _ _).trans
    (Nat.mul_le_mul (le_max_right _ _) ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  split at h <;> omega

#print axioms six_contacts
#print axioms two_short_contacts
end Erdos272.Nonstarred.Cutoff820.AllOrders
