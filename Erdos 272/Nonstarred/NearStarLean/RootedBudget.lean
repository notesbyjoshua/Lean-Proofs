import Nonstarred.Basic
import Nonstarred.PrivateTriple

namespace Erdos272.Nonstarred

open Finset

def rootedMembers (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) :=
  F.filter fun A => c ∈ A

def noncentralGround (n c : ℕ) : Finset ℕ := (Icc 1 n).erase c

def rootedLarge (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) :=
  (rootedMembers F c).filter fun A => 4 ≤ A.card

noncomputable def omittedPoints (n : ℕ) (F : Finset (Finset ℕ)) (c : ℕ) : Finset ℕ :=
  (noncentralGround n c).filter fun x => ∃ B ∈ F, c ∉ B ∧ x ∉ B

theorem rooted_card_ge_two {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    {A : Finset ℕ} (hA : A ∈ F) : 2 ≤ A.card := by
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (hF.1.2 A hA))
  by_contra! hs
  obtain ⟨x, rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
  obtain ⟨B, hB, hx⟩ := hF.2 x
  have hne : ({x} : Finset ℕ) ≠ B := fun e => hx (e ▸ mem_singleton_self x)
  have hI := nonemptyAP_ne_empty (hF.1.1.2 _ hA B hB hne)
  exact hI (by simp [hx])

theorem forbidden_root_pair {n c x : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (hx : x ∈ omittedPoints n F c) : ({c,x} : Finset ℕ) ∉ F := by
  classical
  have h := mem_filter.mp hx
  obtain ⟨B, hB, hc, hxB⟩ := h.2
  intro hpair
  have hne : ({c,x} : Finset ℕ) ≠ B := fun e => hc (e ▸ mem_insert_self c {x})
  have hI := nonemptyAP_ne_empty (hF.1.1.2 _ hpair B hB hne)
  exact hI (by simp [hc, hxB])

theorem forbidden_root_triple_of_disjoint {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) {B S : Finset ℕ} (hB : B ∈ F)
    (hc : c ∉ B) (hSB : Disjoint S B) : insert c S ∉ F := by
  intro hT
  have hne : insert c S ≠ B := fun e => hc (e ▸ mem_insert_self c S)
  have hI := nonemptyAP_ne_empty (hF.1.1.2 _ hT B hB hne)
  apply hI
  rw [Finset.eq_empty_iff_forall_not_mem]
  intro x hx
  obtain ⟨hxT, hxB⟩ := mem_inter.mp hx
  rcases mem_insert.mp hxT with rfl | hxS
  · exact hc hxB
  · exact Finset.disjoint_left.mp hSB hxS hxB

theorem rooted_pair_slot_count {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) {Q : Finset (Finset ℕ)}
    (hQ : Q ⊆ (noncentralGround n c).powersetCard 2)
    (hforbid : ∀ S ∈ Q, insert c S ∉ F) :
    (rootedMembers F c).card + (omittedPoints n F c).card + Q.card ≤
      n.choose 2 + (rootedLarge F c).card := by
  classical
  let H := rootedMembers F c
  let P := H.filter fun A => A.card = 2
  let T := H.filter fun A => A.card = 3
  let V := noncentralGround n c
  let U := omittedPoints n F c
  have hU : U ⊆ V := filter_subset _ _
  have erase_ground (A : Finset ℕ) (hA : A ∈ H) : A.erase c ⊆ V := by
    intro x hx
    obtain ⟨hne, hxA⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr (hF.1.1.1 A (mem_filter.mp hA).1 x hxA)⟩
  have recover (A : Finset ℕ) (hA : A ∈ H) : insert c (A.erase c) = A :=
    insert_erase (mem_filter.mp hA).2
  have hinj : (↑H : Set (Finset ℕ)).InjOn (fun A => A.erase c) := by
    intro A hA B hB he
    change A.erase c = B.erase c at he
    exact (recover A hA).symm.trans ((congrArg (insert c) he).trans (recover B hB))
  have hP : P.card ≤ (V \ U).card := by
    have hslots : P.card ≤ ((V \ U).powersetCard 1).card := by
      refine card_le_card_of_injOn (fun A => A.erase c) ?_ ?_
      · intro A hA
        obtain ⟨hAH,hcard⟩ := mem_filter.mp hA
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          refine mem_sdiff.mpr ⟨erase_ground A hAH hx, ?_⟩
          intro hxU
          have hcA := (mem_filter.mp hAH).2
          have hxA := (mem_erase.mp hx).2
          have he : ({c,x} : Finset ℕ) = A := by
            apply eq_of_subset_of_card_le
            · intro y hy
              rcases mem_insert.mp hy with rfl | hy
              · exact hcA
              · simpa using (mem_singleton.mp hy ▸ hxA : y ∈ A)
            · rw [hcard, card_pair (Ne.symm (mem_erase.mp hx).1)]
          exact forbidden_root_pair hF hxU (he.symm ▸ (mem_filter.mp hAH).1)
        · rw [card_erase_of_mem (mem_filter.mp hAH).2, hcard]
      · exact hinj.mono (filter_subset _ _)
    simpa using hslots
  have hT : T.card ≤ (V.powersetCard 2 \ Q).card := by
    refine card_le_card_of_injOn (fun A => A.erase c) ?_ ?_
    · intro A hA
      obtain ⟨hAH, hcard⟩ := mem_filter.mp hA
      apply mem_sdiff.mpr
      refine ⟨mem_powersetCard.mpr ⟨erase_ground A hAH, ?_⟩, ?_⟩
      · rw [card_erase_of_mem (mem_filter.mp hAH).2, hcard]
      · intro hAQ
        exact hforbid _ hAQ ((recover A hAH).symm ▸ (mem_filter.mp hAH).1)
    · exact hinj.mono (filter_subset _ _)
  have hsplit : H.card = P.card + T.card + (rootedLarge F c).card := by
    have he : H = P ∪ T ∪ rootedLarge F c := by
      ext A
      simp only [P, T, rootedLarge, H, mem_union, mem_filter]
      constructor
      · intro hA
        have hb := rooted_card_ge_two hF (mem_filter.mp hA).1
        rcases (show A.card = 2 ∨ A.card = 3 ∨ 4 ≤ A.card by omega) with h | h | h
        · exact Or.inl (Or.inl ⟨hA,h⟩)
        · exact Or.inl (Or.inr ⟨hA,h⟩)
        · exact Or.inr ⟨hA,h⟩
      · rintro ((h | h) | h) <;> exact h.1
    have hd1 : Disjoint P T := by
      rw [disjoint_left]
      intro A hA hB
      have h₂ := (mem_filter.mp hA).2
      have h₃ := (mem_filter.mp hB).2
      omega
    have hd2 : Disjoint (P ∪ T) (rootedLarge F c) := by
      rw [disjoint_left]
      intro A hA hB
      have h₄ := (mem_filter.mp hB).2
      rcases mem_union.mp hA with hA | hA
      · have h₂ := (mem_filter.mp hA).2
        omega
      · have h₃ := (mem_filter.mp hA).2
        omega
    conv_lhs => rw [he, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hv : V.card = n-1 := by
    dsimp [V, noncentralGround]
    rw [card_erase_of_mem hc, Nat.card_Icc]
    omega
  have hdiffP := card_sdiff_add_card_eq_card hU
  have hQV : Q ⊆ V.powersetCard 2 := hQ
  have hdiffT := card_sdiff_add_card_eq_card hQV
  rw [card_powersetCard] at hdiffT
  have hn : 0 < n := (mem_Icc.mp hc).1.trans (mem_Icc.mp hc).2
  have hpascal : V.card.choose 2 + V.card = n.choose 2 := by
    have he : (n-1).succ = n := by omega
    have hh := Nat.choose_succ_succ (n-1) 1
    rw [he, Nat.choose_one_right] at hh
    change n.choose 2 = n-1 + (n-1).choose 2 at hh
    rw [hv]
    omega
  change H.card + U.card + Q.card ≤ n.choose 2 + (rootedLarge F c).card
  omega


theorem rooted_pair_budget {n c p : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) {Q : Finset (Finset ℕ)}
    (hQ : Q ⊆ (noncentralGround n c).powersetCard 2)
    (hforbid : ∀ S ∈ Q, insert c S ∉ F)
    (hlarge : (rootedLarge F c).card ≤ Q.card+p) :
    (rootedMembers F c).card + (omittedPoints n F c).card ≤ n.choose 2+p := by
  have hcount := rooted_pair_slot_count hF hc hQ hforbid
  omega

theorem private_rooted_charges {n c : ℕ} {F Z : Finset (Finset ℕ)}
    (hF : Admissible n F) (hZ : Z ⊆ rootedLarge F c)
    (hWitness : ∀ A ∈ Z, ∃ S ∈ (noncentralGround n c).powersetCard 2,
      ∃ x y z, insert c S = {x,y,z} ∧ DefectiveTriple A x y z) :
    ∃ Q ⊆ (noncentralGround n c).powersetCard 2, Q.card = Z.card ∧
      (∀ S ∈ Q, insert c S ∉ F) ∧
      (∀ S ∈ Q, ∃ A ∈ Z, ∀ B ∈ F, insert c S ⊆ B → B = A) := by
  classical
  have hall : ∀ A : Finset ℕ, ∃ S, A ∈ Z →
      S ∈ (noncentralGround n c).powersetCard 2 ∧
      ∃ x y z, insert c S = {x,y,z} ∧ DefectiveTriple A x y z := by
    intro A
    by_cases hA : A ∈ Z
    · obtain ⟨S,hS,h⟩ := hWitness A hA
      exact ⟨S,fun _ => ⟨hS,h⟩⟩
    · exact ⟨∅,fun h => (hA h).elim⟩
  choose pair hpair using hall
  have hAF {A : Finset ℕ} (hA : A ∈ Z) : A ∈ F :=
    (mem_filter.mp (mem_filter.mp (hZ hA)).1).1
  have owns {A B : Finset ℕ} (hA : A ∈ Z) (hB : B ∈ F)
      (hsub : insert c (pair A) ⊆ B) : B = A := by
    obtain ⟨_,x,y,z,he,ht⟩ := hpair A hA
    by_contra hne
    apply defectiveTriple_private hF.1.1 (hAF hA) hB (Ne.symm hne) ht
    rw [he] at hsub
    exact ⟨hsub (by simp), hsub (by simp), hsub (by simp)⟩
  have inOwner {A : Finset ℕ} (hA : A ∈ Z) : insert c (pair A) ⊆ A := by
    obtain ⟨_,x,y,z,he,_,_,hx,hy,hz,_⟩ := hpair A hA
    rw [he]
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  refine ⟨Z.image pair, ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact (hpair A hA).1
  · apply card_image_of_injOn
    intro A hA B hB he
    exact (owns hA (hAF hB) (by rw [he]; exact inOwner hB)).symm
  · intro S hS hSF
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    have he := owns hA hSF (Subset.rfl)
    have hb := (mem_filter.mp (hZ hA)).2
    have hs := (mem_powersetCard.mp (hpair A hA).1).2
    have hnc : c ∉ pair A := fun hc =>
      (mem_erase.mp ((mem_powersetCard.mp (hpair A hA).1).1 hc)).1 rfl
    rw [← he, card_insert_of_not_mem hnc, hs] at hb
    omega
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact ⟨A,hA,fun B hB h => owns hA hB h⟩

#print axioms private_rooted_charges
#print axioms rooted_pair_slot_count
#print axioms rooted_pair_budget

end Erdos272.Nonstarred
