import Nonstarred.Cutoff820.AllOrders.BridgeStock

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n m L i : ℕ} {F S : Finset (Finset ℕ)} {U : Finset ℕ}

/-- For a single length the starts lie in the leftmost interval.
All starts but the last are outside the rightmost interval. -/
theorem ordinary_layer (hF : Admissible n F) (hs : S ⊆ ordinaryRows F)
    (hu : ∀ A ∈ S, A ⊆ U) (hl : ∀ A ∈ S, A.card = i) :
    S.card ≤ min i (U.card+1-i) := by
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  have hf : S ⊆ F := hs.trans (filter_subset _ _)
  have rep (A) (ha : A ∈ S) : ∃ a, a ∈ A ∧ ∀ x, x ∈ A ↔ a ≤ x ∧ x < a+i := by
    have hh := hl A ha
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 A (hf ha))
    obtain ⟨_,a,b,rfl⟩ := mem_filter.mp (hs ha)
    rw [Nat.card_Icc] at hh
    have := mem_Icc.mp hx
    exact ⟨a,mem_Icc.mpr ⟨le_rfl,by omega⟩,fun y => by rw [mem_Icc]; omega⟩
  choose! a ha mem using rep
  have inj : Set.InjOn a (↑S : Set (Finset ℕ)) := by
    intro A hA B hB e
    ext x
    rw [mem A hA,mem B hB,e]
  obtain ⟨A,hA,hmin⟩ := exists_min_image S a hne
  obtain ⟨B,hB,hmax⟩ := exists_max_image S a hne
  apply le_min
  · rw [← hl A hA]
    apply card_le_card_of_injOn a _ inj
    intro D hd
    obtain ⟨x,hx⟩ := admissible_members_meet hF (hf hA) (hf hd)
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    exact (mem A hA _).mpr ⟨hmin D hd,((mem D hd x).mp h₂).1.trans_lt
      ((mem A hA x).mp h₁).2⟩
  have h : (S.erase B).card ≤ (U \ B).card := by
    apply card_le_card_of_injOn a
    · intro D hd
      obtain ⟨hno,hd⟩ := mem_erase.mp hd
      exact mem_sdiff.mpr ⟨hu D hd (ha D hd),fun h => hno (inj hd hB
        (le_antisymm (hmax D hd) ((mem B hB _).mp h).1))⟩
    exact fun _ hx _ hy => inj (mem_erase.mp hx).2 (mem_erase.mp hy).2
  rw [card_sdiff (hu B hB),hl B hB] at h
  have := card_erase_add_one hB
  have := (hl B hB).symm.le.trans (card_le_card (hu B hB))
  omega

theorem ordinary_lengths (hF : Admissible n F) (hs : S ⊆ ordinaryRows F)
    (hu : ∀ A ∈ S, A ⊆ U) (T : Finset ℕ) (hl : ∀ A ∈ S, A.card ∈ T) :
    S.card ≤ ∑ i ∈ T, min i (U.card+1-i) := by
  let R := fun i => S.filter fun A => A.card = i
  have sub : S ⊆ T.biUnion R := fun A ha =>
    mem_biUnion.mpr ⟨_,hl A ha,mem_filter.mpr ⟨ha,rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ?_)
  intro i _
  exact ordinary_layer hF ((filter_subset _ _).trans hs)
    (fun A ha => hu A (mem_filter.mp ha).1) (fun _ ha => (mem_filter.mp ha).2)

theorem ordinary_union_stock {n L : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hs : S ⊆ ordinaryRows F)
    (hl : ∀ A ∈ S, L ≤ A.card) :
    S.card ≤ lengthStock (S.biUnion id).card L := by
  have h (A) (ha : A ∈ S) : A ⊆ S.biUnion id := subset_biUnion_of_mem id ha
  exact ordinary_lengths hF hs h _ (fun A ha => mem_Icc.mpr ⟨hl A ha,card_le_card (h A ha)⟩)

theorem ordinary_short_stock (hF : Admissible n F) (hm : m ≤ L) :
    ((ordinaryRows F).filter fun A => m ≤ A.card ∧ A.card < L).card +
      lengthStock n L ≤ lengthStock n m := by
  let T := Icc m n
  let S := (ordinaryRows F).filter fun A => m ≤ A.card ∧ A.card < L
  have hs : S ⊆ ordinaryRows F := filter_subset _ _
  have hu (A) (ha : A ∈ S) : A ⊆ Icc 1 n :=
    fun x hx => mem_Icc.mpr (hF.1.1.1 A (mem_filter.mp (hs ha)).1 x hx)
  have he : (Icc 1 n).card = n := by simp [Nat.card_Icc]
  have h := ordinary_lengths hF hs hu (T.filter fun i => i < L) (by
    intro A ha
    obtain ⟨_,hl,hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,(card_le_card (hu A ha)).trans he.le⟩,hr⟩)
  rw [he] at h
  have eq : (T.filter fun i => ¬ i < L) = Icc L n := by
    ext i
    simp only [T,mem_filter,mem_Icc]
    omega
  unfold lengthStock
  refine (Nat.add_le_add_right h _).trans ?_
  rw [← eq,sum_filter_add_sum_filter_not]

noncomputable def longOrdinary (F : Finset (Finset ℕ)) (L : ℕ) :=
  (ordinaryRows F).filter fun A => L ≤ A.card

theorem long_stock (hF : Admissible n F) (hm : m ≤ L)
    (hp : ∀ A ∈ ordinaryRows F, m ≤ A.card) :
    (ordinaryRows F).card + lengthStock n L ≤
      lengthStock n m + lengthStock ((longOrdinary F L).biUnion id).card L := by
  have h := ordinary_union_stock (L := L) hF (S := longOrdinary F L)
    (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
  have e : ((ordinaryRows F).filter fun A => m ≤ A.card ∧ A.card < L) =
      ((ordinaryRows F).filter fun A => ¬ L ≤ A.card) := by
    ext A
    simp only [mem_filter,not_le]
    exact and_congr_right fun ha => and_iff_right (hp A ha)
  have hs := ordinary_short_stock hF hm
  rw [e] at hs
  have eq := filter_card_add_filter_neg_card_eq_card (s := ordinaryRows F) (fun A => L ≤ A.card)
  unfold longOrdinary at h ⊢
  omega

#print axioms ordinary_layer
#print axioms ordinary_union_stock
#print axioms ordinary_short_stock
#print axioms long_stock
end Erdos272.Nonstarred.Cutoff820.AllOrders
