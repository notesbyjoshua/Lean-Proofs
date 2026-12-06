import N15.Kernel
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace Erdos272.N15

def privateOutside (c a : Nat) : Finset (Fin 15) :=
  Finset.univ.filter fun i =>
    (contained (2^i.val) a && !contained (2^i.val) c &&
      !(allAPs 15).any (fun p => contained p a && contained c p && contained (2^i.val) p)) = true

/-- A compatible member containing the core cannot share a private point of another member. -/
theorem privateOutside_avoided {F : Finset Nat} (hv : Valid 15 F)
    {a b c : Nat} (ha : a ∈ F) (hb : b ∈ F) (hne : a ≠ b)
    (hca : contained c a = true) (hcb : contained c b = true)
    {i : Fin 15} (hi : i ∈ privateOutside c a) : contained (2^i.val) b = false := by
  have h := (Finset.mem_filter.mp hi).2
  simp only [Bool.and_eq_true] at h
  rw [Bool.eq_false_iff]
  intro hib
  let p := a &&& b
  have hap : p ∈ allAPs 15 := List.contains_iff_mem.mp (hv.2 a ha b hb hne)
  have hs : contained p a = true := by
    apply beq_iff_eq.mpr
    change (a &&& b) &&& a = a &&& b
    rw [Nat.and_comm a b, Nat.and_assoc, Nat.and_self]
  have hc : contained c p = true := by simp [p, contained_and, hca, hcb]
  have hp : contained (2^i.val) p = true := by simp [p, contained_and, h.1.1, hib]
  have he : (allAPs 15).any
      (fun p => contained p a && contained c p && contained (2^i.val) p) = true :=
    List.any_eq_true.mpr ⟨p, hap, by simp [hs, hc, hp]⟩
  have hn := h.2
  rw [he] at hn
  exact Bool.noConfusion (show false = true from hn)

theorem privateOutside_disjoint {F : Finset Nat} (hv : Valid 15 F)
    {a b c : Nat} (ha : a ∈ F) (hb : b ∈ F) (hne : a ≠ b)
    (hca : contained c a = true) (hcb : contained c b = true) :
    Disjoint (privateOutside c a) (privateOutside c b) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  have he := privateOutside_avoided hv ha hb hne hca hcb hi
  have hh := (Finset.mem_filter.mp hj).2
  simp only [Bool.and_eq_true] at hh
  exact Bool.false_ne_true (he.symm.trans hh.1.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem privateOutside_checked : ∀ c ∈ apMasks 15 7, ∀ a ∈ Finset.range (2^15),
    contained c a = true → isAP 15 a = false → (privateOutside c a).Nonempty ∨
      (c = 5461 ∧ a = 24575) ∨ (c = 21844 ∧ a = 32765) := by native_decide

theorem privateOutside_nonempty_of_at_most_seven {c a : Nat} (hc : c ∈ apMasks 15 7)
    (ha : a < 2^15) (hca : contained c a = true) (hn : isAP 15 a = false)
    (hcores : ((apMasks 15 7).toFinset.filter fun k => contained k a = true).card ≤ 7) :
    (privateOutside c a).Nonempty := by
  rcases privateOutside_checked c hc a (Finset.mem_range.mpr ha) hca hn with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h
  · exact ((by native_decide :
      ¬ ((apMasks 15 7).toFinset.filter fun k => contained k 24575 = true).card ≤ 7) hcores).elim
  · exact ((by native_decide :
      ¬ ((apMasks 15 7).toFinset.filter fun k => contained k 32765 = true).card ≤ 7) hcores).elim

/-- A table for the remaining resources bounds any collection of disjoint items. -/
theorem packing_table_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (F : Finset α) (use : α → Finset ι) (weight : α → Nat) (capacity : Finset ι → Nat)
    (s : Finset ι) (huse : ∀ a ∈ F, use a ⊆ s)
    (hdis : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (use a) (use b))
    (hstep : ∀ a ∈ F, ∀ t, t ⊆ s → use a ⊆ t → capacity (t \ use a) + weight a ≤ capacity t) :
    ∑ a ∈ F, weight a ≤ capacity s := by
  induction F using Finset.induction generalizing s with
  | empty => simp
  | @insert a F ha ih =>
    have hsub : ∀ b ∈ F, use b ⊆ s \ use a := by
      intro b hb x hx
      have hn : b ≠ a := fun he => ha (he ▸ hb)
      have hd := Finset.disjoint_left.mp
        (hdis b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _) hn)
      exact Finset.mem_sdiff.mpr ⟨huse b (Finset.mem_insert_of_mem hb) hx, hd hx⟩
    have hrest := ih (s \ use a) hsub
      (fun b hb c hc hn => hdis b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hn)
      (fun b hb t ht hh => hstep b (Finset.mem_insert_of_mem hb) t (ht.trans Finset.sdiff_subset) hh)
    have h := hstep a (Finset.mem_insert_self _ _) s (by rfl) (huse a (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert ha]
    omega

/-- This finite checker tests the transitions on all 256 subsets of the eight residual points. -/
def checkPacking256 (items : List (Finset (Fin 8) × Nat)) (capacity : Finset (Fin 8) → Nat) : Bool :=
  decide (∀ s ∈ (Finset.univ : Finset (Fin 8)).powerset, ∀ item ∈ items,
    item.1 ⊆ s → capacity (s \ item.1) + item.2 ≤ capacity s)

theorem checkPacking256_sound {α : Type*} [DecidableEq α] (F : Finset α)
    (use : α → Finset (Fin 8)) (weight : α → Nat) (capacity : Finset (Fin 8) → Nat)
    (items : List (Finset (Fin 8) × Nat)) (hcheck : checkPacking256 items capacity = true)
    (hitems : ∀ a ∈ F, (use a, weight a) ∈ items)
    (hdis : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (use a) (use b)) :
    ∑ a ∈ F, weight a ≤ capacity Finset.univ := by
  apply packing_table_bound F use weight capacity Finset.univ (fun _ _ => Finset.subset_univ _) hdis
  intro a ha t _ ht
  exact (of_decide_eq_true hcheck) t (Finset.mem_powerset.mpr (Finset.subset_univ _))
    (use a, weight a) (hitems a ha) ht

theorem privatePacking256_sound {F : Finset Nat} (hv : Valid 15 F) (c : Nat)
    (hcore : ∀ a ∈ F, contained c a = true) (outside : Fin 8 ↪ Fin 15)
    (use : Nat → Finset (Fin 8)) (weight : Nat → Nat) (capacity : Finset (Fin 8) → Nat)
    (hlabels : ∀ a ∈ F, (use a).map outside = privateOutside c a)
    (items : List (Finset (Fin 8) × Nat)) (hcheck : checkPacking256 items capacity = true)
    (hitems : ∀ a ∈ F, (use a, weight a) ∈ items) :
    ∑ a ∈ F, weight a ≤ capacity Finset.univ := by
  refine checkPacking256_sound F use weight capacity items hcheck hitems ?_
  intro a ha b hb hn
  have hd := privateOutside_disjoint hv ha hb hn (hcore a ha) (hcore b hb)
  rw [← hlabels a ha, ← hlabels b hb, Finset.disjoint_left] at hd
  rw [Finset.disjoint_left]
  intro i hi hj
  exact hd (Finset.mem_map.mpr ⟨i, hi, rfl⟩) (Finset.mem_map.mpr ⟨i, hj, rfl⟩)

end Erdos272.N15

#print axioms Erdos272.N15.privateOutside_disjoint
#print axioms Erdos272.N15.privateOutside_nonempty_of_at_most_seven
#print axioms Erdos272.N15.checkPacking256_sound

#print axioms Erdos272.N15.privatePacking256_sound
