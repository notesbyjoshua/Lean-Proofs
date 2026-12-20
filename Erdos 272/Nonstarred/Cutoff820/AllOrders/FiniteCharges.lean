import Nonstarred.Cutoff820.AllOrders.FiniteOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

namespace Incidence
variable {C : Finset (Finset ℕ)} {u w v t g a : ℕ}

def hits (C : Finset (Finset ℕ)) (L P : Finset ℕ → Finset ℕ) :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ (L p.1 ∩ P p.2).Nonempty

private theorem union_le {α β : Type} [DecidableEq β] {S : Finset α} {f : α → Finset β}
    {v : ℕ} (h : ∀ x ∈ S, (f x).card ≤ v) : (S.biUnion f).card ≤ S.card*v := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

theorem budget (L P : Finset ℕ → Finset ℕ) (hL : ∀ A ∈ C, (L A).card ≤ u)
    (hP : ∀ A ∈ C, ∀ x ∈ L A, ((C.filter fun B => x ∈ P B).erase A).card ≤ w) :
    (hits C L P).card ≤ C.card*(u*w) := by
  let S := fun A => (L A).biUnion fun x => (C.filter fun B => x ∈ P B).erase A
  let R := fun A => ({A} : Finset _) ×ˢ S A
  have sub : hits C L P ⊆ C.biUnion R := by
    rintro ⟨A,B⟩ h
    obtain ⟨hp,he,x,hx⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨A,ha,mem_product.mpr ⟨mem_singleton_self _,
      mem_biUnion.mpr ⟨x,hl,mem_erase.mpr ⟨Ne.symm he,mem_filter.mpr ⟨hb,hr⟩⟩⟩⟩⟩
  apply (card_le_card sub).trans
  apply union_le
  intro A ha
  rw [show R A = ({A} : Finset _) ×ˢ S A from rfl,card_product,card_singleton,one_mul]
  exact (union_le (hP A ha)).trans (Nat.mul_le_mul_right _ (hL A ha))

theorem flip (L P : Finset ℕ → Finset ℕ) :
    (hits C L P).card ≤ (hits C P L).card := by
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨A,B⟩ h
    obtain ⟨hp,he,x,hx⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,Ne.symm he,
      x,mem_inter.mpr (mem_inter.mp hx).symm⟩
  exact Prod.swap_injective.injOn

/-- A label meets at most w cores. On deleting the last t−1 terms
of each core this drops to a, losing at most g contacts per deleted term. -/
theorem cross (L P Q : Finset ℕ → Finset ℕ)
    (hL : ∀ A ∈ C, (L A).card ≤ v)
    (hQ : ∀ A ∈ C, (P A \ Q A).card ≤ t-1)
    (hw : ∀ x, (C.filter fun A => x ∈ P A).card ≤ w)
    (ha : ∀ x, (C.filter fun A => x ∈ Q A).card ≤ a)
    (hg : ∀ x, (C.filter fun A => x ∈ L A).card ≤ g) :
    (hits C L P).card ≤ C.card*min (v*w) (v*a+(t-1)*g) := by
  rcases le_total (v*w) (v*a+(t-1)*g) with e|e
  · rw [min_eq_left e]
    exact budget L P hL (fun _ _ x _ => (card_le_card (erase_subset _ _)).trans (hw x))
  rw [min_eq_right e]
  let T := fun B => P B \ Q B
  have sub : hits C L P ⊆ hits C L Q ∪ hits C L T := by
    rintro ⟨A,B⟩ h
    obtain ⟨hp,he,x,hx⟩ := mem_filter.mp h
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    by_cases e : x ∈ Q B
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he,x,mem_inter.mpr ⟨hl,e⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,he,x,
      mem_inter.mpr ⟨hl,mem_sdiff.mpr ⟨hr,e⟩⟩⟩)
  rw [Nat.mul_add]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (budget L Q hL (fun _ _ x _ => (card_le_card (erase_subset _ _)).trans (ha x)))
    ((flip L T).trans ?_)))
  exact budget T L hQ (fun _ _ x _ => (card_le_card (erase_subset _ _)).trans (hg x))

end Incidence
open Incidence

def offBudget (u v w a t g : ℕ) := 2*min (v*w) (v*a+(t-1)*g) + u*(g-1)

theorem finite_off {C : Finset (Finset ℕ)} {u v w a t g : ℕ}
    (P Q : Finset ℕ → Finset ℕ) (U : Finset ℕ)
    (hmeet : ∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty)
    (hne : ∀ A ∈ C, (P A).Nonempty)
    (hu : ∀ A ∈ C, (A \ P A).card ≤ u)
    (hv : ∀ A ∈ C, ((A \ P A) ∩ U).card ≤ v)
    (hU : ∀ A ∈ C, P A ⊆ U)
    (hQ : ∀ A ∈ C, (P A \ Q A).card ≤ t-1)
    (hw : ∀ x, (C.filter fun A => x ∈ P A).card ≤ w)
    (ha : ∀ x, (C.filter fun A => x ∈ Q A).card ≤ a)
    (hg : ∀ x, (C.filter fun A => x ∈ A \ P A).card ≤ g) :
    ((C ×ˢ C) \ coreHits C P).card ≤ offBudget u v w a t g*C.card := by
  let L := fun A => A \ P A
  let R := fun A => L A ∩ U
  have shared : (hits C L L).card ≤ C.card*(u*(g-1)) := by
    apply budget L L hu
    intro A hA x hx
    rw [card_erase_of_mem (mem_filter.mpr ⟨hA,hx⟩)]
    exact Nat.sub_le_sub_right (hg x) _
  have side := cross R P Q hv hQ hw ha (g := g) (fun x =>
    (card_le_card (show (C.filter fun A => x ∈ R A) ⊆ (C.filter fun A => x ∈ L A)
      from fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
        (mem_inter.mp (mem_filter.mp h).2).1⟩)).trans (hg x))
  have sub : (C ×ˢ C) \ coreHits C P ⊆ hits C L L ∪ hits C R P ∪ hits C P R := by
    rintro ⟨A,B⟩ h
    obtain ⟨hp,he⟩ := mem_sdiff.mp h
    obtain ⟨hA,hB⟩ := mem_product.mp hp
    have miss : ¬ (P A ∩ P B).Nonempty := fun e => he (mem_filter.mpr ⟨hp,e⟩)
    have ne : A ≠ B := fun e => miss (by rw [e,inter_self]; exact hne B hB)
    obtain ⟨x,hx⟩ := hmeet A hA B hB
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    by_cases l : x ∈ P A
    · have r : x ∈ L B := mem_sdiff.mpr ⟨hy,fun e => miss ⟨x,mem_inter.mpr ⟨l,e⟩⟩⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hp,ne,x,
        mem_inter.mpr ⟨l,mem_inter.mpr ⟨r,hU A hA l⟩⟩⟩)
    have hL : x ∈ L A := mem_sdiff.mpr ⟨hx,l⟩
    by_cases r : x ∈ P B
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,ne,x,
        mem_inter.mpr ⟨mem_inter.mpr ⟨hL,hU B hB r⟩,r⟩⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,ne,x,
      mem_inter.mpr ⟨hL,mem_sdiff.mpr ⟨hy,r⟩⟩⟩))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add shared side)) ((Incidence.flip P R).trans side)))
  unfold offBudget
  exact bound.trans (le_of_eq (by ring))

#print axioms Incidence.budget
#print axioms Incidence.cross
#print axioms finite_off
end Erdos272.Nonstarred.Cutoff820.AllOrders
