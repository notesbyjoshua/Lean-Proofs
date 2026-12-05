import Optional.Family
import Mathlib.Data.Nat.Bitwise

namespace Erdos272

theorem validSubset {n : Nat} {F G : Finset Nat} (hv : Valid n F) (h : G ⊆ F) : Valid n G :=
  ⟨fun a ha => hv.1 a (h ha), fun a ha b hb hn => hv.2 a (h ha) b (h hb) hn⟩

theorem nonstar_avoids {n : Nat} {F : Finset Nat} (hn : ¬ Starred n F) (i : Fin n) :
    ∃ a ∈ F, contained (2^i.val) a = false := by
  classical
  by_contra h
  apply hn
  refine ⟨i, fun a ha => ?_⟩
  cases he : contained (2^i.val) a
  · exact False.elim (h ⟨a, ha, he⟩)
  · rfl

def MinTwo (n : Nat) (F : Finset Nat) : Prop :=
  ∀ a ∈ F, 2 ≤ setSize n a

private theorem singletonForces {n : Nat} (hzero : isAP n 0 = false)
    (i : Fin n) (a : Nat) (h : a = 2^i.val ∨ isAP n (a &&& 2^i.val) = true) :
    contained (2^i.val) a = true := by
  rcases h with rfl | h
  · simp [contained]
  · cases hb : a.testBit i.val
    · simp [Nat.and_two_pow, hb, hzero] at h
    · simp [contained, Nat.two_pow_and, hb]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallIsSingleton13 : ∀ a ∈ Finset.range (2^13),
    0 < a → setSize 13 a < 2 → ∃ i : Fin 13, a = 2^i.val := by
  native_decide

theorem singletonForces13 (i : Fin 13) (a : Nat) (_ : a ∈ Finset.range (2^13)) :
    (a = 2^i.val ∨ isAP 13 (a &&& 2^i.val) = true) → contained (2^i.val) a = true :=
  singletonForces (by decide) i a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallIsSingleton14 : ∀ a ∈ Finset.range (2^14),
    0 < a → setSize 14 a < 2 → ∃ i : Fin 14, a = 2^i.val := by
  native_decide

theorem singletonForces14 (i : Fin 14) (a : Nat) (_ : a ∈ Finset.range (2^14)) :
    (a = 2^i.val ∨ isAP 14 (a &&& 2^i.val) = true) → contained (2^i.val) a = true :=
  singletonForces (by decide) i a

theorem minTwo_of_nonstar {n : Nat} (F : Finset Nat) (hv : Valid n F)
    (hs : ¬ Starred n F)
    (hsmall : ∀ a ∈ Finset.range (2^n), 0 < a → setSize n a < 2 →
      ∃ i : Fin n, a = 2^i.val)
    (hforce : ∀ i : Fin n, ∀ a ∈ Finset.range (2^n),
      (a = 2^i.val ∨ isAP n (a &&& 2^i.val) = true) →
      contained (2^i.val) a = true) : MinTwo n F := by
  intro a ha
  by_contra h
  have hlt : setSize n a < 2 := by omega
  obtain ⟨i, hi⟩ := hsmall a (Finset.mem_range.mpr (hv.1 a ha).2) (hv.1 a ha).1 hlt
  apply hs
  refine ⟨i, ?_⟩
  intro b hb
  apply hforce i b (Finset.mem_range.mpr (hv.1 b hb).2)
  by_cases he : b = a
  · exact Or.inl (he.trans hi)
  · right
    rw [← hi]
    exact hv.2 b hb a ha he

/-- Candidate pool for a nonstarred family containing the forced sets. -/
def candidatePool (n : Nat) (E : List Nat) : Finset Nat :=
  let table := apLookup n
  let rel := apFromTable n table
  (Finset.range (2^n)).filter fun a =>
    0 < a ∧ 2 ≤ setSize n a ∧
    ∀ b ∈ E.toFinset, a = b ∨ rel (a &&& b) = true

theorem family_subset_candidatePool {n : Nat} (F : Finset Nat) (hv : Valid n F)
    (hm : MinTwo n F) (E : List Nat) (hE : E.toFinset ⊆ F) : F ⊆ candidatePool n E := by
  intro a ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (hv.1 a ha).2, (hv.1 a ha).1, hm a ha, ?_⟩
  intro b hb
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr (by simpa only [apFromTable_eq] using hv.2 a ha b (hE hb) h)

/-- Explicit forced nine-term configuration, zero-based start. -/
def nineAnchors (a : Nat) : List Nat :=
  [apMask a 1 9, apMask a 2 5, apMask a 1 8, apMask (a+1) 1 8,
   apMask (a+1) 1 7, apMask a 2 4, apMask (a+2) 2 4, apMask (a+2) 2 3]

def ForcedNine (n : Nat) (F : Finset Nat) : Prop :=
  ∃ a : Nat, a + 8 < n ∧ (nineAnchors a).toFinset ⊆ F

end Erdos272
