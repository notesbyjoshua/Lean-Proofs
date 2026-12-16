import Nonstarred.CenterCountsLean.GapCore
import Nonstarred.RefinedTailLean.EndpointCount

namespace Erdos272.Nonstarred

open Finset

def progressionGapIndices (a d k : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range (k-1)).filter fun j => (A ∩ Ioo (a+j*d) (a+(j+1)*d)).Nonempty

theorem spoiled_progression_gap_count {A P : Finset ℕ} {a d k : ℕ}
    (hd : 0 < d) (hP : ∀ x, x ∈ P ↔ ∃ i < k, x = a+i*d) :
    (progressionGapIndices a d k A).card ≤ (A \ P).card := by
  classical
  let G := progressionGapIndices a d k A
  have hx (j : ℕ) : ∃ x : ℕ, j ∈ G → x ∈ A ∩ Ioo (a+j*d) (a+(j+1)*d) := by
    by_cases hj : j ∈ G
    · obtain ⟨x,hx⟩ := (mem_filter.mp hj).2
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose x hx using hx
  apply card_le_card_of_injOn x
  · intro j hj
    obtain ⟨hA,ht⟩ := mem_inter.mp (hx j hj)
    obtain ⟨hl,hu⟩ := mem_Ioo.mp ht
    refine mem_sdiff.mpr ⟨hA,?_⟩
    intro hp
    obtain ⟨i,_,hi⟩ := (hP _).mp hp
    have hj : j*d < i*d := by omega
    have hi' : i*d < (j+1)*d := by omega
    have := Nat.lt_of_mul_lt_mul_right hj
    have := Nat.lt_of_mul_lt_mul_right hi'
    omega
  · intro i hi j hj eq
    change x i = x j at eq
    have hi' := mem_Ioo.mp (mem_inter.mp (hx i hi)).2
    have hj' := mem_Ioo.mp (mem_inter.mp (hx j hj)).2
    rcases lt_trichotomy i j with h | h | h
    · have hle := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
      omega
    · exact h
    · have hle := Nat.mul_le_mul_right d (show j+1 ≤ i by omega)
      omega

theorem usable_progression_gap_count {A P : Finset ℕ} {a d k : ℕ}
    (hd : 0 < d) (hP : ∀ x, x ∈ P ↔ ∃ i < k, x = a+i*d) :
    k-1 ≤ ((range (k-1)) \ progressionGapIndices a d k A).card+(A \ P).card := by
  have hs : progressionGapIndices a d k A ⊆ range (k-1) := filter_subset _ _
  have hcount := card_sdiff_add_card_eq_card hs
  rw [card_range] at hcount
  have hb := spoiled_progression_gap_count (A := A) hd hP
  omega

theorem usable_progression_gaps_are_consecutive {A P : Finset ℕ} {a d k j : ℕ}
    (hd : 0 < d) (hsub : P ⊆ A) (hP : ∀ x, x ∈ P ↔ ∃ i < k, x = a+i*d)
    (hj : j ∈ (range (k-1)) \ progressionGapIndices a d k A) :
    a+j*d ∈ A ∧ a+(j+1)*d ∈ A ∧ a+j*d < a+(j+1)*d ∧
      ∀ x ∈ A, a+j*d < x → x < a+(j+1)*d → False := by
  obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
  have ht := mem_range.mp hj₁
  refine ⟨hsub ((hP _).mpr ⟨j,by omega,rfl⟩),
    hsub ((hP _).mpr ⟨j+1,by omega,rfl⟩),by rw [Nat.add_mul]; omega,?_⟩
  intro x hx h₁ h₂
  exact hj₂ (mem_filter.mpr ⟨hj₁,x,mem_inter.mpr ⟨hx,mem_Ioo.mpr ⟨h₁,h₂⟩⟩⟩)

#print axioms spoiled_progression_gap_count
#print axioms usable_progression_gap_count
#print axioms usable_progression_gaps_are_consecutive

end Erdos272.Nonstarred
