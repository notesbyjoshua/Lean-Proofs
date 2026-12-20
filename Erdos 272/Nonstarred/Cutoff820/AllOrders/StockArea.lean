import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

/-- Endpoint coordinates, in units of one step, relative to a shared site. -/
def lengthSlots (A B s : ℕ) :=
  (range A ×ˢ range B).filter (fun p => s ≤ p.1+p.2+1)

/-- The image of (x,y) is the ordered pair (A−1−x, A+y+1−s).
Two disjoint end intervals do not contribute. -/
theorem length_count (A B s : ℕ) (hs : 1 ≤ s) :
    (lengthSlots A B s).card + (A+1-s).choose 2 + (B+1-s).choose 2 ≤
      (A+B+1-s).choose 2 := by
  let U := range (A+B+1-s)
  let L := range (A+1-s)
  let R := Ico A (A+B+1-s)
  let D := L.powersetCard 2 ∪ R.powersetCard 2
  have h₀ : (lengthSlots A B s).card ≤ (U.powersetCard 2 \ D).card := by
    let f := fun p : ℕ × ℕ => ({A-1-p.1,A+p.2+1-s} : Finset ℕ)
    have info (p) (hp : p ∈ lengthSlots A B s) :
        p.1 < A ∧ p.2 < B ∧ s ≤ p.1+p.2+1 ∧ A-1-p.1 < A+p.2+1-s := by
      simp only [lengthSlots,mem_filter,mem_product,mem_range] at hp
      omega
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hx,hy,h,hl⟩ := info p hp
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,card_pair hl.ne⟩,?_⟩
      · simp only [f,U,insert_subset_iff,singleton_subset_iff,mem_range]
        omega
      · intro hd
        rcases mem_union.mp hd with hd|hd
        · have := mem_range.mp ((mem_powersetCard.mp hd).1
            (show A+p.2+1-s ∈ f p by simp [f]))
          omega
        · have := mem_Ico.mp ((mem_powersetCard.mp hd).1
            (show A-1-p.1 ∈ f p by simp [f]))
          omega
    · intro p hp q hq eq
      have h := info p hp
      have g := info q hq
      have h₁ : A-1-p.1 ∈ f q := by rw [← eq]; simp [f]
      have h₂ : A-1-q.1 ∈ f p := by rw [eq]; simp [f]
      have h₃ : A+p.2+1-s ∈ f q := by rw [← eq]; simp [f]
      simp only [f,mem_insert,mem_singleton] at h₁ h₂ h₃
      exact Prod.ext (by omega) (by omega)
  have dis : Disjoint (L.powersetCard 2) (R.powersetCard 2) := by
    apply disjoint_left.mpr
    intro e hl hr
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    have := mem_range.mp (h hx)
    have := mem_Ico.mp ((mem_powersetCard.mp hr).1 hx)
    omega
  have hd : D ⊆ U.powersetCard 2 := union_subset
    (powersetCard_mono (show L ⊆ U by
      intro x hx; have := mem_range.mp hx; exact mem_range.mpr (by omega)))
    (powersetCard_mono (show R ⊆ U by
      intro x hx; exact mem_range.mpr (mem_Ico.mp hx).2))
  have h := Nat.add_le_add_right h₀ D.card
  rw [card_sdiff_add_card_eq_card hd] at h
  unfold D L R U at h
  rw [card_union_of_disjoint dis,card_powersetCard,card_powersetCard,card_powersetCard,
    card_range,card_range,Nat.card_Ico,show A+B+1-s-A = B+1-s by omega] at h
  rwa [Nat.add_assoc]

private theorem round_choose (m : ℕ) :
    (2*m-1)^2 = 8*m.choose 2 + if m = 0 then 0 else 1 := by
  have aux (i : ℕ) : 2*i.choose 2+i=i^2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.choose_succ_succ' i 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
      nlinarith
  cases m with
  | zero => decide
  | succ m =>
    rw [show 2*(m+1)-1 = 2*m+1 by omega]
    rw [if_neg (Nat.succ_ne_zero _)]
    nlinarith only [aux (m+1)]

/-- Eight times the continuous stock bound, including its one-eighth refund. -/
theorem length_area (A B s : ℕ) (hs : 1 ≤ s) :
    8*(lengthSlots A B s).card + (2*A+1-2*s)^2 + (2*B+1-2*s)^2 ≤
      (2*(A+B)+1-2*s)^2 + 1 := by
  have h := length_count A B s hs
  have aux (i : ℕ) := round_choose (i+1-s)
  have hs₁ := aux A
  have hs₂ := aux B
  have hs₃ := aux (A+B)
  have e (i : ℕ) : 2*(i+1-s)-1 = 2*i+1-2*s := by omega
  rw [e] at hs₁ hs₂ hs₃
  by_cases ht : A+B+1-s = 0
  · have h₁ : A+1-s = 0 := by omega
    have h₂ : B+1-s = 0 := by omega
    rw [if_pos h₁] at hs₁
    rw [if_pos h₂] at hs₂
    rw [if_pos ht] at hs₃
    omega
  · rw [if_neg ht] at hs₃
    split at hs₁ <;> split at hs₂ <;> omega

#print axioms length_area
end Erdos272.Nonstarred.Cutoff820.AllOrders
