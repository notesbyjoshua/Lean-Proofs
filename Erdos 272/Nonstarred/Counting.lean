import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

namespace Erdos272.Nonstarred

open Finset

theorem twice_count_rectangle_le_sum_squares {α : Type*} [DecidableEq α]
    (p : α × α → Prop) [DecidablePred p]
    (hsymm : ∀ a b, p (a, b) ↔ p (b, a)) {S T : Finset α} (hST : S ⊆ T) :
    2 * ((S ×ˢ T).filter p).card ≤
      ((S ×ˢ S).filter p).card + ((T ×ˢ T).filter p).card := by
  let D := T \ S
  let A := (S ×ˢ S).filter p
  let L := (S ×ˢ D).filter p
  let R := (D ×ˢ S).filter p
  have hLR : L.card = R.card := by
    refine card_bij' (fun a _ => a.swap) (fun a _ => a.swap) ?_ ?_ (by simp) (by simp)
    · rintro ⟨a,b⟩ h
      simp only [L, mem_filter, mem_product] at h
      simpa [R, and_comm, hsymm a b] using h
    · rintro ⟨a,b⟩ h
      simp only [R, mem_filter, mem_product] at h
      simpa [L, and_comm, hsymm a b] using h
  have he : (S ×ˢ T).filter p = A ∪ L := by
    ext x
    simp only [A, L, D, mem_filter, mem_product, mem_union, mem_sdiff]
    constructor
    · rintro ⟨⟨hx, hy⟩, hp⟩
      by_cases hy' : x.2 ∈ S
      · exact Or.inl ⟨⟨hx, hy'⟩, hp⟩
      · exact Or.inr ⟨⟨hx, hy, hy'⟩, hp⟩
    · rintro (⟨⟨hx, hy⟩, hp⟩ | ⟨⟨hx, hy, _⟩, hp⟩)
      · exact ⟨⟨hx, hST hy⟩, hp⟩
      · exact ⟨⟨hx, hy⟩, hp⟩
  have hd₁ : Disjoint A L := by
    simp only [disjoint_left, A, L, D, mem_filter, mem_product, mem_sdiff]
    tauto
  have hd₂ : Disjoint (A ∪ L) R := by
    simp only [disjoint_left, A, L, R, D, mem_union, mem_filter, mem_product, mem_sdiff]
    tauto
  have hsub : (A ∪ L) ∪ R ⊆ (T ×ˢ T).filter p := by
    intro a ha
    simp only [A, L, R, D, mem_union, mem_filter, mem_product, mem_sdiff] at ha ⊢
    rcases ha with (⟨⟨h₁,h₂⟩,hp⟩ | ⟨⟨h₁,h₂,_⟩,hp⟩) | ⟨⟨⟨h₁,_⟩,h₂⟩,hp⟩
    · exact ⟨⟨hST h₁,hST h₂⟩,hp⟩
    · exact ⟨⟨hST h₁,h₂⟩,hp⟩
    · exact ⟨⟨h₁,hST h₂⟩,hp⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd₂, card_union_of_disjoint hd₁, ← hLR] at hc
  rw [he, card_union_of_disjoint hd₁]
  change 2 * (A.card + L.card) ≤ A.card + ((T ×ˢ T).filter p).card
  omega

theorem quadratic_deficit (a b alpha : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : alpha ≤ 33/20) :
    (a^2 + b^2)/40 ≤ a^2/2 + b^2/4 - (alpha - 1)*a*b := by
  have hab := mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) ha) hb
  nlinarith [sq_nonneg (3*a - 2*b), sq_nonneg (a - b)]

theorem reserved_pair_capacity_arithmetic (t M : ℝ) (hM : 5*t+1 ≤ M)
    (ht : t = 1 ∨ 3 ≤ t ∨ (t = 2 ∧ 12 ≤ M)) :
    (t+1)*(M+1+t/2)-5 ≤ (M^2+2*M)/4-2 := by
  rcases ht with rfl | ht | ⟨rfl, h₁₂⟩
  · have h := mul_nonneg (show 0 ≤ M-6 by linarith) (show 0 ≤ M by linarith)
    nlinarith
  · have h := mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M+t-1 by linarith)
    have h' := mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ 3*t-7 by linarith)
    nlinarith
  · have h := mul_nonneg (show 0 ≤ M-12 by linarith) (show 0 ≤ M+2 by linarith)
    nlinarith

theorem cancellation {f r N u q p s x : ℕ}
    (hroot : f + u + q ≤ N + p) (havoid : r ≤ q + s + x + 1)
    (homit : s + x + p ≤ u) : f + r ≤ N + 1 := by omega

#print axioms twice_count_rectangle_le_sum_squares
#print axioms quadratic_deficit
#print axioms reserved_pair_capacity_arithmetic
#print axioms cancellation

end Erdos272.Nonstarred
