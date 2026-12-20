import Nonstarred.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

noncomputable def available (n : ℕ) :=
  ((Icc 1 n).powersetCard 3).filter (fun t => ¬NonemptyAP t)

private def lo (p : ℕ × ℕ) := if p.1 ≤ p.2 then 2*p.1+1 else 2*p.2+2
private def hi (p : ℕ × ℕ) := if p.1 ≤ p.2 then 2*p.2+3 else 2*p.1+2
private def three (p : ℕ × ℕ) : Finset ℕ :=
  {lo p,p.1+p.2+2,hi p}

private theorem triple_info (p : ℕ × ℕ) :
    lo p < p.1+p.2+2 ∧ p.1+p.2+2 < hi p ∧ lo p + hi p = 2*(p.1+p.2+2) ∧ 1 ≤ lo p := by
  unfold lo hi
  split <;> omega

private theorem three_ap (p : ℕ × ℕ) : NonemptyAP (three p) := by
  obtain ⟨hl,hr,he,_⟩ := triple_info p
  let d := p.1+p.2+2-lo p
  have h₁ : lo p + 1*d = p.1+p.2+2 := by unfold d; omega
  have h₂ : lo p + 2*d = hi p := by unfold d; omega
  refine ⟨lo p,d,3,by unfold d; omega,by decide,?_⟩
  intro t
  simp only [three,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨1,by decide,h₁.symm⟩
    · exact ⟨2,by decide,h₂.symm⟩
  · rintro ⟨i,hi',rfl⟩
    interval_cases i
    · simp
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr h₂)

private theorem three_inj : Function.Injective three := by
  have bounds (p q) (he : three p = three q) : lo q ≤ lo p ∧ hi p ≤ hi q := by
    have a : lo p ∈ three q := by rw [← he]; simp [three]
    have b : hi p ∈ three q := by rw [← he]; simp [three]
    simp only [three,mem_insert,mem_singleton] at a b
    obtain ⟨h₁,h₂,_⟩ := triple_info q
    omega
  intro p q he
  obtain ⟨a,b⟩ := bounds p q he
  obtain ⟨c,d⟩ := bounds q p he.symm
  simp only [lo,hi] at a b c d
  split_ifs at a b c d <;> apply Prod.ext <;> omega

theorem available_bound (n : ℕ) :
    (available n).card + (n-1)^2/4 ≤ n.choose 3 := by
  let R := range (n/2) ×ˢ range ((n-1)/2)
  let T := (Icc 1 n).powersetCard 3
  have sub : R.image three ⊆ T \ available n := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b⟩ := mem_product.mp hp
    have h₁ := mem_range.mp a
    have h₂ := mem_range.mp b
    have h₃ : hi p ≤ n := by unfold hi; split <;> omega
    obtain ⟨hl,hr,_,hp'⟩ := triple_info p
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      fun h => (mem_filter.mp h).2 (three_ap p)⟩
    · intro x hx
      simp only [three,mem_insert,mem_singleton] at hx
      apply mem_Icc.mpr
      omega
    · unfold three
      rw [card_insert_of_not_mem (by simp [hl.ne,(hl.trans hr).ne]),card_pair hr.ne]
  have h := card_le_card sub
  have e := card_sdiff_add_card_eq_card (show available n ⊆ T from filter_subset _ _)
  rw [card_image_of_injective _ three_inj,show R.card = (n/2)*((n-1)/2) by
    simp [R,card_product]] at h
  have ht : T.card = n.choose 3 := by
    unfold T
    rw [card_powersetCard,Nat.card_Icc,Nat.add_sub_cancel]
  have hm : (n-1)^2/4 ≤ (n/2)*((n-1)/2) := by
    let k := n/2
    rcases show n = 2*k ∨ n = 2*k+1 by unfold k; omega with hn|hn
    · by_cases hk : k = 0
      · have : n = 0 := by omega
        simp [this]
      rw [show n/2 = k from rfl,show (n-1)/2 = k-1 by omega]
      have hh : n-1 = 2*(k-1)+1 := by omega
      have he' : (n-1)^2 = 4*(k*(k-1))+1 := by
        rw [hh]
        nlinarith [show k-1+1 = k by omega]
      omega
    · rw [show n/2 = k from rfl,show (n-1)/2 = k by omega]
      have he' : (n-1)^2 = 4*(k*k) := by
        rw [show n-1 = 2*k by omega]
        ring
      omega
  omega

#print axioms available_bound
end Erdos272.Nonstarred.Cutoff820.AllOrders
