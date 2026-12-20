import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Erdos272.Nonstarred.Cutoff820
open Finset

/-- Strictly enclosing pairs in the support [L,R] of the actual intervals I. -/
def enclosingPairs (L R : ℕ) (I : Finset (ℕ × ℕ)) :=
  ((Icc L R) ×ˢ (Icc L R)).filter (fun p => ∃ q ∈ I, p.1 < q.1 ∧ q.2 < p.2)

/-- The second part of O'Keefe 6.3. H is any set of absent intervals
whose endpoints strictly enclose an actual interval. [a,b] is common. -/
theorem interval_allowance {L R a b : ℕ} {I H : Finset (ℕ × ℕ)}
    (hla : L ≤ a) (hab : a ≤ b) (hbr : b ≤ R)
    (hi : ∀ p ∈ I, L ≤ p.1 ∧ p.1 ≤ a ∧ b ≤ p.2 ∧ p.2 ≤ R)
    (hh : H ⊆ enclosingPairs L R I) (hdis : Disjoint I H) :
    I.card + H.card ≤ (enclosingPairs L R I).card + 1 + (R-L) - (b-a) := by
  classical
  let U := I ∪ H
  let J := U.filter (fun p => L < p.1 ∧ p.2 < R)
  have data (p) (hp : p ∈ U) :
      (L ≤ p.1 ∧ p.1 ≤ a ∧ b ≤ p.2 ∧ p.2 ≤ R) ∧
      ∃ q ∈ I, p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
    rcases mem_union.mp hp with h|h
    · exact ⟨hi p h,p,h,le_rfl,le_rfl⟩
    obtain ⟨hs,q,hq,hx,hy⟩ := mem_filter.mp (hh h)
    obtain ⟨hl,hr⟩ := mem_product.mp hs
    obtain ⟨_,hq1,hq2,_⟩ := hi q hq
    exact ⟨⟨(mem_Icc.mp hl).1,by omega,by omega,(mem_Icc.mp hr).2⟩,q,hq,hx.le,hy.le⟩
  have hj : J.card ≤ (enclosingPairs L R I).card := by
    apply card_le_card_of_injOn (fun p => (p.1-1,p.2+1))
    · intro p hp
      obtain ⟨hu,hx,hy⟩ := mem_filter.mp hp
      obtain ⟨⟨_,hp1,hp2,_⟩,q,hq,hq1,hq2⟩ := data p hu
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,
        mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩,q,hq,by dsimp; omega,by dsimp; omega⟩
    · intro p hp q hq he
      obtain ⟨_,hx,_⟩ := mem_filter.mp hp
      obtain ⟨_,hy,_⟩ := mem_filter.mp hq
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (by omega) (by omega)
  let A := ({L} : Finset ℕ) ×ˢ Icc b R
  let B := Ioc L a ×ˢ ({R} : Finset ℕ)
  have hs : U ⊆ J ∪ A ∪ B := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := (data p hp).1
    by_cases h : p.1 = L
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_singleton.mpr h,mem_Icc.mpr ⟨h3,h4⟩⟩))
    by_cases e : p.2 = R
    · exact mem_union_right _ (mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,h2⟩,mem_singleton.mpr e⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,by omega,by omega⟩))
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  unfold U at hc
  rw [card_union_of_disjoint hdis] at hc
  simp only [A,B,card_product,card_singleton,Nat.card_Icc,Nat.card_Ioc,one_mul,mul_one] at hc
  omega

#print axioms interval_allowance
end Erdos272.Nonstarred.Cutoff820
