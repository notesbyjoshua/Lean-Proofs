import Nonstarred.Cutoff820.AllOrders.FiniteClique

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

variable {n a k t d l r u : ℕ} {A P : Finset ℕ}

theorem long_core_block (hd : 0 < d) (ht : 2 ≤ t) (hk : t ≤ k)
    (hb : block a d k ⊆ Icc 1 n) (hl : 1 ≤ l) (hr : r ≤ n)
    (hs : t*d ≤ (Icc l r).card) (hn : n ≤ (Icc l r).card+(k-t)*d) :
    ∃ y, block y d t ⊆ block a d k ∩ Icc l r := by
  rw [Nat.card_Icc] at hs hn
  have hp := (mem_Icc.mp (hb (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩))).1
  simp only [zero_mul,add_zero] at hp
  have hu := (mem_Icc.mp (hb (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  have htd := Nat.mul_le_mul_right d ht
  have eq : (k-1)*d = (k-t)*d+(t-1)*d := by
    rw [← Nat.add_mul,show k-t+(t-1)=k-1 by omega]
  have et : t*d = (t-1)*d+d := by
    rw [← Nat.succ_mul,show (t-1).succ=t by omega]
  have index : ∃ i ≤ k-t, l ≤ a+i*d ∧ a+i*d+(t-1)*d ≤ r := by
    by_cases h : l ≤ a
    · exact ⟨0,Nat.zero_le _,by simp only [zero_mul,add_zero]; omega,by simp only [zero_mul,add_zero]; omega⟩
    let i := (l-a-1)/d
    have e : i*d ≤ l-a-1 := Nat.div_mul_le_self _ _
    have e' : l-a-1 < (i+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at e'
    refine ⟨i+1,?_,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index
  refine ⟨a+i*d,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hj
  have := Nat.mul_le_mul_right d (show j ≤ t-1 by omega)
  exact mem_inter.mpr ⟨mem_image.mpr ⟨i+j,mem_range.mpr (by omega),by rw [Nat.add_mul,add_assoc]⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩⟩

theorem CoreAt.exterior {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (ha : A ∈ F) (hI : Icc l r ∈ F) (hc : CoreAt A P d u)
    (hk : cliqueWidth d u ≤ k) (hw : block a d k ⊆ P)
    (hl : 1 ≤ l) (hr : r ≤ n) (hs : cliqueWidth d u*d ≤ (Icc l r).card)
    (hn : n ≤ (Icc l r).card+(k-cliqueWidth d u)*d) (hne : A ≠ Icc l r) :
    Disjoint (A \ P) (Icc l r) := by
  have hb : block a d k ⊆ Icc 1 n := fun x hx =>
    mem_Icc.mpr (hF.1.1.1 A ha x (hc.sub (hw hx)))
  obtain ⟨_,h⟩ := long_core_block hc.pos (Nat.le_add_right _ _) hk hb hl hr hs hn
  exact hc.width_excludes (Subset.refl _) (hF.1.1.2 _ ha _ hI hne)
    ((h.trans inter_subset_left).trans hw) (h.trans inter_subset_right)

#print axioms long_core_block
#print axioms CoreAt.exterior
end Erdos272.Nonstarred.Cutoff820.AllOrders
