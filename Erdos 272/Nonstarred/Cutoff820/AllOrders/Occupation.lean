import Nonstarred.Cutoff820.AllOrders.OrdinaryTriples
import Nonstarred.Cutoff820.AllOrders.HighOmitter

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical
variable {F C : Finset (Finset ℕ)} {n : ℕ}

theorem interval_ap {A : Finset ℕ} (hF : Admissible n F) (ha : A ∈ ordinaryRows F) :
    NonemptyAP A := by
  obtain ⟨ha,x,y,rfl⟩ := mem_filter.mp ha
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (hF.1.2 _ ha)
  have := mem_Icc.mp hz
  refine ⟨x,1,y+1-x,by decide,by omega,?_⟩
  intro i
  simp only [mem_Icc,mul_one]
  constructor
  · intro hi
    exact ⟨i-x,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    omega

/-- Count all interval triples directly against the intrinsic stock.
This avoids rounding an additional midpoint correction. -/
theorem disjoint_stock (hF : Admissible n F) (hc : C ⊆ F) :
    (∑ A ∈ C, (intrinsic A).card) + (intervalTriples F).card ≤ n.choose 3 := by
  let U := (Icc 1 n).powersetCard 3
  have ground (A) (ha : A ∈ F) : A ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (hF.1.1.1 _ ha x hx)
  have hi : intervalTriples F ⊆ U := by
    intro t ht
    obtain ⟨A,ha,ht⟩ := mem_biUnion.mp ht
    exact powersetCard_mono (ground A (mem_filter.mp ha).1) ht
  have h : (C.sigma intrinsic).card ≤ (U \ intervalTriples F).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, Finset ℕ => p.2)
    · rintro ⟨A,t⟩ hp
      obtain ⟨ha,ht⟩ := mem_sigma.mp hp
      obtain ⟨hs,hn⟩ := mem_filter.mp ht
      refine mem_sdiff.mpr ⟨powersetCard_mono (ground _ (hc ha)) hs,?_⟩
      intro he
      obtain ⟨P,hp,hsub⟩ := mem_biUnion.mp he
      have eq : A = P := intrinsic_private hF (hc ha) (mem_filter.mp hp).1 ht
        (mem_powersetCard.mp hsub).1
      exact hn _ (le_of_eq eq.symm) (interval_ap hF hp) (mem_powersetCard.mp hsub).1
    · rintro ⟨A,t⟩ hp ⟨B,u⟩ hq he
      change t = u at he
      subst u
      obtain ⟨ha,ht⟩ := mem_sigma.mp hp
      obtain ⟨hb,hu⟩ := mem_sigma.mp hq
      have eq := intrinsic_private hF (hc ha) (hc hb) ht (mem_powersetCard.mp (mem_filter.mp hu).1).1
      change A = B at eq
      subst B
      rfl
  rw [card_sigma] at h
  have h' := Nat.add_le_add_right h (intervalTriples F).card
  rw [card_sdiff_add_card_eq_card hi] at h'
  unfold U at h'
  rwa [card_powersetCard,Nat.card_Icc,Nat.add_sub_cancel] at h'

theorem occupied_estimate (hF : Admissible n F) (hc : C ⊆ F) (u : ℕ) :
    12*(∑ A ∈ C, (intrinsic A).card) + 12*u*(ordinaryRows F).card ≤
      12*n.choose 3 + (u+1)^3 + 12*u*n + 2*n := by
  obtain ⟨p,hp,hpiv⟩ := span_pivot hF
  have hi (A) (ha : A ∈ ordinaryRows F) : p ∈ A := by
    obtain ⟨ha,x,y,rfl⟩ := mem_filter.mp ha
    obtain ⟨i,hi,j,hj,hl,hu⟩ := hpiv _ ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hl,hu.trans (mem_Icc.mp hj).2⟩
  have h := interval_coverage hp hF hi u
  have hh := disjoint_stock hF hc
  omega

#print axioms disjoint_stock
#print axioms occupied_estimate
end Erdos272.Nonstarred.Cutoff820.AllOrders
