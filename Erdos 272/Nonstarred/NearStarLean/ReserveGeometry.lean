import Nonstarred.NearStarLean.LineWindows
import Nonstarred.NearStarLean.LineReserve

namespace Erdos272.Nonstarred

open Finset

theorem reserved_endpoints_not_consecutive {n c d a l r b u v : ℕ}
    {F : Finset (Finset ℕ)} {I : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hF : Admissible n F) (hpc : p.1*d ≤ c)
    (hI : ∀ q ∈ I, Icc q.1 q.2 ∈ F)
    (hp : scaledRootedInterval c d p ∈ F)
    (hQ : (c+u*d,c+v*d) ∈ reservedEndpoints a l r b I) :
    u+1 < v := by
  classical
  obtain ⟨_,_,_,q,hq,hu,hv⟩ := mem_filter.mp hQ
  change c+u*d < q.1 at hu
  change q.2 < c+v*d at hv
  have hc : c ∈ scaledRootedInterval c d p := by
    refine mem_image.mpr ⟨p.1,mem_range.mpr (by omega),?_⟩
    omega
  have hne : scaledRootedInterval c d p ≠ Icc q.1 q.2 := by
    intro he
    have h := (mem_Icc.mp (he ▸ hc)).1
    omega
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
    (nonemptyAP_ne_empty (hF.1.1.2 _ hp _ (hI q hq) hne))
  have hxq := mem_Icc.mp (mem_inter.mp hx).2
  obtain ⟨i,_,hxi⟩ := mem_image.mp (mem_inter.mp hx).1
  change c-p.1*d+i*d = x at hxi
  have h₁ : (p.1+u)*d < i*d := by rw [Nat.add_mul]; omega
  have h₂ : i*d < (p.1+v)*d := by rw [Nat.add_mul]; omega
  have hi₁ := Nat.lt_of_mul_lt_mul_right h₁
  have hi₂ := Nat.lt_of_mul_lt_mul_right h₂
  omega


open scoped BigOperators

theorem many_avoider_bound_from_line_catalogues {n c a l r b privatePoints privatePairs : ℕ}
    {F : Finset (Finset ℕ)} {I Z : Finset (ℕ × ℕ)} {K : Finset ℕ}
    {Q : Finset (Finset ℕ)}
    (D : ℕ → Finset (ℕ × ℕ)) (P : ℕ → Finset (ℤ × ℤ)) (reserve : ℕ → ℕ)
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hI : I ⊆ intervalBox a l r b) (hZ : Z ⊆ reservedEndpoints a l r b I)
    (hIZ : Disjoint I Z)
    (havoid : (F.filter fun B => c ∉ B).card ≤ I.card+privatePoints)
    (homit : (l-a)+(b-r)+privatePoints ≤ (omittedPoints n F c).card)
    (hsize : ∀ d ∈ K, ∀ p ∈ D d, 3 ≤ p.1+p.2)
    (hcover : ∀ d ∈ K, lineCovers (D d) (P d))
    (hreserve : ∀ d ∈ K, 0 < reserve d → (D d).card+reserve d ≤ (P d).card)
    (hreserved : (reservedEndpoints a l r b I).card ≤ ∑ d ∈ K, reserve d)
    (hslots : Q ⊆ (noncentralGround n c).powersetCard 2)
    (hforbid : ∀ S ∈ Q, insert c S ∉ F)
    (hDemand : (rootedLarge F c).card ≤ privatePairs + Z.card + ∑ d ∈ K, (D d).card)
    (hSupply : privatePairs + (∑ d ∈ K, (P d).card) +
      (K.filter fun d => (P d).card < (D d).card).card ≤ Q.card) :
    F.card ≤ n.choose 2+1 := by
  have hbudget := line_catalogue_budget D P reserve hsize hcover hreserve
  apply nearStar_bound_from_reserve_budget hF hc hI hZ hIZ havoid homit hslots hforbid
  omega

#print axioms many_avoider_bound_from_line_catalogues
#print axioms reserved_endpoints_not_consecutive

end Erdos272.Nonstarred
