import Nonstarred.OneSidedAllocationLean.ClassSixRectangles
import Nonstarred.OneSidedAllocationLean.PrivateCatalogue

namespace Erdos272.Nonstarred

open Finset

theorem rooted_ap_covers_right_gcd_pair {c x y d : ℕ} {A : Finset ℕ}
    (hd : 0 < d) (hAP : APWithStep A d) (hc : c ∈ A)
    (hy : ∃ z ∈ A, y ≤ z) (hcx : c ≤ x) (hxy : x ≤ y)
    (hg : d ∣ (offsetMagnitude c x).gcd (offsetMagnitude c y)) :
    ({c,x,y} : Finset ℕ) ⊆ A := by
  obtain ⟨a,k,_,hr⟩ := hAP
  obtain ⟨i,hi,hci⟩ := (hr c).mp hc
  obtain ⟨z,hz,hyz⟩ := hy
  obtain ⟨j,hj,hzj⟩ := (hr z).mp hz
  have hca : a ≡ c [MOD d] := (Nat.modEq_iff_dvd' (by omega)).mpr
    (by rw [hci,Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)
  have hx (t : ℕ) (ht₁ : c ≤ t) (ht₂ : t ≤ z) (htd : d ∣ offsetMagnitude c t) : t ∈ A := by
    have hat : a ≡ t [MOD d] := hca.trans ((offset_dvd_iff_modEq.mp htd).symm)
    obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hat
    have hld : d*l ≤ j*d := by omega
    rw [Nat.mul_comm d l] at hld hl
    have hlj := Nat.le_of_mul_le_mul_right hld hd
    exact (hr t).mpr ⟨l,hlj.trans_lt hj,by omega⟩
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with he | he | he
  · exact he.symm ▸ hc
  · exact he.symm ▸ hx x hcx (hxy.trans hyz) (hg.trans (Nat.gcd_dvd_left _ _))
  · exact he.symm ▸ hx y (hcx.trans hxy) hyz (hg.trans (Nat.gcd_dvd_right _ _))

theorem initial_strip_witness_must_start_left {n c x y d : ℕ}
    {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ F) (hd : 0 < d) (hAP : APWithStep A d) (hc : c ∈ A)
    (hy : ∃ z ∈ A, y ≤ z) (hxy : x ≤ y)
    (hg : d ∣ (offsetMagnitude c x).gcd (offsetMagnitude c y))
    (hpriv : ¬ CoveredByRootedAP F c {x,y}) : x < c := by
  by_contra! hcx
  have hcover := rooted_ap_covers_right_gcd_pair hd hAP hc hy hcx hxy hg
  obtain ⟨a,k,hk,hr⟩ := hAP
  exact hpriv ⟨A,hA,⟨a,d,k,hd,hk,hr⟩,
    hcover⟩

theorem class_six_witness_region_cover {c L r R a d : ℕ} {Q : Finset (ℕ × ℕ)}
    (hcL : c ≤ L) (hLr : L ≤ r) (hrR : r ≤ R) (ha : a ≤ c)
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ≠ c ∧ L < p.2 ∧ p.2 ≤ R ∧
      (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d)
    (hleft : ∀ p ∈ Q, p.2 ≤ r → p.1 < c) :
    Q ⊆ (gcdSlots (Icc a c) (Ioc L r) c d ∪
      gcdSlots (Ioc 0 (a-1)) (Ioc L r) c d) ∪
      (gcdSlots (Ioc 0 (c-1) ∪ Ioc c r) (Ioc r R) c d ∪
        ((gcdSlots (Ioc r R) (Ioc r R) c d).filter fun p => p.1 < p.2)) := by
  intro p hp
  obtain ⟨hlo,hord,hne,hpL,hpR,hg⟩ := hQ p hp
  by_cases hy : p.2 ≤ r
  · have hxc := hleft p hp hy
    by_cases hx : a ≤ p.1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx,hxc.le⟩,mem_Ioc.mpr ⟨hpL,hy⟩⟩,hg⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,mem_Ioc.mpr ⟨hpL,hy⟩⟩,hg⟩))
  · have hyy : p.2 ∈ Ioc r R := mem_Ioc.mpr ⟨by omega,hpR⟩
    by_cases hx : r < p.1
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hx,by omega⟩,hyy⟩,hg⟩,hord⟩))
    · have hh : p.1 ∈ Ioc 0 (c-1) ∪ Ioc c r := by
        by_cases hxc : p.1 < c
        · exact mem_union_left _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
        · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hh,hyy⟩,hg⟩))

#print axioms rooted_ap_covers_right_gcd_pair
#print axioms initial_strip_witness_must_start_left
#print axioms class_six_witness_region_cover

end Erdos272.Nonstarred
