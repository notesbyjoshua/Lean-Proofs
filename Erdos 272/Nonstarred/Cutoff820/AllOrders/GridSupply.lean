import Nonstarred.Cutoff820.AllOrders.Completion
import Nonstarred.NearStarLean.ThickSupply
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

def safe (w : ℕ) (z : ℤ × ℤ) : Prop :=
  0 < z.1 → z.1 < w → (w : ℤ) ≤ z.2 → z.2 = z.1 + 1

open scoped Classical in
noncomputable def usable (w : ℕ) (P : Finset (ℤ × ℤ)) := P.filter (safe w)

theorem side_spec {a : ℕ} {p : ℕ × ℕ} (h : p ∈ side a) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a ∧
    PrimitiveBadSlot ((p.1 : ℤ), (p.2 : ℤ)) ∧
    PrimitiveBadSlot (-(p.2 : ℤ), -(p.1 : ℤ)) := by
  obtain ⟨hne,h⟩ := mem_erase.mp h
  obtain ⟨h,hl⟩ := mem_filter.mp h
  obtain ⟨h,hc⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have hp := (mem_Ioc.mp hx).1
  have hb := (mem_Ioc.mp hy).2
  have he : p.2 ≠ 2*p.1 := by
    intro he
    have hd := Nat.dvd_gcd (dvd_refl p.1) (show p.1 ∣ p.2 by rw [he]; simp)
    rw [show Nat.gcd p.1 p.2 = 1 from hc] at hd
    have hh := Nat.dvd_one.mp hd
    exact hne (Prod.ext hh (by omega))
  refine ⟨hp,hl,hb,?_⟩
  simp only [PrimitiveBadSlot,Int.natAbs_neg,Int.natAbs_natCast]
  exact ⟨⟨by omega,by omega,by omega,hc,by omega,by omega,by omega⟩,
    ⟨by omega,by omega,by omega,hc.symm,by omega,by omega,by omega⟩⟩

theorem positive_safe {b w : ℕ} {p : ℕ × ℕ} (h : p ∈ positivePairs b w) :
    safe w ((p.1 : ℤ),(p.2 : ℤ)) := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp h
  obtain ⟨hp,hl,hb,_⟩ := side_spec hs
  have hc := (mem_filter.mp (mem_filter.mp (mem_erase.mp hs).2).1).2
  intro _ h₁ h₂
  change (p.1 : ℤ) < w at h₁
  change (w : ℤ) ≤ p.2 at h₂
  change (p.2 : ℤ) = p.1 + 1
  by_contra he
  apply hn
  refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨hp,by omega⟩,mem_Ioc.mpr ⟨by omega,hb⟩⟩,hc⟩⟩
  intro heq
  subst p
  simp only at he h₁
  omega

theorem grid_supply {a b w : ℕ} {G : Grid} {P : Finset (ℤ × ℤ)}
    (ha : ∃ y, (a,y) ∈ G) (hb : ∃ x, (x,b) ∈ G) (hc : lineCovers G P) :
    actual a b w G ≤ (usable w P).card := by
  classical
  let U := usable w P
  let L := U.filter (fun z => z.2 < 0)
  let R := U.filter (fun z => 0 < z.1 ∧ 0 < z.2)
  let M := U.filter (fun z => z.1 < 0 ∧ 0 < z.2)
  obtain ⟨y,hy⟩ := ha
  obtain ⟨x,hx⟩ := hb
  have hL : (side a).card ≤ L.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (-(p.2 : ℤ),-(p.1 : ℤ)))
    · intro p hp
      obtain ⟨h₁,h₂,h₃,_,hs⟩ := side_spec hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc _ hy _ hs ?_ ?_,?_⟩,?_⟩ <;>
        simp only [safe] <;> omega
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      simp only [Prod.mk.injEq,neg_inj,Int.ofNat_inj] at h ⊢
      exact h.symm
  have hR : (positivePairs b w).card ≤ R.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1 : ℤ),(p.2 : ℤ)))
    · intro p hp
      obtain ⟨h₁,h₂,h₃,hs,_⟩ := side_spec (mem_sdiff.mp hp).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc _ hx _ hs ?_ ?_,positive_safe hp⟩,?_⟩ <;>
        simp only <;> omega
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      simpa using h
  have hM : (touched a b G).card ≤ M.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (-(p.1 : ℤ),(p.2 : ℤ)))
    · intro p hp
      obtain ⟨hm,q,hq,h₁,h₂⟩ := mem_filter.mp hp
      obtain ⟨hne,hm⟩ := mem_erase.mp hm
      obtain ⟨hh,hco⟩ := mem_filter.mp hm
      obtain ⟨h₃,h₄⟩ := mem_product.mp hh
      have hi := (mem_Ioc.mp h₃).1
      have hj := (mem_Ioc.mp h₄).1
      have he : p.1 ≠ p.2 := by
        intro eq
        have h : Nat.gcd p.1 p.2 = 1 := hco
        rw [eq,Nat.gcd_self] at h
        exact hne (Prod.ext (eq.trans h) h)
      have hs : PrimitiveBadSlot (-(p.1 : ℤ),(p.2 : ℤ)) := by
        simp only [PrimitiveBadSlot,Int.natAbs_neg,Int.natAbs_natCast]
        exact ⟨by omega,by omega,by omega,hco,by omega,by omega,by omega⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc _ hq _ hs ?_ ?_,?_⟩,?_⟩ <;>
        simp only [safe] <;> omega
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      simpa using h
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (mem_filter.mp hz).2.asymm (mem_filter.mp hz').2.2
  have hd' : Disjoint (L ∪ R) M := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz'
    rcases mem_union.mp hz with h|h
    · exact h₂.asymm (mem_filter.mp h).2
    · exact h₁.asymm (mem_filter.mp h).2.1
  have hu : (L ∪ R) ∪ M ⊆ U := union_subset
    (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h := card_le_card hu
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd] at h
  exact (Nat.add_le_add (Nat.add_le_add hL hR) hM).trans h

#print axioms grid_supply
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
