import Nonstarred.NearStarLean.ThickSupply
import Nonstarred.NearStarLean.Reserved
import Nonstarred.SharperNearStar
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos272.Nonstarred

open Finset

private def thinReserveSlot (p : ℕ × ℕ) : ℤ × ℤ :=
  if p.1 = 0 then ((p.2 : ℤ)-1,p.2) else (-1,p.2)

theorem thin_line_reserve_capacity {D : Finset (ℕ × ℕ)} {P Q : Finset (ℤ × ℤ)}
    (hD : ∀ p ∈ D, 3 ≤ p.1+p.2 ∧ p.1 ≤ 1)
    (hP : lineCovers D P) (hQP : Q ⊆ P)
    (hQ : ∀ p ∈ Q, 0 < p.1 ∧ p.1+1 < p.2) :
    D.card+Q.card ≤ P.card := by
  have hcount := card_le_card_of_injOn thinReserveSlot (s := D) (t := P \ Q) (by
    intro p hp
    obtain ⟨hs,hl⟩ := hD p hp
    by_cases hz : p.1 = 0
    · have hr : 3 ≤ p.2 := by omega
      have hcop : Nat.Coprime (p.2-1) p.2 := by
        obtain ⟨k,hk⟩ : ∃ k, p.2 = k+1 := ⟨p.2-1,by omega⟩
        rw [hk, Nat.add_sub_cancel]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      have hcast : ((p.2 : ℤ)-1).natAbs = p.2-1 := by
        have he : (p.2 : ℤ)-1 = ((p.2-1 : ℕ) : ℤ) := by omega
        rw [he,Int.natAbs_natCast]
      refine mem_sdiff.mpr ⟨hP p hp _ ?_ ?_ ?_,?_⟩
      · simp only [thinReserveSlot,hz,if_true,PrimitiveBadSlot,hcast,Int.natAbs_natCast]
        exact ⟨by omega,by omega,by omega,hcop,by omega,by omega,by omega⟩
      · simp [thinReserveSlot,hz]; omega
      · simp [thinReserveSlot,hz]
      · intro h
        have hh := (hQ _ h).2
        simp [thinReserveSlot,hz] at hh
    · have h₁ : p.1 = 1 := by omega
      have hr : 2 ≤ p.2 := by omega
      refine mem_sdiff.mpr ⟨hP p hp _ ?_ ?_ ?_,?_⟩
      · simp [thinReserveSlot,hz,PrimitiveBadSlot,Nat.Coprime]
        omega
      · simp [thinReserveSlot,h₁]
      · simp [thinReserveSlot,hz]
      · intro h
        have hh := (hQ _ h).1
        simp [thinReserveSlot,hz] at hh) (by
    intro p hp q hq he
    have ⟨hpS,hpL⟩ := hD p hp
    have ⟨hqS,hqL⟩ := hD q hq
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    apply Prod.ext
    · by_cases hpz : p.1 = 0 <;> by_cases hqz : q.1 = 0 <;>
        simp [thinReserveSlot,hpz,hqz] at he₁ he₂ <;> omega
    · by_cases hpz : p.1 = 0 <;> by_cases hqz : q.1 = 0 <;>
        simp [thinReserveSlot,hpz,hqz] at he₂ <;> omega)
  have hsum := card_sdiff_add_card_eq_card hQP
  omega

theorem triangular_reserve_count {t : ℕ} {Q : Finset (ℕ × ℕ)}
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1+p.2 ≤ t+1) :
    Q.card ≤ (t+1).choose 2 := by
  have h := card_le_card_of_injOn
    (fun p : ℕ × ℕ => ({p.1-1,t+1-p.2} : Finset ℕ))
    (s := Q) (t := (range (t+1)).powersetCard 2) (by
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := hQ p hp
      change ({p.1-1,t+1-p.2} : Finset ℕ) ∈ (range (t+1)).powersetCard 2
      refine mem_powersetCard.mpr ⟨?_,card_pair (by omega)⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)) (by
      intro p hp q hq he
      obtain ⟨hp₁,hp₂,hp₃⟩ := hQ p hp
      obtain ⟨hq₁,hq₂,hq₃⟩ := hQ q hq
      change ({p.1-1,t+1-p.2} : Finset ℕ) = {q.1-1,t+1-q.2} at he
      have hx : p.1-1 ∈ ({q.1-1,t+1-q.2} : Finset ℕ) :=
        he ▸ mem_insert_self _ _
      have hy : q.1-1 ∈ ({p.1-1,t+1-p.2} : Finset ℕ) :=
        he.symm ▸ mem_insert_self _ _
      have hz : t+1-p.2 ∈ ({q.1-1,t+1-q.2} : Finset ℕ) :=
        he ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at hx hy hz
      exact Prod.ext (by omega) (by omega))
  simpa using h


theorem reserved_line_pair_count {n c h d : ℕ} {Q : Finset (ℕ × ℕ)} (hd : 0 < d)
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ c+p.2*d ≤ n ∧
      (n-h)+1+p.1*d ≤ p.2*d) :
    Q.card ≤ ((h-1)/d+1).choose 2 := by
  let M := (n-c)/d
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1,M+1-p.2)
  have hM : M*d ≤ n-c := Nat.div_mul_le_self _ _
  have hb (p : ℕ × ℕ) (hp : p ∈ Q) : p.2 ≤ M := by
    have hh := (hQ p hp).2.1
    exact (Nat.le_div_iff_mul_le hd).2 (by omega)
  have hcard : (Q.image f).card = Q.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [f] at h₁ h₂
    have hx' := hb x hx
    have hy' := hb y hy
    exact Prod.ext h₁ (by omega)
  rw [← hcard]
  apply triangular_reserve_count
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,_,h₃⟩ := hQ q hq
  have hh := hb q hq
  have hmul : (q.1+(M-q.2))*d ≤ h-1 := by
    rw [Nat.add_mul, Nat.sub_mul]
    have hle := Nat.mul_le_mul_right d hh
    omega
  have hlim := (Nat.le_div_iff_mul_le hd).2 hmul
  dsimp [f]
  omega


theorem actual_reserved_line_pair_count {n c h d a l r b : ℕ}
    {I Q : Finset (ℕ × ℕ)} (hd : 0 < d) (hbn : b ≤ n)
    (hI : ∀ p ∈ I, p.1 ≤ p.2 ∧ n ≤ (Icc p.1 p.2).card+h)
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧
      (c+p.1*d,c+p.2*d) ∈ reservedEndpoints a l r b I) :
    Q.card ≤ ((h-1)/d+1).choose 2 := by
  classical
  apply reserved_line_pair_count (n := n) (c := c) (h := h) hd
  intro p hp
  obtain ⟨hpos,hpR⟩ := hQ p hp
  obtain ⟨hpBox,_,_,q,hq,hl,hr⟩ := mem_filter.mp hpR
  have hn := (mem_Icc.mp (mem_product.mp hpBox).2).2
  obtain ⟨hqq,hs⟩ := hI q hq
  rw [Nat.card_Icc] at hs
  change c+p.1*d < q.1 at hl
  change q.2 < c+p.2*d at hr
  change c+p.2*d ≤ b at hn
  exact ⟨hpos,hn.trans hbn,by omega⟩

theorem thick_line_capacity_of_actual_reserves {n c h d a l r b L R : ℕ}
    {I Q D : Finset (ℕ × ℕ)} {P : Finset (ℤ × ℤ)}
    (hd : 0 < d) (hbn : b ≤ n) (hh : h ≤ n) (hn : 10*h ≤ 3*n+2)
    (hL : 2 ≤ L) (hR : 2 ≤ R) (hld : L ≤ (h-1)/d)
    (hQ : Q.Nonempty)
    (hI : ∀ p ∈ I, p.1 ≤ p.2 ∧ n ≤ (Icc p.1 p.2).card+h)
    (hcoords : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.2 ≤ R ∧
      (c+p.1*d,c+p.2*d) ∈ reservedEndpoints a l r b I)
    (hsize : ∀ p ∈ D, 3 ≤ p.1+p.2)
    (hbox : ∀ p ∈ D, p.1 ≤ L ∧ p.2 ≤ R)
    (hleft : ∃ p ∈ D, p.1 = L) (hright : ∃ p ∈ D, p.2 = R)
    (hcover : lineCovers D P) :
    D.card+Q.card ≤ P.card := by
  have hq := actual_reserved_line_pair_count hd hbn hI (fun p hp =>
    ⟨(hcoords p hp).1,(hcoords p hp).2.2⟩)
  obtain ⟨p,hp⟩ := hQ
  obtain ⟨hp₁,hp₂,hpR⟩ := hcoords p hp
  classical
  obtain ⟨_,_,_,q,hqi,hl,hr⟩ := mem_filter.mp hpR
  obtain ⟨hqq,hqsize⟩ := hI q hqi
  rw [Nat.card_Icc] at hqsize
  change c+p.1*d < q.1 at hl
  change q.2 < c+p.2*d at hr
  have hv : n-h < p.2*d := by omega
  have hle := Nat.mul_le_mul_right d hp₂
  have htr := near_star_capacity_extents rfl hv hh hle hn
  apply thick_line_reserve_capacity hL hR hld htr hsize hbox hleft hright hcover
  rw [Nat.choose_two_right] at hq
  have hpred : (h-1)/d+1-1 = (h-1)/d := Nat.add_sub_cancel _ _
  rw [hpred, Nat.mul_comm ((h-1)/d+1)] at hq
  omega

#print axioms actual_reserved_line_pair_count
#print axioms thick_line_capacity_of_actual_reserves
#print axioms reserved_line_pair_count
#print axioms thin_line_reserve_capacity
#print axioms triangular_reserve_count

end Erdos272.Nonstarred
