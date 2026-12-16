import Nonstarred.OneSidedAllocationLean.ClassSixBound

namespace Erdos272.Nonstarred

open Finset

theorem class_six_empty_ap_bound {n c L R d : ℕ} {Q : Finset (ℕ × ℕ)}
    (hc : 1 ≤ c) (hcL : c ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (hd : 0 < d) (hdn : d ≤ n-1)
    (hQ : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ≠ c ∧ L < p.2 ∧ p.2 ≤ R ∧
      (offsetMagnitude c p.1).gcd (offsetMagnitude c p.2) = d) :
    let s := (R : ℝ)-L
    let M := (n-1)/d
    (Q.card : ℝ) ≤ (s*(R : ℝ)-s^2/2)/(mixedAlpha*(d : ℝ)^2)+
      ((n : ℝ)/d)*(3*(harmonic M : ℝ)+7) := by
  dsimp only
  let s := (R : ℝ)-L
  let M := (n-1)/d
  let H := (harmonic M : ℝ)
  let δ := (d : ℝ)
  let C := gcdSlots (Ioc 0 (c-1) ∪ Ioc c L) (Ioc L R) c d
  let D := (gcdSlots (Ioc L R) (Ioc L R) c d).filter fun p => p.1 < p.2
  have hcover : Q ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hlo,hlt,hne,hL,hR,hg⟩ := hQ p hp
    have ht := mem_Ioc.mpr ⟨hL,hR⟩
    by_cases hl : p.1 ≤ L
    · have hs : p.1 ∈ Ioc 0 (c-1) ∪ Ioc c L := by
        rw [mem_union,mem_Ioc,mem_Ioc]
        omega
      exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,hg⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ht⟩,hg⟩,hlt⟩)
  have hcards : (Q.card : ℝ) ≤ (C.card : ℝ)+D.card := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le C D)
  have hs : 0 ≤ s := sub_nonneg.mpr (by exact_mod_cast hLR)
  have hd' : 0 < δ := by dsimp [δ]; exact_mod_cast hd
  have hmN : 0 < M := Nat.div_pos hdn hd
  have hm : 0 < (M : ℝ) := by exact_mod_cast hmN
  have hnM : (n : ℝ) ≤ 2*δ*M := by
    have hx := Nat.mul_le_mul_left d (show 1 ≤ M from hmN)
    have hrem := Nat.mod_lt (n-1) hd
    have hdiv := Nat.mod_add_div (n-1) d
    change (n-1)%d+d*M = n-1 at hdiv
    have hN : n ≤ 2*(d*M) := by rw [two_mul]; omega
    dsimp only [δ]
    exact_mod_cast (show n ≤ 2*d*M by simpa only [Nat.mul_assoc] using hN)
  have hmup : (M : ℝ) ≤ (n : ℝ)/δ := by
    apply (le_div_iff₀ hd').mpr
    dsimp only [M,δ]
    exact_mod_cast (Nat.div_mul_le_self (n-1) d).trans (Nat.sub_le n 1)
  have hH : 1 ≤ H := by
    have hsub : ({1} : Finset ℕ) ⊆ Icc 1 M := by
      intro x hx
      obtain rfl := mem_singleton.mp hx
      exact mem_Icc.mpr ⟨le_rfl,hmN⟩
    have h : (∑ j ∈ ({1} : Finset ℕ), ((j : ℚ)⁻¹)) ≤
        ∑ j ∈ Icc 1 M, ((j : ℚ)⁻¹) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hq : (1 : ℚ) ≤ harmonic M := by
      simpa only [harmonic_eq_sum_Icc,sum_singleton,Nat.cast_one,inv_one] using h
    dsimp only [H]
    exact_mod_cast hq
  have hc' : c ∈ Icc 1 n := mem_Icc.mpr ⟨hc,by omega⟩
  have hG : Ioc L R ⊆ noncentralGround n c := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hdis : Disjoint (Ioc 0 (c-1)) (Ioc c L) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Ioc.mp hx).2
    have := (mem_Ioc.mp hy).1
    omega
  have hw := class_six_split_rectangle hc' hd hdn hLR (Nat.zero_le (c-1)) hcL hdis hG
  dsimp only at hw
  have hswap : C.card =
      (gcdSlots (Ioc L R) (Ioc 0 (c-1) ∪ Ioc c L) c d).card := gcd_slots_swap_card _ _ _ _
  rw [← hswap] at hw
  simp only [Nat.cast_zero,sub_zero] at hw
  let t := (((c-1 : ℕ) : ℝ))+((L : ℝ)-c)
  have htl : t ≤ L := by
    have hc' : (((c-1 : ℕ) : ℝ)) ≤ c := by exact_mod_cast Nat.sub_le c 1
    dsimp [t]
    linarith only [hc']
  have hx : (C.card : ℝ)-s*(L : ℝ)/(mixedAlpha*δ^2) ≤
      ((L : ℝ)+2*s)*H/δ+2*M+s*L/(δ^2*M) := by
    change _ ≤ s*t/(mixedAlpha*δ^2)+(t+2*s)*H/δ+2*M+s*t/(δ^2*M) at hw
    have hp := mul_le_mul_of_nonneg_left htl hs
    have h₁ := div_le_div_of_nonneg_right hp (mul_nonneg mixed_alpha_pos.le (sq_nonneg δ))
    have h₂ := div_le_div_of_nonneg_right hp (show 0 ≤ δ^2*(M : ℝ) by positivity)
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right htl (2*s)) (show 0 ≤ H by linarith)) hd'.le
    linarith only [hw,h₁,h₂,h₃]
  have hi := class_six_inside_tail hc' hd hdn hLR hG
  dsimp only at hi
  have hi' : (D.card : ℝ)-s^2/(2*mixedAlpha*δ^2) ≤ s*H/δ+M/2+s^2/(2*δ^2*M) := by
    have hi' : (D.card : ℝ) ≤ s^2/(2*mixedAlpha*δ^2)+s*H/δ+M/2+s^2/(2*δ^2*M) := by
      simpa only [D,gcdSlots,filter_filter,and_comm,s,H,δ,M] using hi
    linarith only [hi']
  have hr : (R : ℝ)-s = L := by dsimp [s]; ring
  have ht := mixed_class_six_aggregate_rounding (R := (R : ℝ)) (c := 0)
    (z := 0) (s := s) (y := 0) (n := (n : ℝ)) (d := δ) (m := (M : ℝ)) (H := H)
    (first := 0) (cross := (C.card : ℝ)-s*L/(mixedAlpha*δ^2)) (endpoint := 0)
    hs le_rfl (by norm_num) (by rw [hr]; simp) le_rfl
    (by exact_mod_cast hRn) hd' hH hm hnM
    (by simpa using hm.le) (by rw [hr]; exact hx) hi'
    (by positivity) hmup
  have hs' : s*L/(mixedAlpha*δ^2)+s^2/(2*mixedAlpha*δ^2) =
      (s*(R : ℝ)-s^2/2)/(mixedAlpha*δ^2) := by dsimp [s]; ring
  change _ ≤ _ + (n : ℝ)/δ*(3*H+7)
  rw [← hs']
  linarith only [hcards,ht]

#print axioms class_six_empty_ap_bound

end Erdos272.Nonstarred
