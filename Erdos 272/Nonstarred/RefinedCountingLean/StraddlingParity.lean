import Nonstarred.RefinedTailLean.EndpointCount
import Mathlib.Data.Int.GCD

namespace Erdos272.Nonstarred

open Finset

theorem straddling_step_two_opposite_parity {c : ℕ} {B : Finset ℕ}
    (hAP : APWithStep B 2) (hc : c ∉ B)
    (hleft : ∃ x ∈ B, x < c) (hright : ∃ y ∈ B, c < y) :
    ∀ x ∈ B, x % 2 ≠ c % 2 := by
  obtain ⟨a,k,hk,hrep⟩ := hAP
  obtain ⟨u,hu,huc⟩ := hleft
  obtain ⟨v,hv,hcv⟩ := hright
  obtain ⟨i,hi,hu⟩ := (hrep _).mp hu
  obtain ⟨j,hj,hv⟩ := (hrep _).mp hv
  intro x hx he
  obtain ⟨m,hm,hx⟩ := (hrep _).mp hx
  apply hc
  exact (hrep c).mpr ⟨(c-a)/2,by omega,by omega⟩

theorem straddling_step_two_blocks_rooted_step_two {n c : ℕ} {F : Finset (Finset ℕ)}
    {A B : Finset ℕ} (hF : Admissible n F) (hAF : A ∈ F) (hBF : B ∈ F)
    (hcA : c ∈ A) (hcB : c ∉ B) (hA : APWithStep A 2) (hB : APWithStep B 2)
    (hleft : ∃ x ∈ B, x < c) (hright : ∃ y ∈ B, c < y) : False := by
  have hne : A ≠ B := fun he => hcB (he ▸ hcA)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
    (nonemptyAP_ne_empty (hF.1.1.2 A hAF B hBF hne))
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  have hopp := straddling_step_two_opposite_parity hB hcB hleft hright x hxB
  obtain ⟨a,k,hk,hrep⟩ := hA
  obtain ⟨i,hi,he₁⟩ := (hrep _).mp hcA
  obtain ⟨j,hj,he₂⟩ := (hrep _).mp hxA
  exact hopp (by omega)

theorem straddling_step_two_hitting_pair_odd_gcd {c x y : ℕ} {B : Finset ℕ}
    (hB : APWithStep B 2) (hcB : c ∉ B)
    (hleft : ∃ u ∈ B, u < c) (hright : ∃ v ∈ B, c < v)
    (hhit : x ∈ B ∨ y ∈ B) :
    ¬ 2 ∣ Int.gcd ((x : ℤ)-c) ((y : ℤ)-c) := by
  intro hg
  have hpar {a : ℕ} (h : 2 ∣ ((a : ℤ)-c).natAbs) : a % 2 = c % 2 := by
    obtain ⟨k,hk⟩ := h
    omega
  rcases hhit with hx | hy
  · have hx' := hg.trans (Nat.gcd_dvd_left ((x : ℤ)-c).natAbs ((y : ℤ)-c).natAbs)
    exact straddling_step_two_opposite_parity hB hcB hleft hright x hx (hpar hx')
  · have hy' := hg.trans (Nat.gcd_dvd_right ((x : ℤ)-c).natAbs ((y : ℤ)-c).natAbs)
    exact straddling_step_two_opposite_parity hB hcB hleft hright y hy (hpar hy')

#print axioms straddling_step_two_blocks_rooted_step_two
#print axioms straddling_step_two_hitting_pair_odd_gcd

end Erdos272.Nonstarred
