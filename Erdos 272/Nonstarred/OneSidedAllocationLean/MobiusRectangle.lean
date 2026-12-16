import Nonstarred.MixedAvoiderLean.Weights
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace Erdos272.Nonstarred

open Finset ArithmeticFunction

private theorem moebius_sum_range {g m : ℕ} (hg : 0 < g) (hm : g ≤ m) :
    (∑ k ∈ Icc 1 m, if k ∣ g then (moebius k : ℤ) else 0) = if g = 1 then 1 else 0 := by
  rw [← sum_filter]
  have hset : (Icc 1 m).filter (· ∣ g) = g.divisors := by
    ext k
    rw [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · exact fun h => ⟨h.2, hg.ne'⟩
    · intro h
      have hpos := Nat.pos_of_dvd_of_pos h.1 hg
      exact ⟨⟨hpos,(Nat.le_of_dvd hg h.1).trans hm⟩,h.1⟩
  rw [hset, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

def divisibleCoordinates {ι : Type*} (S : Finset ι) (v : ι → ℕ) (k : ℕ) : Finset ι :=
  S.filter fun x => k ∣ v x

theorem gcd_rectangle_moebius {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (v : ι → ℕ) (w : κ → ℕ) {d m : ℕ} (hd : 0 < d)
    (hcut : ∀ x ∈ S, ∀ y ∈ T, d ∣ (v x).gcd (w y) →
      0 < (v x).gcd (w y) ∧ (v x).gcd (w y) ≤ d*m) :
    (((S ×ˢ T).filter fun p => (v p.1).gcd (w p.2) = d).card : ℤ) =
      ∑ k ∈ Icc 1 m, moebius k * (divisibleCoordinates S v (d*k)).card *
        (divisibleCoordinates T w (d*k)).card := by
  classical
  have hpoint (x y : _) (hx : x ∈ S) (hy : y ∈ T) :
      (if (v x).gcd (w y) = d then (1 : ℤ) else 0) =
        ∑ k ∈ Icc 1 m, if d*k ∣ v x ∧ d*k ∣ w y then moebius k else 0 := by
    let g := (v x).gcd (w y)
    by_cases hdiv : d ∣ g
    · have h := hcut x hx y hy hdiv
      obtain ⟨q,hq⟩ := hdiv
      have hq₀ : 0 < q := by
        change 0 < g ∧ g ≤ d*m at h
        rw [hq] at h
        exact Nat.pos_of_mul_pos_left h.1
      have hqm : q ≤ m := by
        apply Nat.le_of_mul_le_mul_left _ hd
        exact hq ▸ h.2
      have he : d*q = d ↔ q = 1 := Nat.mul_eq_left hd.ne'
      simpa only [← Nat.dvd_gcd_iff,show (v x).gcd (w y) = d*q from hq,
        Nat.mul_dvd_mul_iff_left hd,he] using (moebius_sum_range hq₀ hqm).symm
    · have hne : (v x).gcd (w y) ≠ d := fun he => hdiv (he ▸ dvd_rfl)
      rw [if_neg hne]
      apply Eq.symm
      apply sum_eq_zero
      intro k _
      apply if_neg
      intro hk
      exact hdiv ((dvd_mul_right d k).trans (Nat.dvd_gcd hk.1 hk.2))
  calc
    _ = ∑ p ∈ S ×ˢ T, if (v p.1).gcd (w p.2) = d then (1 : ℤ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ p ∈ S ×ˢ T, ∑ k ∈ Icc 1 m,
        if d*k ∣ v p.1 ∧ d*k ∣ w p.2 then moebius k else 0 := by
      apply sum_congr rfl
      intro p hp
      exact hpoint _ _ (mem_product.mp hp).1 (mem_product.mp hp).2
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have he : ((S ×ˢ T).filter fun p => d*k ∣ v p.1 ∧ d*k ∣ w p.2) =
          divisibleCoordinates S v (d*k) ×ˢ divisibleCoordinates T w (d*k) := by
        ext p
        simp only [divisibleCoordinates,mem_filter,mem_product]
        tauto
      rw [he,card_product]
      push_cast
      ring

#print axioms gcd_rectangle_moebius

end Erdos272.Nonstarred
