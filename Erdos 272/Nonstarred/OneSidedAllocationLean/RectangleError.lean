import Nonstarred.OneSidedAllocationLean.MobiusDensity

namespace Erdos272.Nonstarred

open Finset ArithmeticFunction

theorem gcd_rectangle_upper {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (v : ι → ℕ) (w : κ → ℕ) {d m : ℕ} {u z eS eT : ℝ}
    (hd : 0 < d) (hm : 1 ≤ m) (hu : 0 ≤ u) (hz : 0 ≤ z) (heS : 0 ≤ eS) (heT : 0 ≤ eT)
    (hcut : ∀ x ∈ S, ∀ y ∈ T, d ∣ (v x).gcd (w y) →
      0 < (v x).gcd (w y) ∧ (v x).gcd (w y) ≤ d*m)
    (hS : ∀ k ∈ Icc 1 m, |((divisibleCoordinates S v (d*k)).card : ℝ)-u/(d*k)| ≤ eS)
    (hT : ∀ k ∈ Icc 1 m, |((divisibleCoordinates T w (d*k)).card : ℝ)-z/(d*k)| ≤ eT) :
    (((S ×ˢ T).filter fun p => (v p.1).gcd (w p.2) = d).card : ℝ) ≤
      u*z/(mixedAlpha*(d : ℝ)^2)+(z*eS+u*eT)*(harmonic m : ℝ)/d+
        eS*eT*m+u*z/((d : ℝ)^2*m) := by
  let K := Icc 1 m
  let a := fun k => ((divisibleCoordinates S v (d*k)).card : ℝ)
  let b := fun k => ((divisibleCoordinates T w (d*k)).card : ℝ)
  have hcount : (((S ×ˢ T).filter fun p => (v p.1).gcd (w p.2) = d).card : ℝ) =
      ∑ k ∈ K, (moebius k : ℝ)*a k*b k := by
    have h := congrArg (fun j : ℤ => (j : ℝ)) (gcd_rectangle_moebius S T v w hd hcut)
    simpa only [Int.cast_natCast,Int.cast_sum,Int.cast_mul,K,a,b] using h
  have hterm : ∀ k ∈ K, (moebius k : ℝ)*a k*b k ≤
      (u*z/(d : ℝ)^2)*((moebius k : ℝ)/(k : ℝ)^2)+
        ((z*eS+u*eT)/d)*(1/(k : ℝ))+eS*eT := by
    intro k hk
    let d' := (d : ℝ)*k
    have hd' : 0 < d' := mul_pos (by exact_mod_cast hd) (by exact_mod_cast (mem_Icc.mp hk).1)
    have hs : |a k-u/d'| ≤ eS := hS k hk
    have ht : |b k-z/d'| ≤ eT := hT k hk
    have he := rectangle_floor_product_error (div_nonneg hu hd'.le) (div_nonneg hz hd'.le) hs ht
    have hμ : |(moebius k : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := k))
    have hp := mul_le_mul_of_nonneg_left he (abs_nonneg (moebius k : ℝ))
    have hq := mul_le_mul_of_nonneg_right hμ
      (show 0 ≤ z/d'*eS+u/d'*eT+eS*eT by positivity)
    have hdif := le_abs_self ((moebius k : ℝ)*(a k*b k-(u/d')*(z/d')))
    rw [abs_mul] at hdif
    have hbound : (moebius k : ℝ)*(a k*b k-(u/d')*(z/d')) ≤
        z/d'*eS+u/d'*eT+eS*eT := by
      linarith only [hdif,hp,hq]
    convert add_le_add_left hbound ((moebius k : ℝ)*(u/d')*(z/d')) using 1 <;>
      dsimp [d'] <;> ring
  have hs := sum_le_sum hterm
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hs
  have hK : K.card = m := by simp [K, Nat.card_Icc]
  rw [hK] at hs
  have hH : (∑ k ∈ K, (1 : ℝ)/(k : ℝ)) = (harmonic m : ℝ) := by
    simp only [K,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  rw [hH] at hs
  have hm' := mul_le_mul_of_nonneg_left (finite_mobius_square_density_upper hm)
    (show 0 ≤ u*z/(d : ℝ)^2 by positivity)
  rw [hcount]
  calc
    _ ≤ _ := hs
    _ ≤ _ := add_le_add_right (add_le_add_right hm' _) _
    _ = _ := by ring

#print axioms gcd_rectangle_upper

end Erdos272.Nonstarred
