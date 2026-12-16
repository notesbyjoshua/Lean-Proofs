import Nonstarred.RefinedTailLean.EndpointCount
import Nonstarred.RefinedTailLean.Assemble
import Mathlib.Data.Finset.Max

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

theorem ap_step_common_point {n d : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hS : S.Nonempty) (hd : 0 < d)
    (hstep : ∀ A ∈ S, APWithStep A d) :
    ∃ c ∈ Icc 1 n, ∀ A ∈ S, c ∈ A := by
  classical
  have hex : ∀ A, ∃ a k : ℕ, A ∈ S → 0 < k ∧
      ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d := by
    intro A
    by_cases hA : A ∈ S
    · obtain ⟨a,k,h⟩ := hstep A hA
      exact ⟨a,k,fun _ => h⟩
    · exact ⟨0,0,fun h => (hA h).elim⟩
  choose start size hrep using hex
  obtain ⟨C,hC,hmax⟩ := exists_max_image S start hS
  have hfirst : start C ∈ C :=
    ((hrep C hC).2 _).mpr ⟨0,(hrep C hC).1,by simp⟩
  refine ⟨start C,mem_Icc.mpr (hF.1.1.1 C (hSF hC) _ hfirst),?_⟩
  intro A hA
  by_cases he : A = C
  · exact he.symm ▸ hfirst
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr
    (nonemptyAP_ne_empty (hF.1.1.2 C (hSF hC) A (hSF hA) (Ne.symm he)))
  obtain ⟨i,hi,hxi⟩ := ((hrep C hC).2 _).mp (mem_inter.mp hx).1
  obtain ⟨j,hj,hxj⟩ := ((hrep A hA).2 _).mp (mem_inter.mp hx).2
  have hle := hmax A hA
  have hdiv : d ∣ start C-start A := by
    have hm : d ∣ j*d-i*d := Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have heq : j*d-i*d = start C-start A := by omega
    exact heq ▸ hm
  obtain ⟨m,hm⟩ := hdiv
  rw [Nat.mul_comm d m] at hm
  have hmd : m*d ≤ j*d := by omega
  refine ((hrep A hA).2 _).mpr ⟨m,?_,by omega⟩
  exact (Nat.le_of_mul_le_mul_right hmd hd).trans_lt hj

theorem fixed_step_ap_count_real {n d : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hSF : S ⊆ F) (hd : 0 < d)
    (hstep : ∀ A ∈ S, APWithStep A d) :
    (S.card : ℝ) ≤ (n : ℝ)^2/(4*(d : ℝ)^2)+n/(d : ℝ)+1 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨c,hc,hroot⟩ := ap_step_common_point hF hSF hS hd hstep
    have hcount := fixed_step_endpoint_rectangle (a := 1) (b := c) (u := c) (v := n)
      hF hSF hd (fun A hA => by
        obtain ⟨a,k,hk,hr⟩ := hstep A hA
        have ha := hF.1.1.1 A (hSF hA) a ((hr a).mpr ⟨0,hk,by simp⟩)
        have hb := hF.1.1.1 A (hSF hA) (a+(k-1)*d) ((hr _).mpr ⟨k-1,by omega,rfl⟩)
        obtain ⟨i,hi,hci⟩ := (hr _).mp (hroot A hA)
        have hle := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
        exact ⟨a,k,hk,mem_Icc.mpr ⟨ha.1,by omega⟩,mem_Icc.mpr ⟨by omega,hb.2⟩,hr⟩)
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hb₁ : ((c-1 : ℕ)/d : ℕ) ≤ c/d := Nat.div_le_div_right (Nat.sub_le _ _)
    have hbound (x : ℕ) : ((x/d : ℕ) : ℝ) ≤ (x : ℝ)/d := by
      apply (le_div_iff₀ hd').mpr
      exact_mod_cast (Nat.div_mul_le_self x d)
    let L : ℝ := (c : ℝ)/d
    let R : ℝ := ((n-c : ℕ) : ℝ)/d
    have hcast : (S.card : ℝ) ≤
        (((c-1)/d : ℕ) + 1 : ℝ)*(((n-c)/d : ℕ) + 1 : ℝ) := by exact_mod_cast hcount
    have hL : ((((c-1)/d : ℕ) : ℝ)+1) ≤ L+1 := by
      have hb₁' : (((c-1)/d : ℕ) : ℝ) ≤ ((c/d : ℕ) : ℝ) := by exact_mod_cast hb₁
      exact add_le_add_right (hb₁'.trans (hbound c)) _
    have hR : ((((n-c)/d : ℕ) : ℝ)+1) ≤ R+1 := add_le_add_right (hbound _) _
    have hmul := mul_le_mul hL hR (by positivity) (by dsimp [L]; positivity)
    have hone : L+R = n/(d : ℝ) := by
      dsimp [L,R]
      rw [Nat.cast_sub (mem_Icc.mp hc).2,sub_div]
      ring
    have he : ((n : ℝ)/(d : ℝ))^2/4 = (n : ℝ)^2/(4*(d : ℝ)^2) := by ring
    rw [← he,← hone]
    nlinarith only [hcast,hmul,sq_nonneg (L-R)]
  · simp [not_nonempty_iff_eq_empty.mp hS]
    positivity

#print axioms fixed_step_ap_count_real

end Erdos272.Nonstarred
