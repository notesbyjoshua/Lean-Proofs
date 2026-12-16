import Nonstarred.RefinedTailLean.Mixed
import Mathlib.Data.Rat.BigOperators

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

private theorem twelve_step_reciprocals :
    (∑ d ∈ Icc (1 : ℕ) 12, (1 : ℝ)/d) ≤ 3104/1000 ∧
    (∑ d ∈ Icc (4 : ℕ) 12, (1 : ℝ)/d) ≤ 3104/1000-11/6 := by
  have h₁ : (∑ d ∈ Icc (1 : ℕ) 12, (1 : ℚ)/d) ≤ 3104/1000 := by decide +kernel
  have h₂ : (∑ d ∈ Icc (4 : ℕ) 12, (1 : ℚ)/d) ≤ 3104/1000-11/6 := by decide +kernel
  constructor
  · have h := (Rat.cast_le (K := ℝ)).2 h₁
    push_cast [Rat.cast_sum] at h
    exact h
  · have h := (Rat.cast_le (K := ℝ)).2 h₂
    push_cast [Rat.cast_sum] at h
    exact h

theorem large_crooked_105_from_core_counts {n s large weighted : ℝ} (core : ℕ → ℝ)
    (hn : 1220000 ≤ n) (hs : n/12-1 ≤ s)
    (hweighted : weighted ≤ 2*n^3/(s^2*1001))
    (hcore : ∀ d ∈ Icc 1 12, core d ≤ min (4*n) (n^2/((s-2000)*d)) +
      (2*n/(s-2000))*(n/(d : ℝ)+1)+1000*n/(s-2000))
    (hcount : large ≤ weighted + ∑ d ∈ Icc 1 12, core d) :
    large < 105*n := by
  let L := s-2000
  have hn' : 0 < n := by linarith
  have hs' : 0 < s := by linarith
  have hL : 0 < L := by dsimp [L]; linarith
  have hns : n/s ≤ (12001/1000 : ℝ) := by
    apply (div_le_iff₀ hs').2
    linarith
  have hnL : n/L ≤ (49/4 : ℝ) := by
    apply (div_le_iff₀ hL).2
    dsimp [L]
    linarith
  have hLbound : (12024 : ℝ)/L ≤ 121/1000 := by
    apply (div_le_iff₀ hL).2
    dsimp [L]
    linarith
  have hws := pow_le_pow_left₀ (show 0 ≤ n/s by positivity) hns 2
  have hwBound : weighted ≤ (2*(12001/1000)^2/1001)*n := by
    have hm := mul_le_mul_of_nonneg_left hws (show 0 ≤ 2*n/1001 by positivity)
    refine hweighted.trans ?_
    calc
      _ = (2*n/1001)*(n/s)^2 := by ring
      _ ≤ _ := by nlinarith only [hm]
  let K := Icc (1 : ℕ) 12
  let K₁ := Icc (1 : ℕ) 3
  let K₂ := Icc (4 : ℕ) 12
  let C := fun d : ℕ => (2*n/L)*(n/(d : ℝ)+1)+1000*n/L
  have hK : K₁∪K₂ = K := by decide +kernel
  have hdK : Disjoint K₁ K₂ := by decide +kernel
  have hb₁ : (∑ d ∈ K₁, core d) ≤ 12*n+∑ d ∈ K₁, C d := by
    have hh : (∑ d ∈ K₁, core d) ≤ ∑ d ∈ K₁, (4*n+C d) := by
      apply sum_le_sum
      intro d hd
      have h := hcore d (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans (by decide)⟩)
      dsimp only [C,L]
      have hh := min_le_left (4*n) (n^2/((s-2000)*d))
      linarith only [h,hh]
    have hk₁ : K₁.card = 3 := by decide
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hk₁,Nat.cast_ofNat] at hh
    linarith
  have hb₂ : (∑ d ∈ K₂, core d) ≤ (n*n/L)*(3104/1000-11/6)+∑ d ∈ K₂, C d := by
    have hh : (∑ d ∈ K₂, core d) ≤ ∑ d ∈ K₂, ((n*n/L)*(1/(d : ℝ))+C d) := by
      apply sum_le_sum
      intro d hd
      have h := hcore d (mem_Icc.mpr ⟨(by have := (mem_Icc.mp hd).1; omega),(mem_Icc.mp hd).2⟩)
      have he : n^2/(L*(d : ℝ)) = (n*n/L)*(1/(d : ℝ)) := by
        rw [div_mul_eq_div_div]
        ring
      have ht : core d ≤ n^2/(L*(d : ℝ))+C d := by
        have hm := min_le_right (4*n) (n^2/((s-2000)*d))
        dsimp only [L,C]
        linarith only [h,hm]
      exact he ▸ ht
    simp only [sum_add_distrib,← mul_sum] at hh
    exact hh.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left twelve_step_reciprocals.2 (by positivity)) _)
  have hC : (∑ d ∈ K, C d) ≤ (2*n*n/L)*(3104/1000)+12024*n/L := by
    have hc (d : ℕ) : C d = (2*n*n/L)*(1/(d : ℝ))+1002*n/L := by dsimp [C]; ring
    have hk : K.card = 12 := by decide
    simp only [hc,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_left twelve_step_reciprocals.1
      (show 0 ≤ 2*n*n/L by positivity)
    change 2*n*n/L*(∑ d ∈ K, 1/(d : ℝ)) ≤ 2*n*n/L*(3104/1000) at h
    calc
      _ ≤ _ := add_le_add_right h _
      _ = _ := by ring
  change large ≤ weighted + ∑ d ∈ K, core d at hcount
  rw [← hK,sum_union hdK] at hcount hC
  have hA := mul_le_mul_of_nonneg_right hnL hn'.le
  have hB := mul_le_mul_of_nonneg_right hLbound hn'.le
  have he₁ : (n/L)*n = n*n/L := by ring
  have he₂ : (12024/L)*n = 12024*n/L := by ring
  rw [he₁] at hA
  rw [he₂] at hB
  have hall := add_le_add hb₁ hb₂
  have hmid : (∑ d ∈ K₁, core d)+(∑ d ∈ K₂, core d) ≤
      12*n+(n*n/L)*(3*(3104/1000)-11/6)+12024*n/L := by
    calc
      _ ≤ _ := hall
      _ = 12*n + (n*n/L)*(3104/1000-11/6) +
          ((∑ d ∈ K₁, C d)+(∑ d ∈ K₂, C d)) := by ring
      _ ≤ _ := by
        refine (add_le_add_left hC _).trans_eq ?_
        ring
  have hconst : (0 : ℝ) ≤ 3*(3104/1000)-11/6 := by norm_num
  calc
    large ≤ _ := hcount
    _ ≤ _ := add_le_add hwBound hmid
    _ ≤ (2*(12001/1000)^2/1001)*n+
        (12*n+(49/4*n)*(3*(3104/1000)-11/6)+121/1000*n) :=
      add_le_add_left (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right hA hconst) _) hB) _
    _ = (2*(12001/1000)^2/1001+12+49/4*(3*(3104/1000)-11/6)+121/1000)*n := by ring
    _ < _ := mul_lt_mul_of_pos_right (by norm_num) hn' 

#print axioms large_crooked_105_from_core_counts

end Erdos272.Nonstarred
