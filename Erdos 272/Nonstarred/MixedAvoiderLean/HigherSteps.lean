import Nonstarred.MixedAvoiderLean.ProgressionCount

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

private theorem square_tail_from_six (n : ℕ) (hn : 5 ≤ n) :
    (∑ d ∈ Icc 6 n, (1 : ℝ)/(d : ℝ)^2) ≤ 1/5-1/(n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hs : Icc 6 (n+1) = insert (n+1) (Icc 6 n) := by
      ext d
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,sum_insert (by simp)]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hden : 0 < (n : ℝ)*((n : ℝ)+1) := by positivity
    have hrecip : 1/((n : ℝ)+1)^2 ≤ 1/((n : ℝ)*((n : ℝ)+1)) :=
      one_div_le_one_div_of_le hden (by nlinarith)
    have he : 1/((n : ℝ)*((n : ℝ)+1)) = 1/(n : ℝ)-1/((n : ℝ)+1) := by
      field_simp
      <;> ring
    rw [he] at hrecip
    push_cast
    linarith only [ih,hrecip]

theorem higher_step_square_sum {n : ℕ} (hn : 5 ≤ n) :
    (∑ d ∈ Icc 2 n, (1 : ℝ)/(d : ℝ)^2) ≤ 2/3 := by
  have hI : Icc 2 n = Icc 2 5 ∪ Icc 6 n := by
    ext d
    simp only [mem_Icc,mem_union]
    omega
  have hdis : Disjoint (Icc (2 : ℕ) 5) (Icc 6 n) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_Icc.mp hx).2
    have := (mem_Icc.mp hy).1
    omega
  have hq : (∑ d ∈ Icc (2 : ℕ) 5, (1 : ℚ)/(d : ℚ)^2) ≤ 2/3-1/5 := by decide +kernel
  have h := (Rat.cast_le (K := ℝ)).2 hq
  push_cast [Rat.cast_sum] at h
  rw [hI,sum_union hdis]
  linarith only [h,square_tail_from_six n hn,show 0 ≤ (1 : ℝ)/(n : ℝ) by positivity]

noncomputable def higherAPs (n : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (Icc 2 n).biUnion fun d => F.filter fun A => APWithStep A d

theorem higher_ap_member_count {n : ℕ} {F : Finset (Finset ℕ)} (hn : 5 ≤ n)
    (hF : Admissible n F) :
    ((higherAPs n F).card : ℝ) ≤ (n : ℝ)^2/6+n*(1+Real.log n)+n := by
  classical
  let K := Icc (2 : ℕ) n
  let S := fun d => F.filter fun A => APWithStep A d
  have hcard : ((higherAPs n F).card : ℝ) ≤ ∑ d ∈ K, ((S d).card : ℝ) := by
    exact_mod_cast (show (K.biUnion S).card ≤ _ from card_biUnion_le)
  have hh : (∑ d ∈ K, ((S d).card : ℝ)) ≤ ∑ d ∈ K, ((n : ℝ)^2/4*(1/(d : ℝ)^2)+n/d+1) := by
    apply sum_le_sum
    intro d hd
    have h := fixed_step_ap_count_real hF (S := S d) (filter_subset _ _)
      (show 0 < d by have := (mem_Icc.mp hd).1; omega)
      (fun A hA => (mem_filter.mp hA).2)
    convert h using 1
    ring
  have hr := rooted_window_span_bound K (fun d => (n : ℝ)/d)
    (fun d hd => mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega,(mem_Icc.mp hd).2⟩)
    (fun _ _ => le_rfl)
  have hK : (K.card : ℝ) ≤ n := by
    exact_mod_cast (show K.card ≤ n by dsimp [K]; rw [Nat.card_Icc]; omega)
  have hs := mul_le_mul_of_nonneg_left (higher_step_square_sum hn)
    (show 0 ≤ (n : ℝ)^2/4 by positivity)
  change (n : ℝ)^2/4*(∑ d ∈ K, (1 : ℝ)/(d : ℝ)^2) ≤ _ at hs
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hh
  linarith only [hcard,hh,hr,hK,hs]

#print axioms higher_ap_member_count

end Erdos272.Nonstarred
