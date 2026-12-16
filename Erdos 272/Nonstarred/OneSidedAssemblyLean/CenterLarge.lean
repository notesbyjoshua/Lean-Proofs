import Nonstarred.OneSidedAssemblyLean.CenterBandBound
import Nonstarred.OneSidedAssemblyLean.CenterDeepBudget

namespace Erdos272.Nonstarred

open Finset

private theorem log_bound_of_series {x y : ℚ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x ≤ ∑ i ∈ range 21, y^i/i.factorial) :
    Real.log (x : ℝ) ≤ y := by
  have hr := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hr
  have he := hr.trans (Real.sum_le_exp_of_nonneg (x := (y : ℝ)) (by exact_mod_cast hy) 21)
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  rwa [← Real.exp_log hx', Real.exp_le_exp] at he

private theorem log_four_bound : Real.log 4 ≤ (1387/1000 : ℝ) := by
  have h := log_bound_of_series (x := 4) (y := 1387/1000) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem first_band_log : Real.log (5/(3/5) : ℝ) ≤ 2121/1000 := by
  have h := log_bound_of_series (x := 25/3) (y := 2121/1000) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem later_band_log : Real.log (5/(23/25) : ℝ) ≤ 1694/1000 := by
  have h := log_bound_of_series (x := 125/23) (y := 1694/1000) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem band_bound_of_constants {n s h : ℕ} {F : Finset (Finset ℕ)}
    {k f q C : ℝ} (hn : 0 < n) (hF : Admissible n F) (hs : 3*h+2 ≤ s)
    (hk : 0 < k) (hks : k*s ≤ ((s-2*h : ℕ) : ℝ))
    (hf : (h : ℝ)+2 ≤ f*s) (hq : Real.log (5/k) ≤ q)
    (hC : (3+1387/1000+2*q)/k+f/k^2 ≤ C) :
    ((shallowSizeBand F s (5*s) h).card : ℝ) ≤ C*(n : ℝ)^2/s := by
  let L : ℝ := ((s-2*h : ℕ) : ℝ)
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hL : 0 < L := (mul_pos hk hs₀).trans_le hks
  have hb := shallow_size_band_log_bound (t := 5*s) hn hF hs (by omega)
  dsimp only at hb
  change _ ≤ (n : ℝ)^2/L*(3+Real.log 4+2*Real.log ((↑(5*s : ℕ) : ℝ)/L))+
    ((h : ℝ)+2)*n^2/L^2 at hb
  push_cast at hb
  have hu : (5*(s : ℝ))/L ≤ 5/k := by
    apply (div_le_div_iff₀ hL hk).2
    linarith only [mul_le_mul_of_nonneg_left hks (show 0 ≤ (5 : ℝ) by norm_num)]
  have hlog := (Real.log_le_log (by positivity) hu).trans hq
  have hterm : 3+Real.log 4+2*Real.log (5*(s : ℝ)/L) ≤ 3+1387/1000+2*q := by
    linarith only [hlog,log_four_bound]
  have hterm₀ : 0 ≤ 3+Real.log 4+2*Real.log (5*(s : ℝ)/L) := by
    have h₅ : 1 ≤ 5*(s : ℝ)/L := by
      apply (le_div_iff₀ hL).2
      have hh : L ≤ (s : ℝ) := by dsimp [L]; exact_mod_cast Nat.sub_le s (2*h)
      linarith
    linarith only [Real.log_nonneg h₅, Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hInv := one_div_le_one_div_of_le (mul_pos hk hs₀) hks
  have hA := mul_le_mul
    (div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (mul_pos hk hs₀) hks)
    hterm hterm₀ (by positivity)
  have hLsq : (k*(s : ℝ))^2 ≤ L^2 := by
    simpa only [pow_two] using mul_le_mul hks hks (mul_nonneg hk.le hs₀.le) hL.le
  have hB := mul_le_mul
    (mul_le_mul_of_nonneg_right hf (sq_nonneg (n : ℝ)))
    (one_div_le_one_div_of_le (by positivity : 0 < (k*(s : ℝ))^2) hLsq)
    (by positivity : 0 ≤ 1/L^2) (by
      have hh : 0 ≤ f*s := (by positivity : 0 ≤ (h : ℝ)+2).trans hf
      positivity)
  rw [mul_one_div,mul_one_div] at hB
  have hScale := mul_le_mul_of_nonneg_right hC (show 0 ≤ (n : ℝ)^2/s by positivity)
  calc
    _ ≤ _ := hb
    _ ≤ _ := add_le_add hA hB
    _ = ((3+1387/1000+2*q)/k+f/k^2)*((n : ℝ)^2/s) := by field_simp; ring
    _ ≤ _ := hScale
    _ = _ := by ring

private theorem geometric_band_bound {n t j : ℕ} {F : Finset (Finset ℕ)}
    (hn : 0 < n) (ht : 50 ≤ t) (hF : Admissible n F) :
    let s := 5^j*t
    ((shallowSizeBand F s (5*s) (t/5)).card : ℝ) ≤
      (if j = 0 then (1505/100 : ℝ) else 851/100)*(n : ℝ)^2/s := by
  dsimp only
  let s := 5^j*t
  have htS : t ≤ s := by
    have hp : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
    simpa using Nat.mul_le_mul_right t hp
  have hstep : 3*(t/5)+2 ≤ s := (by omega : 3*(t/5)+2 ≤ t).trans htS
  have hadd : 2*(t/5) ≤ s := (by omega : 2*(t/5) ≤ t).trans htS
  have hsCast : ((s-2*(t/5) : ℕ) : ℝ) = (s : ℝ)-2*((t/5 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hadd, Nat.cast_mul]; norm_num
  have hfloor : 5*((t/5 : ℕ) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (show 5*(t/5) ≤ t by omega)
  have htR : (50 : ℝ) ≤ t := by exact_mod_cast ht
  by_cases hj : j = 0
  · rw [if_pos hj]
    have he : s = t := by simp [s,hj]
    change _ ≤ (1505/100 : ℝ)*(n : ℝ)^2/(s : ℝ)
    apply band_bound_of_constants hn hF hstep (k := 3/5) (f := 6/25) (q := 2121/1000)
    · norm_num
    · rw [hsCast,he]; linarith
    · rw [he]; linarith
    · exact first_band_log
    · norm_num
  · rw [if_neg hj]
    have h5s : 5*t ≤ s := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      dsimp [s]
      rw [pow_succ, mul_comm (5^i) 5, mul_assoc]
      have hi : t ≤ 5^i*t := by
        simpa using Nat.mul_le_mul_right t (show 1 ≤ (5 : ℕ)^i from Nat.one_le_pow _ _ (by decide))
      omega
    have h5R : 5*(t : ℝ) ≤ (s : ℝ) := by exact_mod_cast h5s
    change _ ≤ (851/100 : ℝ)*(n : ℝ)^2/(s : ℝ)
    apply band_bound_of_constants hn hF hstep (k := 23/25) (f := 6/125) (q := 1694/1000)
    · norm_num
    · rw [hsCast]; linarith
    · linarith
    · exact later_band_log
    · norm_num

private theorem band_cover {t m h : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)}
    (hsh : A ∈ shallowLargeMembers F t h) (hc : A.card ≤ 5^m*t) :
    ∃ j < m, A ∈ shallowSizeBand F (5^j*t) (5*(5^j*t)) h := by
  classical
  obtain ⟨hlarge,hdeep⟩ := mem_sdiff.mp hsh
  induction m with
  | zero =>
    have ht' := (mem_filter.mp hlarge).2
    simp at hc
    omega
  | succ m ih =>
    by_cases hc' : A.card ≤ 5^m*t
    · obtain ⟨j,hj,hA⟩ := ih hc'
      exact ⟨j,by omega,hA⟩
    · refine ⟨m,by omega,mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,?_⟩⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hlarge).1,lt_of_not_ge hc'⟩
      · intro hd
        exact hdeep (mem_filter.mpr ⟨hlarge,(mem_filter.mp hd).2⟩)
      · simpa only [pow_succ,mul_comm (5^m) 5,mul_assoc] using hc

private theorem geometric_tail_sum (m : ℕ) :
    (∑ j ∈ range m, (1/5 : ℝ)^(j+1)) ≤ 1/4 := by
  have h : (∑ j ∈ range m, (1/5 : ℝ)^(j+1))+(1/4 : ℝ)*(1/5 : ℝ)^m = 1/4 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,pow_succ (1/5 : ℝ) m]
      linarith only [ih]
  linarith only [h,show 0 ≤ (1/4 : ℝ)*(1/5 : ℝ)^m by positivity]

theorem center_large_member_bound {n t : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 < n) (ht : 50 ≤ t) (hF : Admissible n F) :
    ((largeMembers (crookedMembers F) t).card : ℝ) ≤
      10*(n : ℝ)^3/(t : ℝ)^3+(86/5)*(n : ℝ)^2/t := by
  classical
  let B := fun j : ℕ => shallowSizeBand F (5^j*t) (5*(5^j*t)) (t/5)
  let S := shallowLargeMembers F t (t/5)
  let X : ℝ := (n : ℝ)^2/t
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hcover : S ⊆ (range (n+1)).biUnion B := by
    intro A hA
    have hAF : A ∈ F := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hA).1).1).1
    have hg : A ⊆ Icc 1 n := fun a ha => mem_Icc.mpr (hF.1.1.1 A hAF a ha)
    have hnA : A.card ≤ n := by simpa using card_le_card hg
    have hpow : ∀ m : ℕ, m+1 ≤ (5 : ℕ)^m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih => rw [pow_succ]; omega
    have hnt : n ≤ 5^(n+1)*t := by
      have hh := Nat.le_mul_of_pos_right (5^(n+1)) (show 0 < t by omega)
      exact (by omega : n ≤ n+1+1).trans ((hpow (n+1)).trans hh)
    obtain ⟨j,hj,hjA⟩ := band_cover hA (hnA.trans hnt)
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,hjA⟩
  have hS : (S.card : ℝ) ≤ ∑ j ∈ range (n+1), ((B j).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  have hterm (j : ℕ) : ((B j).card : ℝ) ≤
      (if j = 0 then (1505/100 : ℝ) else 851/100)*X*(1/5 : ℝ)^j := by
    have hj := geometric_band_bound (j := j) (by omega : 0 < n) ht hF
    dsimp only at hj
    change ((B j).card : ℝ) ≤ _ at hj
    have he : ((5^j*t : ℕ) : ℝ) = (5 : ℝ)^j*t := by push_cast; rfl
    rw [he] at hj
    convert hj using 1
    dsimp [X]
    rw [div_pow,one_pow]
    ring
  have hh := sum_le_sum (fun j (_ : j ∈ range (n+1)) => hterm j)
  have hsum := hS.trans hh
  rw [sum_range_succ'] at hsum
  simp only [Nat.succ_ne_zero,if_false,if_true,pow_zero,mul_one] at hsum
  rw [← mul_sum] at hsum
  have htail := mul_le_mul_of_nonneg_left (geometric_tail_sum n)
    (show 0 ≤ (851/100 : ℝ)*X by positivity)
  have hSbound : (S.card : ℝ) ≤ (86/5)*X := by nlinarith only [hsum,htail,hX]
  have hD := center_deep_large_budget hn (show 0 < t by omega) hF
  have hparts : ((largeMembers (crookedMembers F) t).card : ℝ) =
      (S.card : ℝ)+(deepLargeMembers F t (t/5)).card := by
    exact_mod_cast (card_sdiff_add_card_eq_card
      (filter_subset _ _ : deepLargeMembers F t (t/5) ⊆ largeMembers (crookedMembers F) t)).symm
  rw [hparts]
  dsimp [X] at hSbound
  linarith only [hD,hSbound,show (86/5 : ℝ)*((n : ℝ)^2/t) = (86/5)*(n : ℝ)^2/t by ring]

#print axioms center_large_member_bound

end Erdos272.Nonstarred
