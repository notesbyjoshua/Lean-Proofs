import Nonstarred.OneSidedAssemblyLean.ExceptionCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos272.Nonstarred

open Finset

private theorem log_step_reciprocal {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    u/(x+u) ≤ Real.log (x+u)-Real.log x := by
  have hy : 0 < x+u := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have he : x/(x+u)-1 = -(u/(x+u)) := by
    field_simp
  rw [he] at h
  linarith only [h]

private theorem progression_reciprocals {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (m : ℕ) :
    (∑ i ∈ range (m+1), 1/(a+d*(i : ℝ))) ≤
      1/a+(Real.log (a+d*(m : ℝ))-Real.log a)/d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h := log_step_reciprocal (show 0 < a+d*(m : ℝ) by positivity) hd
    have he : a+d*(↑(m+1) : ℝ) = a+d*(m : ℝ)+d := by push_cast; ring
    rw [he]
    have ht : 1/(a+d*(m : ℝ)+d) ≤
        (Real.log (a+d*(m : ℝ)+d)-Real.log (a+d*(m : ℝ)))/d := by
      apply (le_div_iff₀ hd).mpr
      convert h using 1 <;> ring
    calc
      _ ≤ _ := add_le_add ih ht
      _ = _ := by ring

private theorem log_two_two_thirds : (2/3 : ℝ) ≤ Real.log 2 := by
  have h := progression_reciprocals (a := 10) (d := 1) (by norm_num) (by norm_num) 10
  have hsum : (2/3 : ℚ)+1/10 ≤ ∑ i ∈ range 11, 1/((10 : ℚ)+(i : ℚ)) := by decide +kernel
  have hsum' := (Rat.cast_le (K := ℝ)).2 hsum
  push_cast at hsum'
  norm_num at h hsum'
  have he : Real.log 20-Real.log 10 = Real.log 2 := by
    rw [← Real.log_div (by norm_num : (20 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0)]
    norm_num
  rw [he] at h
  linarith only [h,hsum']

private theorem sum_nonneg_union_le {s t : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p) : (∑ p ∈ s ∪ t, w p) ≤ (∑ p ∈ s, w p)+(∑ p ∈ t, w p) := by
  classical
  have he : s ∪ t = s ∪ (t \ s) := by ext p; simp only [mem_union,mem_sdiff]; tauto
  have hd : Disjoint s (t \ s) := by
    rw [disjoint_left]
    exact fun _ hs ht => (mem_sdiff.mp ht).2 hs
  rw [he,sum_union hd]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => hw p)) _

private theorem sum_nonneg_biunion_le {S : Finset ℕ} {T : ℕ → Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p) : (∑ p ∈ S.biUnion T, w p) ≤ ∑ a ∈ S, ∑ p ∈ T a, w p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (sum_nonneg_union_le hw).trans (add_le_add_left ih _)

private def wheelStarts : Finset ℕ := {91,97,101,103,107,109,113,119}

private theorem prime_above_ninety_residue {p : ℕ} (hp : Nat.Prime p) (hp' : 90 < p) :
    ∃ a ∈ wheelStarts, a ≤ p ∧ p = a+30*((p-a)/30) := by
  have h₂ : p%2 ≠ 0 := by
    intro h
    have hn : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hn with hn | hn <;> omega
  have h₃ : p%3 ≠ 0 := by
    intro h
    have hn : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hn with hn | hn <;> omega
  have h₅ : p%5 ≠ 0 := by
    intro h
    have hn : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hn with hn | hn <;> omega
  have hm₂ : p%30%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 30)]; exact h₂
  have hm₃ : p%30%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 30)]; exact h₃
  have hm₅ : p%30%5 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)]; exact h₅
  have hlt := Nat.mod_lt p (by decide : 0 < 30)
  have hr : p%30 = 1 ∨ p%30 = 7 ∨ p%30 = 11 ∨ p%30 = 13 ∨
      p%30 = 17 ∨ p%30 = 19 ∨ p%30 = 23 ∨ p%30 = 29 := by
    have htab : ∀ r : Fin 30, r.val%2 ≠ 0 → r.val%3 ≠ 0 → r.val%5 ≠ 0 →
        r.val = 1 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨
        r.val = 17 ∨ r.val = 19 ∨ r.val = 23 ∨ r.val = 29 := by decide +kernel
    exact htab ⟨p%30,hlt⟩ hm₂ hm₃ hm₅
  rcases hr with h | h | h | h | h | h | h | h
  · exact ⟨91,by decide,by omega,by omega⟩
  · exact ⟨97,by decide,by omega,by omega⟩
  · exact ⟨101,by decide,by omega,by omega⟩
  · exact ⟨103,by decide,by omega,by omega⟩
  · exact ⟨107,by decide,by omega,by omega⟩
  · exact ⟨109,by decide,by omega,by omega⟩
  · exact ⟨113,by decide,by omega,by omega⟩
  · exact ⟨119,by decide,by omega,by omega⟩

private theorem wheel_constants :
    (∑ p ∈ primeSteps 90, (1 : ℚ)/(p : ℚ))+
      (∑ a ∈ wheelStarts, (1 : ℚ)/(a : ℚ))-8*(4/30) ≤ (82/100 : ℚ) := by
  decide +kernel

theorem prime_reciprocal_log_bound {t : ℕ} (ht : 120 ≤ t) :
    (∑ p ∈ primeSteps t, (1 : ℝ)/(p : ℝ)) ≤ 82/100+(4/15)*Real.log t := by
  classical
  let slots := fun a : ℕ => (range ((t-a)/30+1)).image (fun j => a+30*j)
  let U := wheelStarts.biUnion slots
  have hcover : primeSteps t ⊆ primeSteps 90 ∪ U := by
    intro p hp
    obtain ⟨hpG,hprime⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hpt⟩ := mem_Icc.mp hpG
    by_cases h : p ≤ 90
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₁,h⟩,hprime⟩)
    · obtain ⟨a,ha,hpa,hform⟩ := prime_above_ninety_residue hprime (by omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
        ⟨(p-a)/30,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),hform.symm⟩⟩)
  let w := fun p : ℕ => (1 : ℝ)/(p : ℝ)
  have hw₀ (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hsum : (∑ p ∈ primeSteps t, w p) ≤
      (∑ p ∈ primeSteps 90, w p)+∑ a ∈ wheelStarts, ∑ p ∈ slots a, w p := by
    have h₁ := sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => show 0 ≤ w p by positivity)
    have h₂ := sum_nonneg_union_le (s := primeSteps 90) (t := U) (w := w) hw₀
    have hU := sum_nonneg_biunion_le (S := wheelStarts) (T := slots) (w := w) hw₀
    exact h₁.trans (h₂.trans (add_le_add_left hU _))
  have hterms : ∀ a ∈ wheelStarts, (∑ p ∈ slots a, w p) ≤
      1/(a : ℝ)+(Real.log t-4)/30 := by
    intro a ha
    have hbounds : 91 ≤ a ∧ a ≤ 119 := by
      simp only [wheelStarts,mem_insert,mem_singleton] at ha
      omega
    have ha₀ : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have he := progression_reciprocals (a := (a : ℝ)) (d := 30) ha₀ (by norm_num) ((t-a)/30)
    have hlog : 4 ≤ Real.log a := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 64)
        (show (64 : ℝ) ≤ (a : ℝ) by exact_mod_cast (show 64 ≤ a by omega))
      have he : Real.log 64 = 6*Real.log 2 := by
        rw [show (64 : ℝ) = 2^6 by norm_num,Real.log_pow]
        norm_num
      rw [he] at h
      linarith only [h,log_two_two_thirds]
    have hle : (a : ℝ)+30*(((t-a)/30 : ℕ) : ℝ) ≤ t := by
      have hh := Nat.div_mul_le_self (t-a) 30
      exact_mod_cast (show a+30*((t-a)/30) ≤ t by omega)
    have hl := Real.log_le_log (show 0 < (a : ℝ)+30*(((t-a)/30 : ℕ) : ℝ) by positivity) hle
    have hp : (∑ p ∈ slots a, w p) =
        ∑ j ∈ range ((t-a)/30+1), 1/((a : ℝ)+30*(j : ℝ)) := by
      unfold slots
      rw [sum_image (by intro x _ y _ h; omega)]
      simp only [w,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [hp]
    linarith only [he,hl,hlog]
  have hw := sum_le_sum hterms
  have hcount : wheelStarts.card = 8 := by decide
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hcount] at hw
  have hconst := (Rat.cast_le (K := ℝ)).2 wheel_constants
  push_cast [Rat.cast_sum] at hconst
  dsimp [w] at hsum
  linarith only [hsum,hw,hconst]

#print axioms prime_reciprocal_log_bound

end Erdos272.Nonstarred
