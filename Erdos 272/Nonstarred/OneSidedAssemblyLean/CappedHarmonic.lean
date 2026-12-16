import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos272.Nonstarred

open Finset

private noncomputable def reciprocalIntegral (b x : ℝ) : ℝ :=
  if x ≤ b then x/b else 1+Real.log (x/b)

private theorem log_ratio_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log (y/x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [Real.log_div hy.ne' hx.ne']
  rw [sub_div,div_self hy.ne']
  linarith only [h]

private theorem reciprocal_integral_step {b x y : ℝ} (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) :
    (y-x)*min (1/b) (1/y) ≤ reciprocalIntegral b y-reciprocalIntegral b x := by
  unfold reciprocalIntegral
  by_cases hyb : y ≤ b
  · have hxb := hxy.trans hyb
    rw [if_pos hyb,if_pos hxb,min_eq_left (one_div_le_one_div_of_le hy hyb)]
    ring_nf
    exact le_rfl
  · have hby : b < y := lt_of_not_ge hyb
    rw [if_neg hyb,min_eq_right (one_div_le_one_div_of_le hb hby.le),mul_one_div]
    by_cases hxb : x ≤ b
    · rw [if_pos hxb]
      have hfirst : (b-x)/y ≤ (b-x)/b :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxb) hb hby.le
      have hsecond := log_ratio_lower hb hy
      have he₁ : (y-x)/y = (b-x)/y+(y-b)/y := by ring
      have he₂ : (b-x)/b = 1-x/b := by rw [sub_div,div_self hb.ne']
      rw [he₁]
      rw [he₂] at hfirst
      linarith only [hfirst,hsecond]
    · rw [if_neg hxb]
      have hx' : 0 < x := hb.trans (lt_of_not_ge hxb)
      have h := log_ratio_lower hx' hy
      rw [Real.log_div hy.ne' hx'.ne'] at h
      rw [Real.log_div hy.ne' hb.ne',Real.log_div hx'.ne' hb.ne']
      linarith only [h]

private theorem reciprocal_sum_bound {b : ℝ} (hb : 0 < b) (m : ℕ) :
    (∑ j ∈ Icc 1 m, min (1/b) (1/(j : ℝ))) ≤ reciprocalIntegral b m := by
  induction m with
  | zero => simp [reciprocalIntegral,hb.le]
  | succ m ih =>
    have he : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp)]
    have hs := reciprocal_integral_step hb (show 0 ≤ (m : ℝ) by positivity)
      (show (m : ℝ) ≤ ((m+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ m)
      (show 0 < ((m+1 : ℕ) : ℝ) by positivity)
    push_cast at hs ⊢
    have hd : (m : ℝ)+1-m = 1 := by ring
    rw [hd,one_mul] at hs
    linarith only [ih,hs]

theorem capped_harmonic_sum {C M X : ℝ} {m : ℕ} (hC : 0 < C) (hM : 0 < M)
    (hm : (m : ℝ) ≤ X) (hX : M/C ≤ X) :
    (∑ j ∈ Icc 1 m, min C (M/(j : ℝ))) ≤ M*(1+Real.log (X*C/M)) := by
  let b := M/C
  have hb : 0 < b := div_pos hM hC
  have hbX : b ≤ X := hX
  have hlog : 0 ≤ Real.log (X/b) :=
    Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa using hbX))
  have he (j : ℕ) : min C (M/(j : ℝ)) = M*min (1/b) (1/(j : ℝ)) := by
    rw [mul_min_of_nonneg _ _ hM.le]
    dsimp [b]
    have hcap : M*(1/(M/C)) = C := by field_simp
    rw [hcap,mul_one_div]
  simp only [he,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hM.le
  have h := reciprocal_sum_bound hb m
  have he' : X/b = X*C/M := by dsimp [b]; rw [div_div_eq_mul_div]
  rw [← he']
  by_cases hmb : (m : ℝ) ≤ b
  · have hh : (m : ℝ)/b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using hmb)
    rw [reciprocalIntegral,if_pos hmb] at h
    linarith only [h,hh,hlog]
  · have hm₀ : 0 < (m : ℝ) := hb.trans (lt_of_not_ge hmb)
    have hl := Real.log_le_log (div_pos hm₀ hb) (div_le_div_of_nonneg_right hm hb.le)
    rw [reciprocalIntegral,if_neg hmb] at h
    linarith only [h,hl]

#print axioms capped_harmonic_sum

end Erdos272.Nonstarred
