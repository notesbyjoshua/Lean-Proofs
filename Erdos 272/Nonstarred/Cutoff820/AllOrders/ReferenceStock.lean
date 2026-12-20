import Nonstarred.Cutoff820.AllOrders.ScaleBoxes

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
open Finset
variable {N L Z s q : ℝ}

noncomputable def aligned (N L Z s : ℝ) (d : ℕ) :=
  stockArea (Z/d) ((N-L-Z)/d+1) s

noncomputable def balanced (N s : ℝ) (d : ℕ) :=
  let H := N/(2*d)+1
  stockArea H H s

noncomputable def extra (N L Z s X : ℝ) (odd : Bool) (d : ℕ) :=
  if d = 1 ∨ (d = 2 ∧ odd = false) then aligned N L Z s d
  else max (aligned N L Z s d) (balanced N s d - X/(d:ℝ)^2)

noncomputable def off (N L Z s : ℝ) (odd : Bool) (d : ℕ) :=
  max (aligned N L Z s d) (if d = 2 ∧ odd = false then 0 else balanced N s d)

theorem aligned_scale (hz : 0 ≤ Z) (hb : L+Z ≤ N)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hs : 1 ≤ q*s) (d : ℕ) :
    q^2*aligned N L Z s d ≤ aligned (q*N) (q*L) (q*Z) (q*s) d := by
  have hp : 0 ≤ N-L-Z := by linarith
  unfold aligned
  refine (stock_scale (by positivity) (by positivity) hq hu (by linarith : 1/2 ≤ q*s)).trans ?_
  rw [← mul_div_assoc]
  refine stock_mono_right (by positivity) ?_
  rw [mul_add,mul_one,← mul_div_assoc,mul_sub,mul_sub]
  exact add_le_add le_rfl hu

theorem balanced_scale (hn : 0 ≤ N) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hs : 1 ≤ q*s) (d : ℕ) :
    q^2*balanced N s d ≤ balanced (q*N) (q*s) d := by
  unfold balanced
  dsimp only
  refine (stock_scale (by positivity) (by positivity) hq hu (by linarith : 1/2 ≤ q*s)).trans ?_
  refine stock_balanced (by positivity) ?_
  rw [mul_add,mul_one,← mul_div_assoc]
  linarith only [hu]

theorem scale_sums (hn : 0 ≤ N) (hz : 0 ≤ Z) (hb : L+Z ≤ N)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hs : 1 ≤ q*s) (X : ℝ) (odd : Bool) {m : ℕ} (hm : m ≤ 11) :
    q^2 * (∑ d ∈ Icc 1 m, extra N L Z s X odd d) ≤
      ∑ d ∈ Icc 1 11, extra (q*N) (q*L) (q*Z) (q*s) (q^2*X) odd d ∧
    q^2 * (∑ d ∈ Icc 2 m, off N L Z s odd d) ≤
      ∑ d ∈ Icc 2 11, off (q*N) (q*L) (q*Z) (q*s) odd d := by
  have ha := aligned_scale hz hb hq hu hs
  have hf := balanced_scale hn hq hu hs
  have hpos (d : ℕ) : 0 ≤ aligned (q*N) (q*L) (q*Z) (q*s) d := by
    have he : 0 ≤ q*N-q*L-q*Z := by
      rw [← mul_sub,← mul_sub]
      exact mul_nonneg hq (by linarith)
    exact stock_nonneg (by positivity) (by positivity) hs
  have hsub (l : ℕ) : Icc l m ⊆ Icc l 11 := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hm⟩
  constructor
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hsub 1) ?_)
    · apply sum_le_sum
      intro d _
      unfold extra
      split
      · exact ha d
      · rw [mul_max_of_nonneg _ _ (sq_nonneg q),mul_sub,← mul_div_assoc]
        exact max_le_max (ha d) (sub_le_sub (hf d) le_rfl)
    · intro d _ _
      unfold extra
      split
      · exact hpos d
      · exact le_max_of_le_left (hpos d)
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hsub 2) ?_)
    · apply sum_le_sum
      intro d _
      unfold off
      rw [mul_max_of_nonneg _ _ (sq_nonneg q)]
      apply max_le_max (ha d)
      split
      · rw [mul_zero]
      · exact hf d
    · exact fun d _ _ => le_max_of_le_left (hpos d)

#print axioms scale_sums
end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference
