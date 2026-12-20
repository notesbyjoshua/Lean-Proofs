import Nonstarred.Cutoff820.AllOrders.FewBudget
import Nonstarred.Cutoff820.AllOrders.ScaledNumbers

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
open Finset
open scoped Classical
variable {n I P : ℕ} {F : Finset (Finset ℕ)}

/-- Round the single slope upwards. The quadratic saving in the binomial
coefficient pays for the rounding at the two ends of the interval. -/
theorem rounded (hn : 14400 ≤ n)
    (hp : ∀ u : ℕ, 12*I + 12*u*P ≤ 12*n.choose 3 + (u+1)^3 + 12*u*n + 2*n) :
    12000*I + 10800*n*P ≤ 2729*n^3 + 24000*n^2 := by
  let u := (9*n+9)/10
  have hl : 9*n ≤ 10*u := by unfold u; omega
  have hu : 10*u ≤ 9*n+9 := by unfold u; omega
  have he := Nat.pow_le_pow_left (show 10*(u+1) ≤ 9*n+19 by omega) 3
  nlinarith only [hp u,choose3_eq n,he,Nat.mul_le_mul_right P hl,
    Nat.mul_le_mul_right n hu,hn,Nat.mul_le_mul_right n hn]

theorem occupied_scaled (hn : 14400 ≤ n) (hF : Admissible n F) :
    (↑(∑ A ∈ crookedMembers F, (intrinsic A).card) : ℝ) +
      9/10*n*(ordinaryRows F).card ≤ stock*(n:ℝ)^3 := by
  have h := rounded hn (occupied_estimate hF
    (show crookedMembers F ⊆ F from filter_subset _ _))
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hr ⊢
  have hn' : (14400:ℝ) ≤ n := by exact_mod_cast hn
  unfold stock
  nlinarith only [hr,mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]

theorem nonunit (hn : 14400 ≤ n) (hF : Admissible n F) :
    ((nonunitRows F).card:ℝ) ≤ (129/800 + 11/14400)*(n:ℝ)^2 := by
  have h := nonunit_saving (by omega : 820 ≤ n) hF
  have hs := sharp_stock_bound (by omega : 820 ≤ n)
  have hb : Real.log (7200:ℝ) ≤ 10 := by
    have hc : (7200:ℚ) ≤ ∑ i ∈ range 17, (10:ℚ)^i/i.factorial := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hr
    have he := hr.trans (Real.sum_le_exp_of_nonneg (x := 10) (by norm_num) 17)
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 7200),Real.exp_le_exp] at he
    exact he
  have hn' : (14400:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : Real.log ((n:ℝ)/2) ≤ 9 + (n:ℝ)/14400 := by
    rw [show (n:ℝ)/2 = 7200*((n:ℝ)/14400) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith only [hb,Real.log_le_sub_one_of_pos (show (0:ℝ) < n/14400 by positivity)]
  nlinarith only [h,hs,hn',mul_le_mul_of_nonneg_left hl hn0.le,
    mul_le_mul_of_nonneg_left hn' hn0.le]

theorem finish (hn : 14400 ≤ n) (hF : Admissible n F) (hmin : ∀ A ∈ F, 3 ≤ A.card)
    (hc : ((crookedMembers F).card:ℝ)/(n:ℝ)^2 + ((ordinaryRows F).card:ℝ)/(n:ℝ)^2 <
      3378/10000) : F.card ≤ n.choose 2+1 := by
  have sub : F ⊆ (crookedMembers F ∪ ordinaryRows F) ∪ nonunitRows F := by
    intro A ha
    by_cases hp : NonemptyAP A
    · by_cases hi : A ∈ ordinaryRows F
      · exact mem_union_left _ (mem_union_right _ hi)
      exact mem_union_right _ (mem_filter.mpr ⟨ha,hmin A ha,hp,hi⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,hp⟩))
  have hh := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hr := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hr
  have hn' : (14400:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  rw [← add_div,div_lt_iff₀ (by positivity)] at hc
  have eq : 2*n.choose 2+n = n^2 := by
    clear * - n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 from rfl]
      nlinarith
  have he := congrArg (Nat.cast : ℕ → ℝ) eq
  push_cast at he
  have hle : (F.card:ℝ) ≤ (n.choose 2:ℝ)+1 := by
    nlinarith only [hr,he,hc,nonunit hn hF,hn',mul_le_mul_of_nonneg_left hn' hn0.le]
  exact_mod_cast hle

#print axioms rounded
#print axioms occupied_scaled
#print axioms nonunit
#print axioms finish
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
