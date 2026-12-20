import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled

/-- The coefficient of the weight vanishes at b=120, so the price can be
capped there. The same slope works across all ordinary-row densities. -/
def check (b : ℕ) : Bool :=
  let h := (b:ℚ)-5
  let L := 1/h+1/(2*h-4)+20*(11+5/h)/14400+4/(h*(h-4))
  let w := 27/2400+((b:ℚ)+1)^2/14400
  decide (1/6+(9/10:ℚ)^3/12+2/14400 + 9/10*(1/14400+4*L/5) +
    (9/50-(if b < 54 then 0 else (b:ℚ)^2/80000))*(21/20*w) < 9/10*(3378/10000))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem passed : (List.range 91).all (fun i => check (i+30)) = true := by decide +kernel

noncomputable def low (b : ℕ) : ℝ :=
  let h := (b:ℝ)-5
  1/h+1/(2*h-4)+20*(11+5/h)/14400+4/(h*(h-4))

noncomputable def weight (b : ℕ) : ℝ := 21/20*(27/2400+((b:ℝ)+1)^2/14400)
noncomputable def price (b : ℕ) : ℝ := if b < 54 then 0 else (b:ℝ)^2/80000
noncomputable def stock : ℝ := 1/6+(9/10:ℝ)^3/12+2/14400

theorem numbers {b : ℕ} (hb : 30 ≤ b) (hu : b ≤ 120) :
    stock + 9/10*(1/14400+4*low b/5) + (9/50-price b)*weight b < 9/10*(3378/10000) := by
  have h := List.all_eq_true.mp passed (b-30) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hb] at h
  unfold check at h
  have hr := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
  by_cases he : b < 54 <;> simp only [price,he,↓reduceIte] at hr ⊢ <;>
    push_cast at hr <;> exact hr
/-- C and P are normalized counts of crooked rows and ordinary rows.
The price input uses the triple stock at one height. -/
theorem comparison {b : ℕ} (hb : 30 ≤ b) (hu : b ≤ 120) {C P : ℝ}
    (cost : price b * (5*C - 5/14400 - 4*low b) + 9/10*P ≤ stock)
    (contacts : b < 120 → 5*C - 5/14400 - 4*low b ≤ weight b) :
    C + P < 3378/10000 := by
  have extra : (9/50-price b)*(5*C - 5/14400 - 4*low b) ≤ (9/50-price b)*weight b := by
    rcases lt_or_eq_of_le hu with h|rfl
    · have hh : (b:ℝ) ≤ 120 := by exact_mod_cast hu
      have hp : price b ≤ 9/50 := by
        unfold price
        split
        · norm_num
        linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b) hh 2]
      exact mul_le_mul_of_nonneg_left (contacts h) (sub_nonneg.mpr hp)
    norm_num [price]
  linarith only [numbers hb hu,extra,cost]

#print axioms passed
#print axioms numbers
#print axioms comparison
end Erdos272.Nonstarred.Cutoff820.AllOrders.Scaled
