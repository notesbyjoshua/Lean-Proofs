import Nonstarred.Cutoff820.AllOrders.Completion
import Nonstarred.Cutoff820.AllOrders.PitchSum
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset

theorem tail_full {a b w : ℕ} {z l : ℝ} (hw : w ≤ b)
    (hz : z*((a : ℝ)+b) ≤ w) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hh : 1600 ≤ a+b) (hc : tailOK z l) :
    ((a : ℝ)+1)*(b+1-(w : ℝ)) ≤ l*fullPairs a b w := by
  have hr : (↑(w-1 : ℕ) : ℝ) = max ((w : ℝ)-1) 0 := by
    rcases w with _|w
    · norm_num
    · simp
  have hs := (primitive_sieve a b (w-1) (by omega)).trans
    (Nat.cast_le.mpr (reserve_le a b w hw))
  have hd := (Rat.cast_le (K := ℝ)).mpr hs
  push_cast at hd
  exact pitch_tail (Nat.cast_nonneg a) (Nat.cast_nonneg b) (Nat.cast_nonneg w)
    (by exact_mod_cast hw) hr hz hl hl' (by exact_mod_cast hh) hc le_rfl hd

/-- Passing from the completed rectangle to actual rows, each missing
slot can reduce the primitive pair count by at most one. -/
theorem tail_rows {a b w G D : ℕ} {z l : ℝ} (hw : w ≤ b)
    (hz : z*((a : ℝ)+b) ≤ w) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hh : 1600 ≤ a+b) (hc : tailOK z l)
    (hg : G ≤ (a+1)*(b+1-w))
    (hcomp : fullPairs a b w + G ≤ D + (a+1)*(b+1-w)) : (G : ℝ) ≤ l*D := by
  have h := tail_full hw hz hl hl' hh hc
  have h₁ : (G : ℝ) ≤ ((a : ℝ)+1)*(b+1-(w : ℝ)) := by
    have h' : (G : ℝ) ≤ ↑((a+1)*(b+1-w) : ℕ) := by exact_mod_cast hg
    push_cast [Nat.cast_sub (show w ≤ b+1 by omega)] at h'
    exact h'
  have h₂ : (fullPairs a b w : ℝ) + G ≤ (D : ℝ) + ((a : ℝ)+1)*(b+1-(w : ℝ)) := by
    have h' : (↑(fullPairs a b w + G) : ℝ) ≤ ↑(D + (a+1)*(b+1-w) : ℕ) := by
      exact_mod_cast hcomp
    push_cast [Nat.cast_sub (show w ≤ b+1 by omega)] at h'
    exact h'
  linarith only [h,mul_le_mul_of_nonneg_left h₂ hl,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hl')]

theorem grid_tail {a b w : ℕ} {z l : ℝ} {G : Grid} (hw : w ≤ b)
    (hz : z*((a : ℝ)+b) ≤ w) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hh : 1600 ≤ a+b) (hc : tailOK z l)
    (hg : G ⊆ slots a b w) (ha : ∃ y, (a,y) ∈ G) :
    (G.card : ℝ) ≤ l*actual a b w G := by
  have hs := slots_le a b w
  exact tail_rows hw hz hl hl' hh hc ((card_le_card hg).trans hs)
    ((completion hw hg ha).trans (Nat.add_le_add_left hs _))

#print axioms grid_tail
#print axioms tail_full
#print axioms tail_rows
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
