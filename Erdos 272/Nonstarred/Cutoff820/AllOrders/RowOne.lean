import Nonstarred.Cutoff820.AllOrders.RowScalar
import Nonstarred.Cutoff820.AllOrders.FinitePrices

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

def single (b : Label) : Table := ⟨fun _ => firstWeight b.box,Fees.column,fun _ _ => 0⟩

def firstOnly (i : Interval) := Nat.beq i.stage 0 && Nat.beq i.j 1

def oneTest (b : Label) := b.intervals.all fun i =>
  !firstOnly i || (decide (820 ≤ b.box.l ∧ b.box.N ≤ 14399 ∧
    7 ≤ b.box.a ∧ b.box.a ≤ 34) &&
    every (rowTest b i (single b)) b.box.l (b.box.N+1-b.box.l))

set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem fee_pos_check : every (fun a => decide (0 < Fees.column a 1)) 7 156 = true := by
  decide +kernel

theorem fee_pos {a : ℕ} (ha : 7 ≤ a) (hu : a ≤ 162) (j : ℕ) (hj : 1 ≤ j) :
    0 < Fees.column a j := by
  have h := every_sound fee_pos_check ha (by omega)
  exact (of_decide_eq_true h).trans_le (Fees.column_mono ha hu hj)

theorem one_direct : direct.all (fun g => g.tree.headers oneTest) = true := by decide +kernel

theorem one_wide : wide.all (fun g => g.tree.headers oneTest) = true := by decide +kernel

#print axioms fee_pos_check
#print axioms fee_pos
#print axioms one_direct
#print axioms one_wide

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
