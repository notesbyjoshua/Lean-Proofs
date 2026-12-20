import Nonstarred.Cutoff820.AllOrders.WideData
import Nonstarred.Cutoff820.AllOrders.WideSavings
import Nonstarred.Cutoff820.AllOrders.FiberHeaders

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Wide

def planTest (b : Label) : Bool :=
  checkedPlans.any fun c =>
    Nat.beq c.plan.l b.box.l && Nat.beq c.plan.N b.box.N &&
    Nat.beq c.plan.a b.box.a && Nat.beq c.plan.H b.goal

theorem plan_sound (b : Label) (hc : planTest b) : headerRange b := by
  simp only [planTest,List.any_eq_true,Bool.and_eq_true,Nat.beq_eq] at hc
  obtain ⟨c,_,⟨⟨hl,hN⟩,ha⟩,hH⟩ := hc
  have h := c.ok
  simp only [Plan.check,Bool.and_eq_true] at h
  have h₀ := Nat.le_of_ble_eq_true h.1.1.1
  apply every_complete
  intro n hn hu
  rw [headerOK,decide_eq_true_eq,allowance,if_neg (by omega : ¬ n < 1000),
    ← ha,← hH]
  exact Plan.sound c.ok (by omega) (by omega)

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem plans_cover : wide.all (fun g => g.tree.headers planTest) = true := by decide +kernel

theorem wide_headers (g : Root) (hg : g ∈ wide) :
    g.tree.all (fun b => headerRange b = true) :=
  Cover.headers_sound (List.all_eq_true.mp plans_cover g hg) plan_sound

#print axioms plan_sound
#print axioms plans_cover
#print axioms wide_headers
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
