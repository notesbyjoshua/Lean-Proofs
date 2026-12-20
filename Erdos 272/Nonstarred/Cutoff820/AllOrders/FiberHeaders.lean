import Nonstarred.Cutoff820.AllOrders.FiberBudget
import Nonstarred.Cutoff820.AllOrders.FiberDirect

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

theorem every_complete {f : ℕ → Bool} {l k : ℕ}
    (h : ∀ n, l ≤ n → n < l+k → f n) : every f l k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [every,Bool.and_eq_true]
    exact ⟨h l le_rfl (by omega),ih (fun n hl hu => h n (by omega) (by omega))⟩

def Cover.headers (f : Label → Bool) : Cover → Bool
  | .empty _ => true
  | .leaf b => f b
  | .fork b _ _ lo hi => f b && lo.headers f && hi.headers f

theorem Cover.headers_sound {f : Label → Bool} {t : Cover}
    (hc : t.headers f) (hs : ∀ b, f b → headerRange b) :
    t.all (fun b => headerRange b = true) := by
  induction t with
  | empty => trivial
  | leaf b => exact hs b hc
  | fork b d m lo hi il ir =>
    simp only [headers,Bool.and_eq_true] at hc
    exact ⟨hs b hc.1.1,il hc.1.2,ir hc.2⟩

def rateTest (rates : List DirectRate) (b : Label) : Bool :=
  decide (820 ≤ b.box.l ∧ b.box.N ≤ 999) &&
    rates.any (fun r => Nat.beq b.box.a r.a &&
      every (fun n => Nat.ble b.goal (r.floor n)) b.box.l (b.box.N+1-b.box.l))

theorem rate_sound (rates : List DirectRate) (b : Label) (h : rateTest rates b) :
    headerRange b := by
  simp only [rateTest,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨hl,hu⟩,r,_,ha,hc⟩ := h
  have he : b.box.a = r.a := Nat.eq_of_beq_eq_true ha
  apply every_complete
  intro n hn hN
  have hv : b.goal ≤ r.floor n := Nat.le_of_ble_eq_true (every_sound (n := n) (f := fun j => Nat.ble b.goal (r.floor j)) hc hn hN)
  have hn' : n ≤ 999 := by omega
  rw [headerOK,decide_eq_true_eq,he,allowance,if_pos (by omega : n < 1000)]
  exact (Nat.mul_le_mul_right (n^2) hv).trans (r.price (hl.trans hn) hn')

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem direct_header_tests :
    direct.all (fun g => g.tree.headers (rateTest directRates)) = true := by decide +kernel

theorem direct_headers (g : Root) (hg : g ∈ direct) :
    g.tree.all (fun b => headerRange b = true) :=
  Cover.headers_sound (List.all_eq_true.mp direct_header_tests g hg) (rate_sound directRates)

#print axioms every_complete
#print axioms Cover.headers_sound
#print axioms rate_sound
#print axioms direct_header_tests
#print axioms direct_headers

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
