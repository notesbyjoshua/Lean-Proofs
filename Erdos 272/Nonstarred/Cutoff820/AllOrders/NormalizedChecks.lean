import Nonstarred.Cutoff820.AllOrders.NormalizedData

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized

def Tree.verify (test : Node → Bool) : Tree → Bool
  | .empty _ => true
  | .leaf b => test b
  | .fork b _ _ lo hi => test b && lo.verify test && hi.verify test

theorem Tree.verified {test : Node → Bool} {t : Tree} (h : t.verify test) :
    t.all (fun b => test b = true) := by
  induction t with
  | empty _ => trivial
  | leaf _ => exact h
  | fork b _ _ _ _ il ir =>
    simp only [verify,Bool.and_eq_true] at h
    exact ⟨h.1.1,il h.1.2,ir h.2⟩

theorem Tree.imp {P Q : Node → Prop} {t : Tree} (h : t.all P)
    (he : ∀ b, P b → Q b) : t.all Q := by
  induction t with
  | empty _ => trivial
  | leaf b => exact he b h
  | fork b _ _ _ _ il ir =>
    simp only [all] at *
    exact ⟨he b h.1,il h.2.1,ir h.2.2⟩

def slot (n k : ℕ) := k*(n-2)-k*(k-1)/2

def tailSlots (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tailSlots n k i + slot (n-1-i) k

def firstWeight (b : Box) :=
  slot b.l b.B + tailSlots b.l (b.A-1) (b.A-1)

def fourStock (n : ℕ) :=
  let tri := fun k : ℕ => k*(k+1)/2
  tri (n+1-4) - tri (n/2+1-4) - tri ((n-1)/2+1-4)

/-- The first ordinary test is for the left endpoint. The second
covers the continuous upper envelope starting at the next integer. -/
def baseTest (b : Node) : Bool :=
  let q := b.box
  decide (820 ≤ q.l ∧ 4 ≤ q.a ∧ q.A ≤ 162 ∧ q.B ≤ 162 ∧
    scale*firstWeight q ≤ b.W*q.l^2 ∧
    scale*fourStock q.l ≤ b.cap*q.l^2 ∧
    scale*((q.l+2)^2-24) ≤ 4*b.cap*(q.l+1)^2)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem direct_base : direct.all (fun g => g.tree.verify baseTest) = true := by decide +kernel
theorem bridge_base : bridge.all (fun g => g.tree.verify baseTest) = true := by decide +kernel

theorem base_verified {n : ℕ} {g : Group}
    (hg : g ∈ (if n < 1000 then direct else bridge)) :
    g.tree.all (fun b => baseTest b = true) := by
  apply Tree.verified
  split at hg
  · exact List.all_eq_true.mp direct_base g hg
  exact List.all_eq_true.mp bridge_base g hg

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized
