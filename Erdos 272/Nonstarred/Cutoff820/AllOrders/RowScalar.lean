import Nonstarred.Cutoff820.AllOrders.FiberHeaders
import Nonstarred.Cutoff820.AllOrders.WideBase

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

variable {H H' : ℕ}

def compareGoal (q : Box) (i : Interval) (t : Table) (n goal : ℕ) : Bool :=
  let b := { i.band n q.a with goal := goal }
  if b.hi < b.lo then true else
    let v := b.run (t.stage q i n 0) (t.weight q n 1) (i.last q 0)
    v.good || (decide (i.stage = 1) && (b.run (t.stage q i n 1) v.Y i.j).good)

theorem endpoint_mono (h : H ≤ H') {a b u f Z : ℕ} (he : endpoint a b H u f Z) :
    endpoint a b H' u f Z := by
  simp only [endpoint,decide_eq_true_eq] at *
  have : f*(H+1) ≤ f*(H'+1) := Nat.mul_le_mul_left f (Nat.succ_le_succ h)
  omega

theorem run_mono (s : Stage) (Y : ℕ) (r : Band) (h : H ≤ H') (j : ℕ) :
    let v := ({r with goal := H} : Band).run s Y j
    let v' := ({r with goal := H'} : Band).run s Y j
    v.toState = v'.toState ∧ (v.good → v'.good) := by
  induction j with
  | zero =>
    simp only [Band.run,decide_eq_true_eq]
    exact ⟨trivial,fun hc => hc.trans h⟩
  | succ j ih =>
    obtain ⟨he,hg⟩ := ih
    simp only [Band.run,Band.update,he,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨trivial,?_⟩
    rintro ((hc|hc)|hc)
    · exact Or.inl (Or.inl (hg hc))
    · exact Or.inl (Or.inr (hc.trans h))
    exact Or.inr (endpoint_mono h hc)

theorem compare_mono (q : Box) (i : Interval) (t : Table) (n : ℕ) (h : H ≤ H')
    (hc : compareGoal q i t n H) : compareGoal q i t n H' := by
  have he := run_mono (t.stage q i n 0) (t.weight q n 1) (i.band n q.a) h (i.last q 0)
  simp only [compareGoal,Bool.or_eq_true,Bool.and_eq_true] at hc ⊢
  split at hc
  next hh => rw [if_pos hh]
  next hh =>
    rw [if_neg hh]
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hc ⊢
    rcases hc with hu|⟨hs,hu⟩
    · exact Or.inl (he.2 hu)
    rw [he.1] at hu
    exact Or.inr ⟨hs,(run_mono _ _ _ h _).2 hu⟩

def exactBudget (n a : ℕ) :=
  choose2 n - if n < 1000 then simpleStock n a + gapCeiling a (n-1)
              else min (Wide.base n) (simpleStock n a + choose3 a)

/-- The header is a cheap universal lower bound. Only run the stock
calculation when a particular comparison needs the extra units. -/
def rowTest (b : Label) (i : Interval) (t : Table) (n : ℕ) :=
  compareGoal b.box i t n (left b.goal n) ||
    compareGoal b.box i t n (exactBudget n b.box.a)

#print axioms endpoint_mono
#print axioms run_mono
#print axioms compare_mono
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
