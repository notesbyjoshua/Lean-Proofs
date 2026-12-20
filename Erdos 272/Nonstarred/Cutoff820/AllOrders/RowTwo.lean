import Nonstarred.Cutoff820.AllOrders.RowAssembly
import Nonstarred.Cutoff820.AllOrders.RowCache
import Nonstarred.Cutoff820.AllOrders.RowPackets

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Contact

def twoTable (q : Box) (w c : ℕ) : Table :=
  ⟨fun j => if j = 1 then firstWeight q else w,Fees.column,fun _ _ => c⟩

def Solved (q : Box) (i : Interval) :=
  ∃ t, WeightOK q t 1 ∧ NumericStage q i t 0 ∧
    (i.stage = 1 → NumericStage q i t 1) ∧ passes q i t

def fullTest (q : Box) (i : Interval) (t : Table) :=
  every (fun n => compareGoal q i t n (exactBudget n q.a)) q.l (q.N+1-q.l)

theorem second {q : Box} {i : Interval} {w c u v : ℕ}
    (hb : 820 ≤ q.l ∧ q.l ≤ q.N ∧ q.N ≤ 14399 ∧ 7 ≤ q.a ∧ q.a ≤ 34)
    (hi : i.stage = 0 ∧ i.j = 2) (he : q.A-1 = q.B → u = v)
    (hw : firstWeight q + (q.B*u + excessAt q.N 2 u (q.N-1)) +
      (q.A-1)*((q.A-1)*v + excessAt q.N 2 v (q.N-1)) ≤ w)
    (hl : NumericLow q i (twoTable q w c) 0 1)
    (ht : fullTest q i (twoTable q w c)) : Solved q i := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb
  rw [excess_eq (by omega : 1 ≤ q.N),excess_eq (by omega : 1 ≤ q.N)] at hw
  have hW : WeightOK q (twoTable q w c) 2 :=
    weight_ok h₃ (by decide) (by decide) he hw
  have hF : WeightOK q (twoTable q w c) 1 := by simp [WeightOK,twoTable]
  have hh : i.last q 0 = 2 := by simp [Interval.last,hi.1,hi.2]
  refine ⟨twoTable q w c,hF,⟨h₄,rfl,?_,?_,?_⟩,fun h => by omega,?_⟩
  · intro j hj _
    exact fee_pos h₄ (by omega) j hj
  · intro j hj hu
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact hF
    exact hW
  · intro j hj hu _
    rwa [show j = 1 by omega]
  apply every_complete
  intro n hn hN
  unfold fullTest at ht
  have hx := every_sound ht hn hN
  rw [budget_eq (h₁.trans hn) (by omega) (fun _ => h₅)] at hx
  exact hx

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem direct_second :
    Solved ⟨820,909,9,11,9,25⟩ ⟨191411204,203460917,0,2,794,1⟩ := by
  refine second (w := 102182) (c := 82778) (u := 6) (v := 9)
    (by decide) (by decide) (by decide) ?_ (Pitch.low5_0_1 rfl) ?_
  · rw [fast_eq (N := 909) v909_2_ok,fast_eq (N := 909) v909_2_ok]
    decide +kernel
  decide +kernel

theorem wide_second :
    Solved ⟨1000,1062,8,10,8,43⟩ ⟨217710243,231344080,0,2,990,1⟩ := by
  refine second (w := 123360) (c := 93548) (u := 6) (v := 10)
    (by decide) (by decide) (by decide) ?_ (Pitch.low486_0_1 rfl) ?_
  · rw [fast_eq (N := 1062) v1062_2_ok,fast_eq (N := 1062) v1062_2_ok]
    decide +kernel
  decide +kernel

/-- A checked row can be reused wherever the same box and interval occur. -/
structure CertifiedRow where
  box : Box
  interval : Interval
  ok : Solved box interval

def extraRows : List CertifiedRow :=
  [⟨_,_,direct_second⟩,⟨_,_,wide_second⟩]

def Unlisted (rows : List CertifiedRow) (b : Label) :=
  ∀ i ∈ b.intervals, i.check b.box i.p b.cap → firstOnly i = false →
    (∀ r ∈ rows, r.box = b.box → r.interval ≠ i) → Solved b.box i

theorem include_rows {rows : List CertifiedRow} {b : Label} (h : Unlisted rows b) :
    Remaining b := by
  intro i hi hc hf
  by_cases he : ∃ r ∈ rows, r.box = b.box ∧ r.interval = i
  · obtain ⟨r,_,hq,hr⟩ := he
    have ho := r.ok
    rw [hq,hr] at ho
    exact ho
  exact h i hi hc hf (fun r hr hq hu => he ⟨r,hr,hq,hu⟩)

theorem exact_of_unlisted
    (hd : ∀ g ∈ direct, g.tree.all (Unlisted extraRows))
    (hw : ∀ g ∈ wide, g.tree.all (Unlisted extraRows))
    (n : ℕ) (hn : 820 ≤ n) : ExactValue n (n.choose 2 + 1) := by
  apply exact_of_remaining _ _ n hn
  · exact fun g hg => Cover.combine (hd g hg) (hd g hg) fun _ h _ => include_rows h
  exact fun g hg => Cover.combine (hw g hg) (hw g hg) fun _ h _ => include_rows h

#print axioms include_rows
#print axioms exact_of_unlisted
#print axioms second
#print axioms direct_second
#print axioms wide_second
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
