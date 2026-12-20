import Nonstarred.Cutoff820.AllOrders.RowAssembly
import Nonstarred.Cutoff820.AllOrders.RowPitch
import Nonstarred.Cutoff820.AllOrders.RowFast

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Batch

def entry (x j : ℕ) := (x >>> (32*(j-1))) % 4294967296

def table (w c r : ℕ) : Table :=
  ⟨entry w,Fees.column,fun a => entry (if a = 0 then c else r)⟩

/-- The conjunction from 1 through k, with a canonical order for
constructing a proof from separately verified numerical columns. -/
def Through (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | k+1 => Through P k ∧ P (k+1)

theorem applyThrough {P : ℕ → Prop} {k j : ℕ}
    (h : Through P k) (hl : 1 ≤ j) (hu : j ≤ k) : P j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Through] at h
    rcases eq_or_lt_of_le hu with rfl|ht
    · exact h.2
    exact ih h.1 (by omega)

variable {q : Box} {i : Interval} {w c r a j u v x y H : ℕ}

theorem first (h : firstWeight q ≤ entry w 1) : WeightOK q (table w c r) 1 := by
  rw [WeightOK,if_pos rfl]
  exact h

theorem higher (hn : q.N ≤ 14399) (hl : 2 ≤ j) (hj : j ≤ 7)
    (he : q.A-1 = q.B → u = v)
    (hx : Contact.excess q.N j u = x) (hy : Contact.excess q.N j v = y)
    (hh : firstWeight q + (q.B*u + x) + (q.A-1)*((q.A-1)*v + y) ≤ entry w j) :
    WeightOK q (table w c r) j := by
  apply Contact.weight_ok hn hl hj he
  rw [hx,hy]
  exact hh

def Need (q : Box) (i : Interval) (t : Table) (a j : ℕ) :=
  i.pick a j → NumericLow q i t a j

theorem unpicked {t : Table} (h : i.pick a j = false) : Need q i t a j := by
  intro hp
  rw [h] at hp
  contradiction

theorem stage (hb : 7 ≤ lowerSize q a ∧ lowerSize q a ≤ 162)
    (hw : Through (WeightOK q (table w c r)) (i.last q a))
    (hl : Through (Need q i (table w c r) a) (i.last q a-1)) :
    NumericStage q i (table w c r) a := by
  refine ⟨hb.1,rfl,fun j h _ => fee_pos hb.1 hb.2 j h,
    fun _ h h' => applyThrough hw h h',?_⟩
  intro j hj hk
  have hn := applyThrough hl hj (by omega)
  exact hn

def label (q : Box) (H : ℕ) : Label := ⟨q,0,0,H,0,[],0⟩

def Ready (q : Box) (i : Interval) (H : ℕ) : Prop :=
  headerRange (label q H) →
    ∃ t, WeightOK q t 1 ∧ NumericStage q i t 0 ∧
      (i.stage = 1 → NumericStage q i t 1) ∧ passes q i t

theorem finish {t : Table}
    (hb : 820 ≤ q.l ∧ q.N ≤ 14399 ∧ (q.l < 1000 → q.a ≤ 34))
    (hf : WeightOK q t 1) (hc : NumericStage q i t 0)
    (hr : i.stage = 1 → NumericStage q i t 1)
    (ht : every (rowTest (label q H) i t) q.l (q.N+1-q.l)) : Ready q i H := by
  intro hh
  exact ⟨t,hf,hc,hr,rows_pass (b := label q H) hh hb.1 hb.2.1 hb.2.2 ht⟩

structure Checked where
  box : Box
  interval : Interval
  goal : ℕ
  ok : Ready box interval goal

def matchesRow (b : Label) (i : Interval) (s : Checked) : Bool :=
  let z := s.interval
  Nat.beq z.p i.p && Nat.beq z.e i.e && Nat.beq z.stage i.stage &&
    Nat.beq z.j i.j && Nat.beq z.u i.u && Nat.beq z.mask i.mask &&
    Nat.beq s.goal b.goal && decide (s.box = b.box)

theorem matches_sound {b : Label} {s : Checked} (hm : matchesRow b i s) :
    Ready b.box i b.goal := by
  simp only [matchesRow,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,he⟩,hs⟩,hj⟩,hu⟩,hk⟩,hg⟩,hb⟩ := hm
  have hi : s.interval = i := by
    cases s with
    | mk q z H h =>
      cases z
      cases i
      simp_all
  rw [← hi,← hg,← hb]
  exact s.ok

def covered (lookup : ℕ → List Checked) (b : Label) : Bool :=
  b.intervals.all fun i => firstOnly i || (lookup (i.p % 257)).any (matchesRow b i)

theorem covered_sound {lookup : ℕ → List Checked} {b : Label}
    (hh : headerRange b) (hc : covered lookup b) : Remaining b := by
  intro z hz _ hf
  have ht := List.all_eq_true.mp hc z hz
  simp only [hf,Bool.false_or,List.any_eq_true] at ht
  obtain ⟨s,_,hs⟩ := ht
  exact matches_sound hs hh

theorem rows {roots : List Root} {lookup : ℕ → List Checked}
    (headers : ∀ g ∈ roots, g.tree.all (fun b => headerRange b = true))
    (h : roots.all (fun g => g.tree.headers (covered lookup)) = true) :
    ∀ g ∈ roots, g.tree.all Remaining := by
  intro g hg
  exact Cover.combine (headers g hg) (Cover.lift_test (List.all_eq_true.mp h g hg))
    (fun _ hh hc => covered_sound hh hc)

#print axioms applyThrough
#print axioms higher
#print axioms stage
#print axioms finish
#print axioms matches_sound
#print axioms covered_sound
#print axioms rows

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.Batch
