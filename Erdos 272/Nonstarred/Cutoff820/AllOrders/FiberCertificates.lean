import Nonstarred.Cutoff820.AllOrders.FiberHeaders
import Nonstarred.Cutoff820.AllOrders.FiberPacking
import Nonstarred.Cutoff820.AllOrders.FiberAssembly

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
open Finset
open scoped Classical

variable {n r s c a : ℕ} {K : Finset ℕ} {F : Finset (Finset ℕ)}
variable {q : Box} {i : Interval} {t : Table} {b : Label}

/-- All inputs here are numbers or functions of numbers. A chosen pitch
witness serves the entire order range, even if the winning column varies. -/
def NumericLow (q : Box) (i : Interval) (t : Table) (a j : ℕ) : Prop :=
  let m := lowerSize q a
  2*j+2 ≤ m ∧ ∃ (pairCost : Bool) (Δ : ℕ) (ext cap : ℕ → ℕ),
    (pairCost → a = 0) ∧
    (∀ v, q.l ≤ v → v ≤ q.N →
      stockValue v m - forced i.p v (lossAt pairCost m v) ≤ Δ) ∧
    PitchTests q.N q.l m j (forced i.p q.l (lossAt pairCost m q.N)) Δ ext cap ∧
    pitchSum q.N m j ext cap ≤ t.low a j

structure NumericStage (q : Box) (i : Interval) (t : Table) (a : ℕ) : Prop where
  lower : 7 ≤ lowerSize q a
  fees : t.fees (lowerSize q a) = Fees.column (lowerSize q a)
  pos : ∀ j, 1 ≤ j → j ≤ i.last q a → 0 < t.fees (lowerSize q a) j
  weights : ∀ j, 1 ≤ j → j ≤ i.last q a → WeightOK q t j
  selected : ∀ j, 1 ≤ j → j < i.last q a → i.pick a j → NumericLow q i t a j

def NumericRows (b : Label) : Prop :=
  ∀ i ∈ b.intervals, i.check b.box i.p b.cap →
    ∃ t, WeightOK b.box t 1 ∧ NumericStage b.box i t 0 ∧
      (i.stage = 1 → NumericStage b.box i t 1) ∧ passes b.box i t

theorem NumericStage.sound (h : NumericStage q i t a) (H : Witness n r s c K F)
    (hi : q.inside n r s) (hb : q.B ≤ 162) (hp : i.p*n^2 ≤ scale*ordinary F) :
    StageOK q i t F c a := by
  refine ⟨h.fees,h.pos,h.weights,?_⟩
  intro j hj hlast hpick
  obtain ⟨hm,pairCost,Δ,ext,cap,hr,hd,ht,hc⟩ := h.selected j hj hlast hpick
  have hl := h.lower
  have he : ∀ A ∈ crookedMembers F, A ∉ exceptions F c q a → lowerSize q a ≤ A.card := by
    by_cases h0 : a = 0
    · simp only [lowerSize,exceptions,h0,if_true] at hl ⊢
      exact (H.common (by omega : 2 ≤ q.a) hi.2.2.1).2.1
    simp only [lowerSize,exceptions,if_neg h0]
    exact (H.rooted hi.2.2.2.2.1 hi.2.2.2.2.2 (by have := H.lower; omega)).2
  have hf : pairCost → lowerSize q a ≤ r := by
    intro hx
    simp only [lowerSize,hr hx,if_true]
    exact hi.2.2.1
  exact selected_bound H hi.1 hi.2.1 hm (by omega) he hp hf (hd n hi.1 hi.2.1) ht hc

theorem NumericRows.pending (h : NumericRows b) (H : Witness n r s c K F)
    (hh : headerRange b) : Pending n r s F b := by
  intro ht hi
  have hb : b.box.B ≤ 162 := by
    simp only [baseTest,Label.header,decide_eq_true_eq] at ht
    exact ht.2.2.2.1
  refine H.pending ⟨hh,?_⟩ ht hi
  intro i hm hx hl hu
  have hp := (fiber_iff.mp ⟨hl,hu⟩).1
  obtain ⟨t,hw,h₀,h₁,hs⟩ := h i hm hx
  refine ⟨t,hw,h₀.sound H hi hb hp,fun he => ?_,hs⟩
  exact ⟨(h₁ he).lower,(h₁ he).sound H hi hb hp⟩

theorem Cover.combine {t : Cover} {P Q R : Label → Prop}
    (hp : t.all P) (hq : t.all Q) (f : ∀ b, P b → Q b → R b) : t.all R := by
  induction t with
  | empty _ => trivial
  | leaf b => exact f b hp hq
  | fork b _ _ _ _ il ir =>
    simp only [all] at hp hq ⊢
    exact ⟨f b hp.1 hq.1,il hp.2.1 hq.2.1,ir hp.2.2 hq.2.2⟩

def DirectRows := ∀ g ∈ direct, g.tree.all NumericRows
def WideRows := ∀ g ∈ wide, g.tree.all NumericRows
def WideHeaders := ∀ g ∈ wide, g.tree.all (fun b => headerRange b = true)

/-- No remaining input refers to an admissible family. -/
theorem upper_of_numbers (hd : DirectRows) (hw : WideRows) (hh : WideHeaders)
    (hn : 820 ≤ n) (hF : Admissible n F) : F.card ≤ n.choose 2 + 1 := by
  by_contra! hbig
  obtain ⟨r,s,c,K,H,g,hg,_,_,bad⟩ := obstruction hn hF hbig
  apply bad
  split at hg
  · exact Cover.combine (hd g hg) (direct_headers g hg) (fun _ hr hb => hr.pending H hb)
  exact Cover.combine (hw g hg) (hh g hg) (fun _ hr hb => hr.pending H hb)

theorem exact_of_numbers (hd : DirectRows) (hw : WideRows) (hh : WideHeaders)
    (n : ℕ) (hn : 820 ≤ n) : ExactValue n (n.choose 2 + 1) :=
  ⟨lowerBound n (by omega),fun _ hF => upper_of_numbers hd hw hh hn hF⟩

#print axioms NumericStage.sound
#print axioms NumericRows.pending
#print axioms Cover.combine
#print axioms upper_of_numbers
#print axioms exact_of_numbers

end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
