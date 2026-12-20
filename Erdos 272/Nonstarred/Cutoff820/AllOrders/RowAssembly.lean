import Nonstarred.Cutoff820.AllOrders.WideHeaders
import Nonstarred.Cutoff820.AllOrders.RowOne
import Nonstarred.Cutoff820.AllOrders.FiberCertificates

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber

variable {b : Label} {n a : ℕ} {i : Interval} {t : Table}

theorem wideHeaders : WideHeaders := wide_headers

theorem budget_eq (hl : 820 ≤ n) (hu : n ≤ 14399) (ha : n < 1000 → a ≤ 34) :
    exactBudget n a = choose2 n - allowance n a := by
  unfold exactBudget allowance
  rw [simple_stock]
  split
  next h => rw [max_gap_eq (ha h) (by omega) (by omega)]
  next h => rw [Wide.base_eq (by omega) hu]

theorem rows_pass (hh : headerRange b) (hl : 820 ≤ b.box.l)
    (hu : b.box.N ≤ 14399) (ha : b.box.l < 1000 → b.box.a ≤ 34)
    (ht : every (rowTest b i t) b.box.l (b.box.N+1-b.box.l)) : passes b.box i t := by
  apply every_complete
  intro n hn hN
  have hc := every_sound ht hn hN
  have he := every_sound hh hn hN
  simp only [headerOK,decide_eq_true_eq] at he
  have h₁ : left b.goal n ≤ choose2 n - allowance n b.box.a :=
    (up_spec (by decide : 0 < scale)).mpr he
  rw [rowTest,Bool.or_eq_true] at hc
  change compareGoal b.box i t n (choose2 n - allowance n b.box.a)
  rcases hc with hc|hc
  · exact compare_mono _ _ _ _ h₁ hc
  rw [budget_eq (hl.trans hn) (by omega) (fun h => ha (by omega))] at hc
  exact hc

def Remaining (b : Label) : Prop :=
  ∀ i ∈ b.intervals, i.check b.box i.p b.cap → firstOnly i = false →
    ∃ t, WeightOK b.box t 1 ∧ NumericStage b.box i t 0 ∧
      (i.stage = 1 → NumericStage b.box i t 1) ∧ passes b.box i t

theorem complete_one (hh : headerRange b) (ho : oneTest b)
    (hr : Remaining b) : NumericRows b := by
  intro i hi hc
  cases hf : firstOnly i with
  | false => exact hr i hi hc hf
  | true =>
    have ht := List.all_eq_true.mp ho i hi
    simp only [hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hl,hu,hm,ha⟩,ht⟩ := ht
    have hp := rows_pass hh hl hu (fun _ => ha) ht
    simp only [firstOnly,Bool.and_eq_true,Nat.beq_eq] at hf
    have hw : WeightOK b.box (single b) 1 := by simp [WeightOK,single]
    refine ⟨single b,hw,?_,fun e => by omega,hp⟩
    have he : i.last b.box 0 = 1 := by simp [Interval.last,hf.1,hf.2]
    refine ⟨hm,rfl,fun j hj _ => fee_pos hm (by omega) j hj,?_,?_⟩
    · intro j hj hj'
      rwa [show j = 1 by omega]
    intro j hj hj'
    omega

theorem Cover.lift_test {f : Label → Bool} {g : Cover} (h : g.headers f) :
    g.all (fun b => f b = true) := by
  induction g with
  | empty _ => trivial
  | leaf _ => exact h
  | fork b _ _ _ _ il ir =>
    simp only [headers,Bool.and_eq_true] at h
    exact ⟨h.1.1,il h.1.2,ir h.2⟩

def DirectRest := ∀ g ∈ direct, g.tree.all Remaining
def WideRest := ∀ g ∈ wide, g.tree.all Remaining

theorem direct_rows (h : DirectRest) : DirectRows := by
  intro g hg
  have h₁ := Cover.lift_test (List.all_eq_true.mp one_direct g hg)
  have h₂ := Cover.combine (R := fun b => Remaining b → NumericRows b)
    (direct_headers g hg) h₁ (fun _ hh ho => complete_one hh ho)
  exact Cover.combine h₂ (h g hg) (fun _ f x => f x)

theorem wide_rows (h : WideRest) : WideRows := by
  intro g hg
  have h₁ := Cover.lift_test (List.all_eq_true.mp one_wide g hg)
  have h₂ := Cover.combine (R := fun b => Remaining b → NumericRows b)
    (wide_headers g hg) h₁ (fun _ hh ho => complete_one hh ho)
  exact Cover.combine h₂ (h g hg) (fun _ f x => f x)

theorem exact_of_remaining (hd : DirectRest) (hw : WideRest)
    (n : ℕ) (hn : 820 ≤ n) : ExactValue n (n.choose 2 + 1) :=
  exact_of_numbers (direct_rows hd) (wide_rows hw) wideHeaders n hn

#print axioms wideHeaders
#print axioms budget_eq
#print axioms rows_pass
#print axioms complete_one
#print axioms Cover.lift_test
#print axioms direct_rows
#print axioms wide_rows
#print axioms exact_of_remaining
end Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber
