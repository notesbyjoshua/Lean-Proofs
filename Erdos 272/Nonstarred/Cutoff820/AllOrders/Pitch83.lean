import Nonstarred.Cutoff820.AllOrders.ColumnScan
import Nonstarred.Cutoff820.AllOrders.FamilyPitch

namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset First Columns
open scoped Classical

variable {n c Z z l K : ℕ} {F : Finset (Finset ℕ)} {p q : ℕ → ℕ}

namespace Columns

def cap (p : ℕ → ℕ) (i : ℕ) := p (min i 164)
def charge (q : ℕ → ℕ) (i : ℕ) := cap q i - cap q (i-1)

theorem step (h : every (paid p q) 163 = true) (i : ℕ) :
    cap p i ≤ cap p (i+1) ∧ cap q i ≤ cap q (i+1) ∧
      1000000*(cap p (i+1)-cap p i) ≤ (i+1)*charge q (i+1) := by
  unfold charge cap
  rw [Nat.add_sub_cancel]
  by_cases hi : i ≤ 163
  · have h₁ := every_ok _ _ h i hi
    simp only [paid,Bool.and_eq_true,decide_eq_true_eq] at h₁
    rw [min_eq_left (by omega : i ≤ 164),min_eq_left (by omega : i+1 ≤ 164)]
    exact ⟨h₁.1.1,h₁.1.2,h₁.2⟩
  · rw [min_eq_right (by omega : 164 ≤ i),min_eq_right (by omega : 164 ≤ i+1)]
    simp

theorem charges (h : every (paid p q) 163 = true) (m : ℕ) :
    (∑ i ∈ Icc 1 m, charge q i) ≤ cap q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by
          ext i; simp only [mem_Icc,mem_insert]; omega,
      sum_insert (by simp),charge,Nat.add_sub_cancel]
    have := (step h m).2.1
    omega

def checked (z l : ℕ) (p : ℕ → ℕ) :=
  ∀ h a, 3 ≤ h → h ≤ 164 → a ≤ h → cell z l p h a = true

theorem small_all :
    checked 2 83 price83 ∧ checked 8 78 price78 ∧ checked 11 75 price75 ∧
    checked 14 72 price72 ∧ checked 19 67 price67 ∧ checked 21 65 price65 ∧
    checked 27 58 price58 ∧ checked 34 50 price50 := by
  have all_cells (h a : ℕ) (hl : 3 ≤ h) (hu : h ≤ 164) (ha : a ≤ h) :
      cell 2 83 price83 h a = true ∧ cell 8 78 price78 h a = true ∧
      cell 11 75 price75 h a = true ∧ cell 14 72 price72 h a = true ∧
      cell 19 67 price67 h a = true ∧ cell 21 65 price65 h a = true ∧
      cell 27 58 price58 h a = true ∧ cell 34 50 price50 h a = true := by
    have g := checkRow_ok h hu
    rw [checkRow,if_neg (not_lt.mpr hl)] at g
    have f := every_ok _ _ g a ha
    simp only [Bool.and_eq_true] at f
    tauto
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h a hl hu ha <;>
    have g := all_cells h a hl hu ha <;> tauto

theorem prefix_col (ht : valid z l) (hp : checked z l p)
    (hz : 0 < z) (hl : 1200 ≤ p 164) : Prefix ((z:ℝ)/100) l (cap p) := by
  intro a b w hs hu hw hv
  have h : z*(a+b) ≤ 100*w := by
    exact_mod_cast (show (z:ℝ)*((a:ℝ)+b) ≤ 100*(w:ℝ) by linarith)
  have hw' : 0 < w := by
    have := Nat.mul_pos hz (show 0 < a+b by omega)
    omega
  obtain _|r := w
  · omega
  by_cases hh : a+b ≤ 164
  · rw [cap,min_eq_left hh]
    exact small_column (hp _ _ hs hh (Nat.le_add_right a b)) h hw hh
  rw [cap,min_eq_right (by omega : 164 ≤ a+b)]
  exact (long_column ht h hw (by omega) hu).trans (Nat.add_le_add_left hl _)

theorem apply_col (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : z*(n-1) ≤ 100*Z) (hz' : 0 < z) (hl : l ≤ 100)
    (ht : tailOK ((z:ℝ)/100) ((l:ℝ)/100)) (hval : valid z l)
    (hp : checked z l p) (hstep : every (paid p q) 163 = true)
    (hbudget : p 0 = 0 ∧ 1200 ≤ p 164 ∧ q 164 ≤ K*1000000) :
    100*(rootedAPs F c).card ≤
      l*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + K*(n-1) := by
  have h₁ : (z:ℝ)/100*↑(n-1 : ℕ) ≤ Z := by
    have h : (z:ℝ)*↑(n-1 : ℕ) ≤ 100*(Z:ℝ) := by exact_mod_cast hz
    linarith
  have hm : Monotone (cap p) := monotone_nat_of_le_succ (fun i => (step hstep i).1)
  have hq := (charges hstep 1599).trans (show cap q 1599 ≤ K*1000000 from hbudget.2.2)
  have h := slot_excess (scale := 1000000) hn hF hv (by positivity) h₁ hl ht
    (prefix_col hval hp hz' hbudget.2.1) hm (show cap p 0 = 0 from hbudget.1)
    (fun i hi => by
      obtain _|i := i
      · have := (mem_Icc.mp hi).1; omega
      · exact (step hstep i).2.2) hq
  rw [← Nat.mul_assoc (n-1) K 1000000,Nat.mul_comm (n-1) K] at h
  omega

end Columns

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem slots83 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 2*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      83*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 100*(n-1) := by
  exact apply_col (q := credit83) (l := 83) (K := 100) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.1 (by decide +kernel) (by decide +kernel)

#print axioms slots83

theorem slots78 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 8*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      78*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 140*(n-1) := by
  exact apply_col (q := credit78) (l := 78) (K := 140) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.1 (by decide +kernel) (by decide +kernel)

#print axioms slots78

theorem slots75 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 11*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      75*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 140*(n-1) := by
  exact apply_col (q := credit75) (l := 75) (K := 140) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.2.1 (by decide +kernel) (by decide +kernel)

#print axioms slots75

theorem slots72 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 14*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      72*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 150*(n-1) := by
  exact apply_col (q := credit72) (l := 72) (K := 150) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.2.2.1 (by decide +kernel) (by decide +kernel)

#print axioms slots72

theorem slots67 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 19*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      67*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 160*(n-1) := by
  exact apply_col (q := credit67) (l := 67) (K := 160) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.2.2.2.1 (by decide +kernel) (by decide +kernel)

#print axioms slots67

theorem slots65 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 21*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      65*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 150*(n-1) := by
  exact apply_col (q := credit65) (l := 65) (K := 150) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)

#print axioms slots65

theorem slots58 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 27*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      58*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 150*(n-1) := by
  exact apply_col (q := credit58) (l := 58) (K := 150) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)

#print axioms slots58

theorem slots50 (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 34*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      50*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 140*(n-1) := by
  exact apply_col (q := credit50) (l := 50) (K := 140) hn hF hv hz (by decide) (by decide)
    (by norm_num [tailOK]) (by unfold valid Columns.test; decide +kernel)
    small_all.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)

#print axioms slots50

end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
