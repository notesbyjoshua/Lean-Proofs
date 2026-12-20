import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
open Finset
open scoped Classical

def sift (f : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [], d => f d
  | p::ps, d => sift f ps d - sift f ps (Nat.lcm d p)

def survive (ps : List ℕ) (d : ℕ) (z : ℕ × ℕ) : Prop :=
  d ∣ z.1 ∧ d ∣ z.2 ∧ ∀ p ∈ ps, ¬ (p ∣ z.1 ∧ p ∣ z.2)

def count (X : Finset ℕ) (d : ℕ) : ℚ := (X.filter (d ∣ ·)).card

theorem exact_sift (X Y : Finset ℕ) (ps : List ℕ) (d : ℕ) :
    sift (fun j => count X j * count Y j) ps d =
      (((X ×ˢ Y).filter (survive ps d)).card : ℚ) := by
  induction ps generalizing d with
  | nil =>
    have eq : (X ×ˢ Y).filter (survive [] d) = X.filter (d ∣ ·) ×ˢ Y.filter (d ∣ ·) := by
      ext z
      simp [survive]
      tauto
    rw [eq,card_product,Nat.cast_mul]
    rfl
  | cons p ps ih =>
    let S := (X ×ˢ Y).filter (survive ps d)
    let P := fun z : ℕ × ℕ => p ∣ z.1 ∧ p ∣ z.2
    have eq : (X ×ˢ Y).filter (survive (p::ps) d) = S.filter (fun z => ¬ P z) := by
      ext z
      simp only [S,P,mem_filter,survive,List.forall_mem_cons]
      tauto
    have eq' : (X ×ˢ Y).filter (survive ps (Nat.lcm d p)) = S.filter P := by
      ext z
      simp only [S,P,mem_filter,survive,Nat.lcm_dvd_iff]
      tauto
    rw [sift,ih,ih,eq,eq',sub_eq_iff_eq_add,add_comm,← Nat.cast_add,
      filter_card_add_filter_neg_card_eq_card]

def cop (X Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun z => Nat.Coprime z.1 z.2

theorem cop_upper (X Y : Finset ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, 1 < p) :
    ((cop X Y).card : ℚ) ≤ sift (fun j => count X j * count Y j) ps 1 := by
  rw [exact_sift]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,one_dvd _,one_dvd _,?_⟩
  intro p h hdiv
  have hh := Nat.dvd_gcd hdiv.1 hdiv.2
  rw [show Nat.gcd z.1 z.2 = 1 from hc] at hh
  exact not_le_of_gt (hp p h) (Nat.le_of_dvd (by decide) hh)

theorem initial_count (a d : ℕ) : count (Ioc 0 a) d = (↑(a/d) : ℚ) := by
  rw [count,Nat.Ioc_filter_dvd_card_eq_div]

theorem band_count {r b : ℕ} (hr : r ≤ b) (d : ℕ) :
    count (Ioc r b) d = (↑(b/d) : ℚ) - ↑(r/d) := by
  have eq : Ioc 0 b = Ioc r b ∪ Ioc 0 r := by
    ext x; simp only [mem_Ioc,mem_union]; omega
  have hd : Disjoint ((Ioc r b).filter (d ∣ ·)) ((Ioc 0 r).filter (d ∣ ·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact not_le_of_gt (mem_Ioc.mp (mem_filter.mp hx).1).1 (mem_Ioc.mp (mem_filter.mp hy).1).2
  rw [eq_sub_iff_add_eq,← initial_count,← initial_count,eq]
  unfold count
  rw [filter_union,card_union_of_disjoint hd,Nat.cast_add]

#print axioms exact_sift
#print axioms cop_upper
end Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive
