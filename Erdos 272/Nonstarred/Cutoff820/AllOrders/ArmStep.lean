import Nonstarred.Cutoff820.AllOrders.ArmSlots
import Nonstarred.Cutoff820.AllOrders.ArmScalar
import Mathlib.Tactic.FieldSimp
namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset

theorem arm_step {n c d q : ℕ} {S F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hd : 0 < d) (hSF : S ⊆ F) (hS : ∀ A ∈ S, APWithStep A d)
    (hmin : ∀ A ∈ S, c ∉ A → q+1 ≤ A.card) :
    let a : ℝ := ↑(min (c-1) (n-c))
    (S.card:ℝ) ≤ a*(n-a)/(d:ℝ)^2 + (n:ℝ)/d + 1 + armPhi q (((n:ℝ)-2*a)/d) := by
  intro a
  obtain ⟨L,R,h,hLR,hA,hsize⟩ := arm_slots hF hc hd hSF hS hmin
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ n-a := by
    have := mem_Icc.mp hc
    have he : 2*a ≤ n := by
      unfold a
      exact_mod_cast (show 2*min (c-1) (n-c) ≤ n by omega)
    linarith
  have dl (x : ℕ) : (↑(x/d):ℝ) ≤ ↑x/(d:ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self x d
  have hs : (L:ℝ)+R ≤ (n:ℝ)/d := by
    have he : L+R ≤ n/d := hLR.trans (Nat.div_le_div_right (Nat.sub_le _ _))
    exact (show (L:ℝ)+R ≤ ↑(n/d : ℕ) by exact_mod_cast he).trans (dl n)
  have hm : min (L:ℝ) R ≤ a/d+h := by
    have he := (Nat.cast_le (α := ℝ)).mpr hA
    rw [Nat.cast_add,Nat.cast_min] at he
    exact he.trans (add_le_add (dl _) le_rfl)
  have hb := arm_rectangle (div_nonneg ha hdR.le) (div_le_div_of_nonneg_right ha' hdR.le)
    (Nat.cast_nonneg L) (Nat.cast_nonneg R)
    (by rw [← add_div,show a+((n:ℝ)-a)=n by ring]; exact hs) (Nat.cast_nonneg q) (Nat.cast_nonneg h) hm
  rw [show a/d*((n-a)/d) = a*(n-a)/(d:ℝ)^2 by rw [div_mul_div_comm,sq],
      show ((n:ℝ)-a)/d-a/d = ((n:ℝ)-2*a)/d by rw [← sub_div]; ring] at hb
  have he := (Nat.cast_le (α := ℝ)).mpr hsize
  have heq : (↑(q-h : ℕ):ℝ) = max 0 ((q:ℝ)-h) := by
    rcases le_total h q with ht|ht
    · rw [Nat.cast_sub ht,max_eq_right (sub_nonneg.mpr (by exact_mod_cast ht))]
    · rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast ht))]
  push_cast at he
  rw [heq] at he
  linarith only [hs,hb,he]

#print axioms arm_step
end Erdos272.Nonstarred.Cutoff820.AllOrders
