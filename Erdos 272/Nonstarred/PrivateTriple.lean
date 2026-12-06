import Optional.SetStatement
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos272.Nonstarred

open Finset

def tripleHull (x y z : ℕ) : Finset ℕ :=
  (Icc x z).filter fun t => Nat.gcd (y - x) (z - x) ∣ t - x

def DefectiveTriple (A : Finset ℕ) (x y z : ℕ) : Prop :=
  x < y ∧ y < z ∧ x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ ¬ tripleHull x y z ⊆ A

theorem tripleHull_subset_of_AP {A : Finset ℕ} {x y z : ℕ}
    (hA : NonemptyAP A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    tripleHull x y z ⊆ A := by
  obtain ⟨a, d, k, hd, _, hap⟩ := hA
  obtain ⟨i, _, hix⟩ := (hap x).mp hx
  obtain ⟨j, _, hjy⟩ := (hap y).mp hy
  obtain ⟨l, hl, hlz⟩ := (hap z).mp hz
  have hax : a ≤ x := by omega
  have hdx : d ∣ x - a := by
    rw [hix, Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_left d i
  have hdy : d ∣ y - a := by
    rw [hjy, Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_left d j
  have hdz : d ∣ z - a := by
    rw [hlz, Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_left d l
  have hdxy : d ∣ y - x := by
    convert Nat.dvd_sub hdy hdx using 1; omega
  have hdxz : d ∣ z - x := by
    convert Nat.dvd_sub hdz hdx using 1; omega
  intro t ht
  obtain ⟨ht, hv⟩ := mem_filter.mp ht
  obtain ⟨hxt, htz⟩ := mem_Icc.mp ht
  have hdt := dvd_trans (Nat.dvd_gcd hdxy hdxz) hv
  have hadd : x - a + (t - x) = t - a := by omega
  obtain ⟨m, hm⟩ := hadd ▸ Nat.dvd_add hdx hdt
  have he : t = a + m * d := by rw [Nat.mul_comm m d]; omega
  have hprod : m * d < k * d := by
    have hmul := Nat.mul_lt_mul_of_pos_right hl hd
    omega
  exact (hap t).mpr ⟨m, Nat.lt_of_mul_lt_mul_right hprod, he⟩

theorem defectiveTriple_private {n : ℕ} {F : Finset (Finset ℕ)} (hF : SetValid n F)
    {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B)
    {x y z : ℕ} (ht : DefectiveTriple A x y z) :
    ¬ (x ∈ B ∧ y ∈ B ∧ z ∈ B) := by
  rintro ⟨hx, hy, hz⟩
  obtain ⟨_, _, hxA, hyA, hzA, hh⟩ := ht
  exact hh ((tripleHull_subset_of_AP (hF.2 A hA B hB hAB)
    (mem_inter.mpr ⟨hxA, hx⟩) (mem_inter.mpr ⟨hyA, hy⟩)
    (mem_inter.mpr ⟨hzA, hz⟩)).trans inter_subset_left)

#print axioms tripleHull_subset_of_AP
#print axioms defectiveTriple_private

end Erdos272.Nonstarred
