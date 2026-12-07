import Nonstarred.PrivateTriple

namespace Erdos272.Nonstarred

open Finset

theorem right_gap_hull_step {A : Finset ℕ} {u v z : ℕ}
    (huv : u < v) (hvz : v < z)
    (hgap : ∀ t ∈ A, u < t → t < v → False)
    (hull : tripleHull u v z ⊆ A) :
    Nat.gcd (v-u) (z-u) = v-u := by
  let g := Nat.gcd (v-u) (z-u)
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hle : g ≤ v-u := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  by_contra hne
  have hlt : g < v-u := lt_of_le_of_ne hle hne
  have hp : u+g ∈ tripleHull u v z := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change g ∣ u+g-u
    simp
  exact hgap (u+g) (hull hp) (by omega) (by omega)

theorem left_gap_hull_step {A : Finset ℕ} {u v z : ℕ}
    (huv : u < v) (hzu : z < u)
    (hgap : ∀ t ∈ A, u < t → t < v → False)
    (hull : tripleHull z u v ⊆ A) :
    Nat.gcd (u-z) (v-z) = v-u := by
  let g := Nat.gcd (u-z) (v-z)
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdiv : g ∣ v-u := by
    have he : v-u = (v-z)-(u-z) := by omega
    rw [he]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hle : g ≤ v-u := Nat.le_of_dvd (by omega) hdiv
  by_contra hne
  have hlt : g < v-u := lt_of_le_of_ne hle hne
  have hp : u+g ∈ tripleHull z u v := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change g ∣ u+g-z
    have he : u+g-z = (u-z)+g := by omega
    rw [he]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_refl _)
  exact hgap (u+g) (hull hp) (by omega) (by omega)

#print axioms right_gap_hull_step
#print axioms left_gap_hull_step

end Erdos272.Nonstarred
