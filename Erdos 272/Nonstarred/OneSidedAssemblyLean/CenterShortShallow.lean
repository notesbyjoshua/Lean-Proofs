import Nonstarred.OneSidedAssemblyLean.CenterResidue
import Nonstarred.OneSidedAssemblyLean.CenterShortSum

namespace Erdos272.Nonstarred

open Finset

theorem shallow_short_family_count {n L t h : ℕ} {F S : Finset (Finset ℕ)}
    (hn : 0 < n) (hF : Admissible n F) (hSF : S ⊆ F)
    (hL : 0 < L) (hLt : L ≤ t)
    (P : Finset ℕ → Finset ℕ) (a d k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d A)
    (hsize : ∀ A ∈ S, A.card ≤ t)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (hlen : ∀ A ∈ S, L+h ≤ k A-1)
    (hlong : ∀ A ∈ S, 2*h+3 ≤ k A)
    (hout : ∀ A ∈ S, (A \ P A).Nonempty)
    (hd : ∀ A ∈ S, 0 < d A)
    (hoff : ∀ A ∈ S, ∀ z ∈ A \ P A, z % d A ≠ a A % d A) :
    (S.card : ℝ) ≤ (n : ℝ)^2/L*(3+Real.log 2+2*Real.log (t/L))+
        (h+2 : ℝ)*n^2/L^2+(h : ℝ)*n/L*(harmonic n : ℝ) := by
  classical
  let K := Icc 1 (n/L)
  let T := fun j => S.filter fun A => d A = j
  have hcov : S ⊆ K.biUnion T := by
    intro A hA
    have hi := hlong A hA
    have hright := (hF.1.1.1 A (hSF hA) _ ((hcore A hA).1
      ((hrep A hA _).mpr ⟨k A-1,by omega,rfl⟩))).2
    have hmul := Nat.mul_le_mul_right (d A) (show L ≤ k A-1 by have := hlen A hA; omega)
    rw [Nat.mul_comm L] at hmul
    have hlim := (Nat.le_div_iff_mul_le hL).mpr
      (show d A*L ≤ n by omega)
    exact mem_biUnion.mpr ⟨d A,mem_Icc.mpr ⟨hd A hA,hlim⟩,mem_filter.mpr ⟨hA,rfl⟩⟩
  have hcount : (S.card : ℝ) ≤ ∑ j ∈ K, ((T j).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  refine hcount.trans ((sum_le_sum ?_).trans (shallow_short_step_sum_bound hn hL hLt))
  intro j hj
  have hj' := mem_Icc.mp hj
  have hjn : j ≤ n := hj'.2.trans (Nat.div_le_self _ _)
  have hT {A : Finset ℕ} (hA : A ∈ T j) : A ∈ S ∧ d A = j := mem_filter.mp hA
  have hRep (A : Finset ℕ) (hA : A ∈ T j) : ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*j := by
    intro x
    rw [← (hT hA).2]
    exact hrep A (hT hA).1 x
  have hcap (A : Finset ℕ) (hA : A ∈ T j) :
      ((P A).card : ℝ) ≤ min (t : ℝ) ((n : ℝ)/j+1) := by
    have hAS := (hT hA).1
    have hcard : (P A).card = k A := by
      have he : P A = (range (k A)).image (fun i => a A+i*j) := by
        ext x
        simp only [hRep A hA,mem_image,mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      rw [he,card_image_of_injective,card_range]
      intro i l he
      exact (Nat.mul_left_inj (by omega : j ≠ 0)).mp (Nat.add_left_cancel he)
    apply le_min
    · exact_mod_cast (card_le_card (hcore A hAS).1).trans (hsize A hAS)
    · have hlong' := hlong A hAS
      have hright := (hF.1.1.1 A (hSF hAS) _ ((hcore A hAS).1
        ((hRep A hA _).mpr ⟨k A-1,by omega,rfl⟩))).2
      have hm : ((k A-1 : ℕ) : ℝ)*(j : ℝ) ≤ n := by
        exact_mod_cast (show (k A-1)*j ≤ n by omega)
      have hjR : 0 < (j : ℝ) := by exact_mod_cast hj'.1
      have hh := (le_div_iff₀ hjR).mpr hm
      rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
      rw [hcard]
      linarith only [hh]
  have hb := shallow_core_step_bound hF (fun _ hA => hSF (hT hA).1) hj'.1 hjn hL P a k
    (fun A hA => hcore A (hT hA).1) hRep (fun A hA => hclose A (hT hA).1)
    (fun A hA => hout A (hT hA).1) (fun A hA => hlen A (hT hA).1)
    (fun A hA => hlong A (hT hA).1)
    (fun A hA z hz => by rw [← (hT hA).2]; exact hoff A (hT hA).1 z hz)
    (le_min (by positivity) (by positivity)) hcap
  convert hb using 1
  ring

#print axioms shallow_short_family_count

end Erdos272.Nonstarred
