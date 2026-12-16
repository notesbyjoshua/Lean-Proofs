import Nonstarred.RefinedTailLean.EndpointCount
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def HasAPEndpoint (A : Finset ℕ) (x d : ℕ) : Prop :=
  ∃ a k : ℕ, 2 ≤ k ∧ (x = a ∨ x = a+(k-1)*d) ∧
    ∀ z, z ∈ A ↔ ∃ i < k, z = a+i*d

noncomputable def apEndpointMembers (F : Finset (Finset ℕ)) (x d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact F.filter fun A => HasAPEndpoint A x d

noncomputable def deletedEndpointMembers (F : Finset (Finset ℕ)) (X : Finset ℕ) (n : ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact F.filter fun A => ∃ x ∈ X, ∃ d ∈ Icc 1 n, HasAPEndpoint A x d

theorem fixed_step_ap_endpoint_deletion {n x d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hx : x ∈ Icc 1 n) (hd : 0 < d) :
    ((apEndpointMembers F x d).card : ℝ) ≤ (n : ℝ)/d := by
  classical
  let S := apEndpointMembers F x d
  let rightRun := fun i : ℕ => (range (i+1)).image fun j => x+j*d
  let leftRun := fun i : ℕ => (range (i+1)).image fun j => x-i*d+j*d
  let R := (Icc 1 ((n-x)/d)).image rightRun
  let L := (Icc 1 ((x-1)/d)).image leftRun
  have hcover : S ⊆ R∪L := by
    intro A hA
    obtain ⟨hAF,a,k,hk,hend,hAP⟩ := mem_filter.mp hA
    have hlo := (hF.1.1.1 A hAF a ((hAP _).mpr ⟨0,by omega,by simp⟩)).1
    have hhi := (hF.1.1.1 A hAF _ ((hAP _).mpr ⟨k-1,by omega,rfl⟩)).2
    have he : A = (range k).image (fun i => a+i*d) := by
      ext z
      simp only [hAP,mem_image,mem_range]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have hk' : k-1+1 = k := by omega
    rcases hend with rfl | hend
    · apply mem_union_left
      refine mem_image.mpr ⟨k-1,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hd).mpr (by omega)⟩,?_⟩
      simp [rightRun,hk',he]
    · apply mem_union_right
      refine mem_image.mpr ⟨k-1,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hd).mpr (by omega)⟩,?_⟩
      have ha : x-(k-1)*d = a := by omega
      simp [leftRun,hk',he,ha]
  have hb : S.card ≤ (n-x)/d+(x-1)/d := by
    have h := (card_le_card hcover).trans (card_union_le R L)
    have hR : R.card ≤ (n-x)/d := by simpa [R,Nat.card_Icc] using
      (card_image_le (s := Icc 1 ((n-x)/d)) (f := rightRun))
    have hL : L.card ≤ (x-1)/d := by simpa [L,Nat.card_Icc] using
      (card_image_le (s := Icc 1 ((x-1)/d)) (f := leftRun))
    omega
  have hprod := Nat.mul_le_mul_right d hb
  rw [add_mul] at hprod
  have h₁ := Nat.div_mul_le_self (n-x) d
  have h₂ := Nat.div_mul_le_self (x-1) d
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  have he : S.card*d ≤ n := by omega
  apply (le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast hd)).mpr
  exact_mod_cast he

theorem ap_endpoint_deletion {n : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (X : Finset ℕ) (hX : X ⊆ Icc 1 n) :
    ((deletedEndpointMembers F X n).card : ℝ) ≤ (X.card : ℝ)*n*(1+Real.log n) := by
  classical
  let S := deletedEndpointMembers F X n
  let U := X ×ˢ Icc 1 n
  let C := fun p : ℕ × ℕ => apEndpointMembers F p.1 p.2
  have hcover : S ⊆ U.biUnion C := by
    intro A hA
    simp only [S,deletedEndpointMembers,mem_filter] at hA
    obtain ⟨hAF,x,hx,d,hd,h⟩ := hA
    exact mem_biUnion.mpr ⟨(x,d),mem_product.mpr ⟨hx,hd⟩,mem_filter.mpr ⟨hAF,h⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ U, ((C p).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  have hsum : (∑ p ∈ U, ((C p).card : ℝ)) ≤ ∑ p ∈ U, (n : ℝ)/p.2 := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hx,hd⟩ := mem_product.mp hp
    exact fixed_step_ap_endpoint_deletion hF (hX hx) (mem_Icc.mp hd).1
  have hh : (∑ d ∈ Icc 1 n, (n : ℝ)/d) ≤ (n : ℝ)*(1+Real.log n) := by
    have h := harmonic_le_one_add_log n
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    simp only [div_eq_mul_inv,← mul_sum]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine (hcard.trans hsum).trans ?_
  dsimp only [U]
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem ap_member_with_extreme_is_deleted {n x : ℕ} {F : Finset (Finset ℕ)}
    {A X : Finset ℕ} (hF : Admissible n F) (hA : A ∈ F) (hAP : NonemptyAP A)
    (hx : x ∈ A) (hxX : x ∈ X)
    (hside : (∀ y ∈ A, x ≤ y) ∨ (∀ y ∈ A, y ≤ x)) :
    A ∈ deletedEndpointMembers F X n := by
  classical
  obtain ⟨a,d,k,hd,hk,hrep⟩ := hAP
  have h₂ : 2 ≤ k := by
    have ha := rooted_card_ge_two hF hA
    by_contra! ht
    have he : A = {a} := by
      ext y
      simp only [hrep,mem_singleton]
      constructor
      · rintro ⟨i,hi,rfl⟩
        have he : i = 0 := by omega
        simp [he]
      · rintro rfl
        exact ⟨0,hk,by simp⟩
    simp [he] at ha
  have hlo : a ∈ A := (hrep _).mpr ⟨0,hk,by simp⟩
  have hhi : a+(k-1)*d ∈ A := (hrep _).mpr ⟨k-1,by omega,rfl⟩
  have hnext : a+d ∈ A := (hrep _).mpr ⟨1,by omega,by simp⟩
  have hdn : d ≤ n := by have := (hF.1.1.1 A hA _ hnext).2; omega
  obtain ⟨i,hi,he⟩ := (hrep _).mp hx
  have hprod : i*d ≤ (k-1)*d := Nat.mul_le_mul_right d (by omega)
  have hend : x = a ∨ x = a+(k-1)*d := by
    rcases hside with h | h
    · exact Or.inl (by have := h a hlo; omega)
    · exact Or.inr (by have := h _ hhi; omega)
  simp only [deletedEndpointMembers,mem_filter]
  exact ⟨hA,x,hxX,d,mem_Icc.mpr ⟨hd,hdn⟩,a,k,h₂,hend,hrep⟩

#print axioms ap_member_with_extreme_is_deleted
#print axioms ap_endpoint_deletion

end Erdos272.Nonstarred
