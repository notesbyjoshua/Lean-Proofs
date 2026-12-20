import Nonstarred.Cutoff820.LargeOmitter.Bounds

namespace Erdos272.Nonstarred.Cutoff820
open Finset

private theorem progression_card {A : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (h : ∀ x, x ∈ A ↔ ∃ i < k, x = a+i*d) : A.card = k := by
  have he : (range k).image (fun i => a+i*d) = A := by
    ext x
    simp only [h,mem_image,mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  rw [← he,card_image_of_injective,card_range]
  intro i j h
  exact (Nat.mul_left_inj hd.ne').mp (Nat.add_left_cancel h)

/-- A row avoiding the root residue forbids every rooted multiple of that pitch. -/
theorem multiple_omits {n q d c : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hF : Admissible n F) (hb : B ∈ F) (hoff : ∀ x ∈ B, x % q ≠ c % q)
    (ha : A ∈ F) (hap : APWithStep A d) (hd : q ∣ d) : c ∉ A := by
  intro hc
  obtain ⟨x,hx⟩ := admissible_members_meet hF ha hb
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  obtain ⟨a,k,_,h⟩ := hap
  obtain ⟨i,_,hi⟩ := (h x).mp hxA
  obtain ⟨j,_,hj⟩ := (h c).mp hc
  obtain ⟨m,rfl⟩ := hd
  apply hoff x hxB
  rw [hi,hj,mul_comm q m,← mul_assoc,← mul_assoc,Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right]

theorem no_large_multiple {n q d c s : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hF : Admissible n F) (hb : B ∈ F) (hoff : ∀ x ∈ B, x % q ≠ c % q)
    (hmin : ∀ D ∈ F, c ∉ D → s ≤ D.card)
    (ha : A ∈ F) (hap : APWithStep A d) (hd : q ∣ d)
    (hpos : 0 < d) (hlarge : n-1 < (s-1)*d) : False := by
  have hs := hmin A ha (multiple_omits hF hb hoff ha hap hd)
  obtain ⟨a,k,hk,h⟩ := hap
  rw [progression_card hpos h] at hs
  have hstart := (hF.1.1.1 A ha a ((h a).mpr ⟨0,hk,by simp⟩)).1
  have hend := (hF.1.1.1 A ha _ ((h _).mpr ⟨k-1,by omega,rfl⟩)).2
  have hmul := Nat.mul_le_mul_right d (show s-1 ≤ k-1 by omega)
  omega

/-- The exact stock loss can be charged simultaneously at all forbidden pitches. -/
theorem multiple_stock_loss {n q c s : ℕ} {F S : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Admissible n F) (hb : B ∈ F) (hoff : ∀ x ∈ B, x % q ≠ c % q)
    (hmin : ∀ D ∈ F, c ∉ D → s ≤ D.card)
    (hSF : S ⊆ F) (hS : ∀ A ∈ S, 3 ≤ A.card ∧ NonemptyAP A) :
    S.card + (∑ d ∈ Icc 1 ((n-1)/2),
      if q ∣ d ∧ n-1 < (s-1)*d then ((n-1)/d+2)^2/4-3 else 0) ≤ genuineStock n := by
  apply genuine_ap_stock_bound_with_savings hF hSF hS
  intro d hd T ht hT
  split
  · rename_i h
    have he : T = ∅ := not_nonempty_iff_eq_empty.mp (by
      rintro ⟨A,ha⟩
      exact no_large_multiple hF hb hoff hmin (hSF (ht ha)) (hT A ha).2 h.1
        (mem_Icc.mp hd).1 h.2)
    simp [he]
  · simpa using fixed_step_genuine_stock hF (ht.trans hSF) (mem_Icc.mp hd).1 hT

#print axioms multiple_omits
#print axioms multiple_stock_loss
end Erdos272.Nonstarred.Cutoff820
