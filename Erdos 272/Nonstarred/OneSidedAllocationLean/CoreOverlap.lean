import Nonstarred.OneSidedAllocationLean.CoreDepthObstruction
import Nonstarred.MixedAvoiderLean.UnitResidues

namespace Erdos272.Nonstarred

open Finset

private theorem ap_between_same_residue {S : Finset ℕ} {d x y v : ℕ}
    (hd : 0 < d) (hAP : APWithStep S d) (hx : x ∈ S) (hy : y ∈ S)
    (hl : x ≤ v) (hu : v ≤ y) (hcong : v ≡ x [MOD d]) : v ∈ S := by
  have hdiv := offset_dvd_iff_modEq.mpr hcong
  exact rooted_ap_covers_right_gcd_pair hd hAP hx ⟨y,hy,hu⟩ hl le_rfl
    (Nat.dvd_gcd hdiv hdiv) (by simp)

private theorem longest_core_cannot_extend_right {A P : Finset ℕ} {a d k : ℕ}
    (hP : LongestAPCore A P) (hd : 0 < d)
    (hr : ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d)
    (hx : a+k*d ∈ A) : False := by
  let T := insert (a+k*d) P
  have hsub : T ⊆ A := insert_subset hx hP.1
  have hnew : a+k*d ∉ P := by
    intro hp
    obtain ⟨j,hj,he⟩ := (hr _).mp hp
    have hmul : k*d = j*d := Nat.add_left_cancel he
    have := (Nat.mul_left_inj hd.ne').mp hmul
    omega
  have hAP : NonemptyAP T := by
    refine ⟨a,d,k+1,hd,by omega,?_⟩
    intro z
    rw [mem_insert,hr]
    constructor
    · rintro (rfl | ⟨j,hj,he⟩)
      · exact ⟨k,by omega,rfl⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j < k
      · exact Or.inr ⟨j,h,rfl⟩
      · have he : j = k := by omega
        exact Or.inl (by rw [he])
  have hc := hP.2.2 T hsub hAP
  change (insert (a+k*d) P).card ≤ _ at hc
  rw [card_insert_of_not_mem hnew] at hc
  omega

private theorem longest_core_cannot_extend_left {A P : Finset ℕ} {a d k z : ℕ}
    (hP : LongestAPCore A P) (hd : 0 < d) (he : a = z+d)
    (hr : ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d) (hx : z ∈ A) : False := by
  let T := insert z P
  have hsub : T ⊆ A := insert_subset hx hP.1
  have hnew : z ∉ P := by
    intro hp
    obtain ⟨j,_,he'⟩ := (hr _).mp hp
    omega
  have hAP : NonemptyAP T := by
    refine ⟨z,d,k+1,hd,by omega,?_⟩
    intro x
    rw [mem_insert,hr]
    constructor
    · rintro (rfl | ⟨j,hj,he'⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨j+1,by omega,by rw [Nat.add_mul]; omega⟩
    · rintro ⟨j,hj,rfl⟩
      cases j with
      | zero => simp
      | succ j => exact Or.inr ⟨j,by omega,by rw [Nat.succ_mul]; omega⟩
  have hc := hP.2.2 T hsub hAP
  change (insert z P).card ≤ _ at hc
  rw [card_insert_of_not_mem hnew] at hc
  omega

theorem longest_core_shared_segment_obstruction {A P B : Finset ℕ}
    {a d k i h z : ℕ} (hd : 0 < d) (hP : LongestAPCore A P)
    (hr : ∀ x, x ∈ P ↔ ∃ j < k, x = a+j*d)
    (hclose : (A \ P).card ≤ h) (hseg : i+h+1 < k)
    (hB : NonemptyAP B) (hBA : B ⊆ A) (hzB : z ∈ B) (hzP : z ∉ P)
    (h0 : a+i*d ∈ B) (h1 : a+(i+1)*d ∈ B)
    (hlast : a+(i+h+1)*d ∈ B) : False := by
  obtain ⟨b,e,l,he,hl,hs⟩ := hB
  have hStep : APWithStep B e := ⟨b,l,hl,hs⟩
  obtain ⟨r,hrB⟩ := ap_step_in_one_residue hStep
  have hstep : e ∣ d := by
    have hcong : a+i*d ≡ a+(i+1)*d [MOD e] := (hrB _ h0).trans (hrB _ h1).symm
    have h := (Nat.modEq_iff_dvd' (by rw [Nat.add_mul]; omega)).mp hcong
    rwa [show a+(i+1)*d-(a+i*d) = d by rw [Nat.add_mul]; omega] at h
  have hel := Nat.le_of_dvd hd hstep
  by_cases hlt : e < d
  · exact smaller_step_core_intersection_impossible he hlt hstep hBA hStep hr hclose h0 hlast
  have hed : e = d := by omega
  subst e
  have hres : b ≡ a [MOD d] := by
    have hcref : a ≡ a+i*d [MOD d] := (Nat.modEq_iff_dvd' (by omega)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)
    have hb : b ∈ B := (hs _).mpr ⟨0,hl,by simp⟩
    have hh : b ≡ a+i*d [MOD d] := (hrB _ hb).trans (hrB _ h0).symm
    exact hh.trans hcref.symm
  have hcz : a ≡ z [MOD d] := by
    have hb : b ∈ B := (hs _).mpr ⟨0,hl,by simp⟩
    exact hres.symm.trans ((hrB _ hb).trans (hrB _ hzB).symm)
  have hka : 0 < k := by omega
  by_cases hza : z < a
  · have hdz := (Nat.modEq_iff_dvd' hza.le).mp hcz.symm
    have hdz' := Nat.le_of_dvd (show 0 < a-z by omega) hdz
    have ha' : d ≤ a := by omega
    have hza' : z ≤ a-d := by omega
    have hcong : (a-d) ≡ z [MOD d] := by
      have hcong' : (a-d) ≡ a [MOD d] := (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
        (by rw [show a-(a-d) = d by omega])
      exact hcong'.trans hcz
    have hneg := ap_between_same_residue hd hStep hzB h0 hza' (by omega) hcong
    exact longest_core_cannot_extend_left hP hd (by omega) hr (hBA hneg)
  · obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hcz
    have he : z = a+j*d := by rw [Nat.mul_comm j d]; omega
    have hkj : k ≤ j := le_of_not_gt (fun hj' => hzP ((hr z).mpr ⟨j,hj',he⟩))
    have hbound := Nat.mul_le_mul_right d hkj
    have hstart : a+i*d ≤ a+k*d := by
      have := Nat.mul_le_mul_right d (show i ≤ k by omega)
      omega
    have hcong : a+k*d ≡ a+i*d [MOD d] := by simp [Nat.ModEq,Nat.add_mod]
    have hplus := ap_between_same_residue hd hStep h0 hzB hstart (by omega) hcong
    exact longest_core_cannot_extend_right hP hd hr (hBA hplus)

#print axioms longest_core_shared_segment_obstruction

end Erdos272.Nonstarred
