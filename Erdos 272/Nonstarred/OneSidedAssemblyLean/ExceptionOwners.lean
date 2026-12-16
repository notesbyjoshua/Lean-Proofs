import Nonstarred.OneSidedAssemblyLean.ExceptionShapes

namespace Erdos272.Nonstarred

open Finset

theorem reflection_offset {n c x : ℕ} (hc : c ∈ Icc 1 n) (hx : x ∈ Icc 1 n) :
    offsetMagnitude (reflectPoint n c) (reflectPoint n x) = offsetMagnitude c x := by
  obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  unfold offsetMagnitude reflectPoint
  omega

private theorem reflected_side_length {n c : ℕ} (hc : c ∈ Icc 1 n) (side : Bool) :
    sideLength n (reflectPoint n c) side = sideLength n c (!side) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hc
  cases side <;> simp [sideLength,reflectPoint] <;> omega

private theorem reflected_direction_point {n c j : ℕ} (hc : c ∈ Icc 1 n)
    (hj : j ≤ sideLength n (reflectPoint n c) true) :
    reflectPoint n (reflectPoint n c+j) = signedPoint c false j := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hc
  simp only [sideLength,if_true] at hj
  simp only [signedPoint,Bool.false_eq_true,if_false]
  unfold reflectPoint at hj ⊢
  omega

theorem reflect_root_pair_defect {n c x y : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (h : RootPairDefect A c x y) :
    RootPairDefect (reflectMember n A) (reflectPoint n c) (reflectPoint n y) (reflectPoint n x) := by
  have hxy := h.1
  have hyG := hA (root_pair_defect_subset h (show y ∈ ({c,x,y} : Finset ℕ) by simp))
  obtain ⟨_,a,b,z,hdef,hT⟩ := h
  have hlt : reflectPoint n y < reflectPoint n x := by
    have := (mem_Icc.mp hyG).2
    unfold reflectPoint
    omega
  refine ⟨hlt,_,_,_,reflect_defective hA hdef,?_⟩
  have hmap := congrArg (fun S : Finset ℕ => S.image (reflectPoint n)) hT
  simp only [image_insert,image_singleton] at hmap
  have he : ({reflectPoint n c, reflectPoint n y, reflectPoint n x} : Finset ℕ) =
      {reflectPoint n c, reflectPoint n x, reflectPoint n y} := by
    ext t
    simp only [mem_insert,mem_singleton]
    tauto
  rw [he,hmap]
  ext t
  simp only [mem_insert,mem_singleton]
  tauto

private theorem no_hitting_reflected_anchor {n c b : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hc : c ∈ Icc 1 n) (hb : b ∈ Icc 1 n)
    (h : ¬ hittingDefect A {b} c) :
    ¬ hittingDefect (reflectMember n A) {reflectPoint n b} (reflectPoint n c) := by
  intro he
  have hAr : reflectMember n A ⊆ Icc 1 n := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact reflect_ground (hA hx)
  have hh := reflect_hitting_witness hAr he
  rw [reflected_member_involutive hA,reflect_involutive_on_ground hc] at hh
  change hittingDefect A (({reflectPoint n b} : Finset ℕ).image (reflectPoint n)) c at hh
  rw [image_singleton,reflect_involutive_on_ground hb] at hh
  exact h hh

theorem exception_owner_has_shape {n c b t : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hNA : ¬ NonemptyAP A) (hc : c ∈ A) (hb : b ∈ A)
    (hbc : b ≠ c) (ht : A.card ≤ t) (h : ¬ hittingDefect A {b} c) :
    ∃ x y, RootPairDefect A c x y ∧ ExceptionalPairShape n c t {x,y} := by
  have hcG := hA hc
  have hbG := hA hb
  by_cases hcb : c < b
  · rcases (right_anchor_exception_or_hit hNA hc hb hcb).resolve_left h with hD | hP
    · obtain ⟨x,y,hdef,hdiv⟩ := hD
      exact ⟨x,y,hdef,divisible_defective_pair_shape hcG hA hdef hdiv⟩
    · obtain ⟨g,p,q,hg,hp,hq,hpq,hdiv,_,hqt,hdef⟩ := hP
      have hl := Nat.le_of_dvd (show 0 < b-c by omega) hdiv
      have hbn := (mem_Icc.mp hbG).2
      exact ⟨c+g*p,c+g*q,⟨hdef.2.1,c,_,_,hdef,rfl⟩,
        Or.inr ⟨true,g,p,q,hg,hp,hq,hpq,hqt.trans ht,
          by dsimp [sideLength]; omega,by simp [signedPoint]⟩⟩
  · let Ar := reflectMember n A
    let cr := reflectPoint n c
    let br := reflectPoint n b
    have hAr : Ar ⊆ Icc 1 n := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact reflect_ground (hA hx)
    have hNAr : ¬ NonemptyAP Ar := by
      intro hArAP
      have hf := reflection_preserves_AP hAr hArAP
      rw [reflected_member_involutive hA] at hf
      exact hNA hf
    have hcr : cr ∈ Ar := mem_image_of_mem _ hc
    have hbr : br ∈ Ar := mem_image_of_mem _ hb
    have hcrbr : cr < br := by
      have hcN := (mem_Icc.mp hcG).2
      have hbN := (mem_Icc.mp hbG).2
      dsimp [cr,br,reflectPoint]
      omega
    have hno := no_hitting_reflected_anchor hA hcG hbG h
    have hback {x y : ℕ} (hd : RootPairDefect Ar cr x y) :
        RootPairDefect A c (reflectPoint n y) (reflectPoint n x) := by
      have he := reflect_root_pair_defect hAr hd
      dsimp only [Ar,cr] at he
      rwa [reflected_member_involutive hA,reflect_involutive_on_ground hcG] at he
    rcases (right_anchor_exception_or_hit hNAr hcr hbr hcrbr).resolve_left hno with hD | hP
    · obtain ⟨x,y,hd,hdiv⟩ := hD
      have hd' := hback hd
      have hxG := hAr (root_pair_defect_subset hd (show x ∈ ({cr,x,y} : Finset ℕ) by simp))
      have hyG := hAr (root_pair_defect_subset hd (show y ∈ ({cr,x,y} : Finset ℕ) by simp))
      have h₁ := reflection_offset (reflect_ground hcG) hxG
      have h₂ := reflection_offset (reflect_ground hcG) hyG
      rw [reflect_involutive_on_ground hcG] at h₁ h₂
      refine ⟨_,_,hd',divisible_defective_pair_shape hcG hA hd' ?_⟩
      rw [h₁,h₂]
      exact hdiv.elim Or.inr Or.inl
    · obtain ⟨g,p,q,hg,hp,hq,hpq,hdiv,_,hqt,hd⟩ := hP
      have hd' := hback (show RootPairDefect Ar cr (cr+g*p) (cr+g*q) from ⟨hd.2.1,cr,_,_,hd,rfl⟩)
      have hh := Nat.le_of_dvd (show 0 < br-cr by omega) hdiv
      have hbrG := hAr hbr
      have hh' : g*p*q ≤ sideLength n cr true := by
        have := (mem_Icc.mp hbrG).2
        simp only [sideLength,if_true]
        omega
      have hp' := (Nat.le_mul_of_pos_right (g*p) hq.pos).trans hh'
      have hq' := (Nat.le_mul_of_pos_right (g*q) hp.pos).trans (by
        simpa only [Nat.mul_assoc,Nat.mul_comm q p] using hh')
      have hcp := reflected_direction_point hcG hp'
      have hcq := reflected_direction_point hcG hq'
      have ht' := hqt.trans (show Ar.card ≤ t from by
        dsimp only [Ar]; rw [reflect_card_on_ground hA]; exact ht)
      refine ⟨_,_,hd',Or.inr ⟨false,g,p,q,hg,hp,hq,hpq,ht',?_,?_⟩⟩
      · have he : sideLength n cr true = sideLength n c false := reflected_side_length hcG true
        exact he ▸ hh'
      · dsimp only [cr]
        rw [hcp,hcq,pair_comm]

#print axioms exception_owner_has_shape

end Erdos272.Nonstarred
