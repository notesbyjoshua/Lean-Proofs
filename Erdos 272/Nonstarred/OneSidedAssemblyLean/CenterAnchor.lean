import Nonstarred.OneSidedAssemblyLean.CenterAnchorDivisors
import Nonstarred.OneSidedAssemblyLean.CenterLatticeLongest
import Nonstarred.OneSidedAssemblyLean.CenterShortAssembly
import Nonstarred.OneSidedAssemblyLean.ExceptionOwners

namespace Erdos272.Nonstarred

open Finset

private theorem reflect_signed {n c j : ℕ} {side : Bool}
    (hc : c ∈ Icc 1 n) (hj : signedPoint c side j ∈ Icc 1 n) :
    reflectPoint n (signedPoint c side j) = signedPoint (reflectPoint n c) (!side) j := by
  obtain ⟨hc₁,hcn⟩ := mem_Icc.mp hc
  obtain ⟨hj₁,hjn⟩ := mem_Icc.mp hj
  cases side <;> simp [signedPoint,reflectPoint] at hj₁ hjn ⊢ <;> omega

private theorem reflect_side {n c : ℕ} (hc : c ∈ Icc 1 n) (side : Bool) :
    sideLength n c side = sideLength n (reflectPoint n c) (!side) := by
  obtain ⟨hc₁,hcn⟩ := mem_Icc.mp hc
  cases side <;> simp [sideLength,reflectPoint] <;> omega

private theorem reflect_exceptional {n c t : ℕ} {S : Finset ℕ}
    (hc : c ∈ Icc 1 n) (hS : S ⊆ Icc 1 n) (h : ExceptionalPairShape n c t S) :
    ExceptionalPairShape n (reflectPoint n c) t (S.image (reflectPoint n)) := by
  rcases h with ⟨u,v,j,k,hj,hk,hbd,rfl⟩ | ⟨side,g,p,q,hg,hp,hq,hpq,hqt,hbd,rfl⟩
  · have huG : signedPoint c u j ∈ Icc 1 n :=
      hS (show signedPoint c u j ∈ ({signedPoint c u j,signedPoint c v (j*k)} : Finset ℕ) by simp)
    have hvG : signedPoint c v (j*k) ∈ Icc 1 n :=
      hS (show signedPoint c v (j*k) ∈ ({signedPoint c u j,signedPoint c v (j*k)} : Finset ℕ) by simp)
    refine Or.inl ⟨!u,!v,j,k,hj,hk,(reflect_side hc v) ▸ hbd,?_⟩
    rw [image_insert,image_singleton,reflect_signed hc huG,reflect_signed hc hvG]
  · have hpG : signedPoint c side (g*p) ∈ Icc 1 n :=
      hS (show signedPoint c side (g*p) ∈
        ({signedPoint c side (g*p),signedPoint c side (g*q)} : Finset ℕ) by simp)
    have hqG : signedPoint c side (g*q) ∈ Icc 1 n :=
      hS (show signedPoint c side (g*q) ∈
        ({signedPoint c side (g*p),signedPoint c side (g*q)} : Finset ℕ) by simp)
    refine Or.inr ⟨!side,g,p,q,hg,hp,hq,hpq,hqt,(reflect_side hc side) ▸ hbd,?_⟩
    rw [image_insert,image_singleton,reflect_signed hc hpG,reflect_signed hc hqG]

private theorem reflected_ground_set {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    reflectMember n A ⊆ Icc 1 n := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact reflect_ground (hA hy)

private theorem no_exception_reflects {n c t : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : c ∈ Icc 1 n) (hno : ¬ OwnsExceptionalPair n c t A) :
    ¬ OwnsExceptionalPair n (reflectPoint n c) t (reflectMember n A) := by
  rintro ⟨x,y,hdef,hsh⟩
  have hAr := reflected_ground_set hA
  have hr := reflect_root_pair_defect hAr hdef
  rw [reflected_member_involutive hA,reflect_involutive_on_ground hc] at hr
  have hg : ({x,y} : Finset ℕ) ⊆ Icc 1 n := by
    intro z hz
    exact hAr (root_pair_defect_subset hdef (mem_insert_of_mem hz))
  have hshape := reflect_exceptional (reflect_ground hc) hg hsh
  rw [reflect_involutive_on_ground hc,image_insert,image_singleton,pair_comm] at hshape
  exact hno ⟨_,_,hr,hshape⟩

private theorem reflect_same_residue {n c z d : ℕ} (hc : c ∈ Icc 1 n) (hz : z ∈ Icc 1 n) :
    reflectPoint n z % d = reflectPoint n c % d ↔ z % d = c % d := by
  change reflectPoint n z ≡ reflectPoint n c [MOD d] ↔ z ≡ c [MOD d]
  rw [← offset_dvd_iff_modEq,← offset_dvd_iff_modEq,reflection_offset hc hz]

private theorem reflect_lattice_core {n c d : ℕ} {A : Finset ℕ} (hc : c ∈ Icc 1 n)
    (hA : A ⊆ Icc 1 n) :
    reflectMember n (A.filter (fun z => z % d = c % d)) =
      (reflectMember n A).filter (fun z => z % d = reflectPoint n c % d) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxA,hxD⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ hxA,(reflect_same_residue hc (hA hxA)).mpr hxD⟩
  · intro hz
    obtain ⟨hzA,hzD⟩ := mem_filter.mp hz
    obtain ⟨x,hxA,rfl⟩ := mem_image.mp hzA
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hxA,(reflect_same_residue hc (hA hxA)).mp hzD⟩)

private theorem reflect_representation {n a d k : ℕ} {P : Finset ℕ}
    (hP : P ⊆ Icc 1 n) (hk : 0 < k)
    (hr : ∀ z, z ∈ P ↔ ∃ i < k, z = a+i*d) :
    ∀ z, z ∈ reflectMember n P ↔
      ∃ i < k, z = reflectPoint n (a+(k-1)*d)+i*d := by
  intro z
  have hmax : a+(k-1)*d ≤ n :=
    (mem_Icc.mp (hP ((hr _).mpr ⟨k-1,by omega,rfl⟩))).2
  have hcalc (i : ℕ) (hi : i < k) :
      reflectPoint n (a+i*d) = reflectPoint n (a+(k-1)*d)+(k-1-i)*d := by
    have he := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    rw [show (k-1-i)*d = (k-1)*d-i*d from Nat.sub_mul _ _ _]
    unfold reflectPoint
    omega
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := (hr x).mp hx
    exact ⟨k-1-i,by omega,hcalc i hi⟩
  · rintro ⟨i,hi,rfl⟩
    have hidx : k-1-(k-1-i) = i := by omega
    have hc := hcalc (k-1-i) (by omega)
    rw [hidx] at hc
    rw [← hc]
    exact mem_image_of_mem _ ((hr _).mpr ⟨k-1-i,by omega,rfl⟩)

private theorem anchor_lattice_core {n c b t : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) (hc : c ∈ A) (hb : b ∈ A) (hbc : b ≠ c)
    (ht : A.card ≤ t) (hno : ¬ OwnsExceptionalPair n c t A) :
    ∃ P : Finset ℕ, ∃ a d k, 0 < d ∧ 0 < k ∧ c ∈ P ∧
      (∀ z, z ∈ P ↔ ∃ i < k, z = a+i*d) ∧
      P = A.filter (fun z => z % d = c % d) ∧
      ∀ z ∈ A \ P, RootPairDefect A c (min b z) (max b z) := by
  classical
  rcases lt_or_gt_of_ne hbc with hlt | hgt
  · let A' := reflectMember n A
    let c' := reflectPoint n c
    let b' := reflectPoint n b
    have hA' : A' ⊆ Icc 1 n := reflected_ground_set hA
    have hcG := hA hc
    have hbG := hA hb
    have hc' : c' ∈ A' := mem_image_of_mem _ hc
    have hb' : b' ∈ A' := mem_image_of_mem _ hb
    have hlt' : c' < b' := by
      have hcn := (mem_Icc.mp hcG).2
      dsimp [c',b',reflectPoint]; omega
    have ht' : A'.card ≤ t := by rwa [reflect_card_on_ground hA]
    obtain ⟨P,a,d,k,hd,hk,hcP,hr,hP,hout⟩ :=
      right_anchor_lattice_core hA' hc' hb' hlt' ht' (no_exception_reflects hA hcG hno)
    have hPG : P ⊆ Icc 1 n := fun _ hz => hA' ((mem_filter.mp (hP ▸ hz)).1)
    have hcore : reflectMember n P = A.filter (fun z => z % d = c % d) := by
      rw [hP,reflect_lattice_core (reflect_ground hcG) hA',
        reflected_member_involutive hA,reflect_involutive_on_ground hcG]
    refine ⟨reflectMember n P,reflectPoint n (a+(k-1)*d),d,k,hd,hk,?_,
      reflect_representation hPG hk hr,hcore,?_⟩
    · have hh := mem_image_of_mem (reflectPoint n) hcP
      change reflectPoint n (reflectPoint n c) ∈ reflectMember n P at hh
      rwa [reflect_involutive_on_ground hcG] at hh
    · intro z hz
      obtain ⟨hzA,hzP⟩ := mem_sdiff.mp hz
      have hzG := hA hzA
      have hzr : reflectPoint n z ∈ A' \ P := mem_sdiff.mpr
        ⟨mem_image_of_mem _ hzA,fun hs => hzP (by
          have hh := mem_image_of_mem (reflectPoint n) hs
          rwa [reflect_involutive_on_ground hzG] at hh)⟩
      have hh := reflect_root_pair_defect hA' (hout _ hzr)
      rw [reflected_member_involutive hA,reflect_involutive_on_ground hcG] at hh
      rcases le_total b z with hl | hl
      · have hR : reflectPoint n z ≤ b' := by
          have hbn := (mem_Icc.mp hbG).2
          dsimp [b',reflectPoint]; omega
        rw [min_eq_right hR,max_eq_left hR] at hh
        change RootPairDefect A c (reflectPoint n (reflectPoint n b))
          (reflectPoint n (reflectPoint n z)) at hh
        rw [reflect_involutive_on_ground hbG,reflect_involutive_on_ground hzG] at hh
        rwa [min_eq_left hl,max_eq_right hl]
      · have hR : b' ≤ reflectPoint n z := by
          have hzn := (mem_Icc.mp hzG).2
          dsimp [b',reflectPoint]; omega
        rw [min_eq_left hR,max_eq_right hR] at hh
        change RootPairDefect A c (reflectPoint n (reflectPoint n z))
          (reflectPoint n (reflectPoint n b)) at hh
        rw [reflect_involutive_on_ground hzG,reflect_involutive_on_ground hbG] at hh
        rwa [min_eq_right hl,max_eq_left hl]
  · exact right_anchor_lattice_core hA hc hb hgt ht hno

theorem actual_short_anchor_principle (n t h : ℕ) : ShortAnchorPrinciple n t h := by
  classical
  intro A c b hA _ ht hsize hc hb hbc hno
  obtain ⟨P,a,d,k,hd,hk,hcP,hr,hP,hout⟩ := anchor_lattice_core hA hc hb hbc ht hno
  have hsub : P ⊆ A := hP ▸ filter_subset _ _
  have hAP : NonemptyAP P := ⟨a,d,k,hd,hk,hr⟩
  have haP : a ∈ P := (hr _).mpr ⟨0,hk,by simp⟩
  have haMod := (mem_filter.mp (hP ▸ haP)).2
  refine ⟨⟨P,a,d,k,hsub,hd,hr,?_,hout,?_⟩⟩
  · intro z hz hzMod
    obtain ⟨hzA,hzP⟩ := mem_sdiff.mp hz
    exact hzP (hP.symm ▸ mem_filter.mpr ⟨hzA,hzMod.trans haMod⟩)
  · intro hclose
    have hpc := card_sdiff_add_card_eq_card hsub
    exact lattice_core_is_longest hP hAP (by omega) hclose

theorem short_family_bound_25 {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F)
    (hshort : ∀ c ∈ Icc 1 n, ∃ B ∈ F, c ∉ B ∧ B.card ≤ centerShortAvoider n)
    {A₀ : Finset ℕ} (hA₀ : A₀ ∈ crookedMembers F)
    (hmin : ∀ A ∈ crookedMembers F, A₀.card ≤ A.card)
    (hm₀ : centerMinimumSize n < (A₀.card : ℝ)) (hmv : A₀.card ≤ centerShortAvoider n) :
    (((crookedMembers F).filter fun A => A.card ≤ centerShortFamily n).card : ℝ) ≤
      centerShortBudget n A₀.card :=
  short_family_bound_from_anchor_principle hn hF hshort hA₀ hmin hm₀ hmv
    (actual_short_anchor_principle n _ _)

theorem refined_center_selection {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hsize : n.choose 2+2 ≤ F.card) :
    ∃ c ∈ Icc 1 n, ∀ B ∈ F, c ∉ B → (n : ℝ)/12 < (B.card : ℝ) := by
  apply center_selection_from_short_count hn hF hsize
  intro hshort hmin
  obtain ⟨A₀,hA₀,hv,hAmin⟩ := center_minimum_non_ap_size hn hF hsize
  exact (short_family_bound_25 hn hF hshort hA₀ hAmin (hmin A₀ hA₀) hv).trans
    (center_short_budget_margin hn (hmin A₀ hA₀).le hv)

theorem exact_refined_tail (n : ℕ) (hn : 1220000 ≤ n) :
    ExactValue n (n.choose 2+1) :=
  refined_tail_from_selected_center n hn (fun _ hF hsize => refined_center_selection hn hF hsize)

#print axioms short_family_bound_25
#print axioms refined_center_selection
#print axioms exact_refined_tail

end Erdos272.Nonstarred
