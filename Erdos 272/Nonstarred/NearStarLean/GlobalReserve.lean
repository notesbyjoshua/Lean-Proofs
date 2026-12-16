import Nonstarred.NearStarLean.GlobalCatalogue
import Nonstarred.NearStarLean.ExceptionalCatalogue
import Nonstarred.NearStarLean.ReserveGeometry

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

noncomputable def reservedAPSlots (n c d : ℕ) (F : Finset (Finset ℕ))
    (R : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  (apSlots n c F d).filter fun w => affinePair c d w ∈ R.image reservePair

theorem reservedAPSlots_coordinates {n c d a l r b : ℕ} {F : Finset (Finset ℕ)}
    {I : Finset (ℕ × ℕ)} {w : ℤ × ℤ}
    (hF : Admissible n F) (hd : 0 < d) (hca : c < a) (hlr : l ≤ r)
    (hI : ∀ q ∈ I, Icc q.1 q.2 ∈ F)
    (hw : w ∈ reservedAPSlots n c d F (reservedEndpoints a l r b I)) :
    0 < w.1 ∧ w.1+1 < w.2 ∧
      (c+w.1.toNat*d,c+w.2.toNat*d) ∈ reservedEndpoints a l r b I := by
  classical
  obtain ⟨hwP,hwR⟩ := mem_filter.mp hw
  obtain ⟨q,hq,he⟩ := mem_image.mp hwR
  obtain ⟨hbox,hcutL,hcutR,_⟩ := mem_filter.mp hq
  have ha := (mem_Icc.mp (mem_product.mp hbox).1).1
  have hquv : q.1 < q.2 := by omega
  obtain ⟨hbad,hxZ,hyZ,_⟩ := apSlot_realized hd hwP
  let x := affinePoint c d w.1
  let y := affinePoint c d w.2
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hxy : x < y := by
    exact_mod_cast (show (x : ℤ) < (y : ℤ) by
      change (affinePoint c d w.1 : ℤ) < (affinePoint c d w.2 : ℤ)
      rw [hxZ,hyZ]
      exact add_lt_add_left (mul_lt_mul_of_pos_left hbad.1 hdZ) _)
  change ({q.1,q.2} : Finset ℕ) = {x,y} at he
  have hx : x ∈ ({q.1,q.2} : Finset ℕ) := he.symm ▸ mem_insert_self _ _
  have hy : y ∈ ({q.1,q.2} : Finset ℕ) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hx hy
  have hxq : x = q.1 := by omega
  have hyq : y = q.2 := by omega
  have hcx : (c : ℤ) < (x : ℤ) := by exact_mod_cast (show c < x by omega)
  have hcy : (c : ℤ) < (y : ℤ) := by exact_mod_cast (show c < y by omega)
  change (x : ℤ) = _ at hxZ
  change (y : ℤ) = _ at hyZ
  have hp : 0 < w.1 := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos hdZ.le hh
    omega
  have hp' : 0 < w.2 := hp.trans hbad.1
  have hxN : x = c+w.1.toNat*d := by
    exact_mod_cast (show (x : ℤ) = ((c+w.1.toNat*d : ℕ) : ℤ) by
      rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hp.le,hxZ]
      ring)
  have hyN : y = c+w.2.toNat*d := by
    exact_mod_cast (show (y : ℤ) = ((c+w.2.toNat*d : ℕ) : ℤ) by
      rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hp'.le,hyZ]
      ring)
  have hR' : (c+w.1.toNat*d,c+w.2.toNat*d) ∈ reservedEndpoints a l r b I := by
    rw [← hxN,← hyN,hxq,hyq]
    exact hq
  obtain ⟨p,hpCell,_⟩ := mem_biUnion.mp hwP
  obtain ⟨_,_,hpc,hpF⟩ := mem_filter.mp hpCell
  have hgap := reserved_endpoints_not_consecutive hF hpc hI hpF hR'
  have hgap' : (w.1.toNat : ℤ)+1 < (w.2.toNat : ℤ) := by exact_mod_cast hgap
  rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hp'.le] at hgap'
  exact ⟨hp,hgap',hR'⟩

private theorem positive_avoider_center_bound {n c h : ℕ} {F : Finset (Finset ℕ)}
    {I : Finset (ℕ × ℕ)} (hF : Admissible n F) (hne : I.Nonempty)
    (hI : ∀ p ∈ I, p.1 ≤ p.2 ∧ c < p.1 ∧ Icc p.1 p.2 ∈ F ∧ n ≤ (Icc p.1 p.2).card+h) :
    c ≤ h := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hI p hp
  have hb : p.2 ≤ n := (hF.1.1.1 _ h₃ _ (mem_Icc.mpr ⟨h₁,le_rfl⟩)).2
  rw [Nat.card_Icc] at h₄
  omega

theorem global_line_reserve_capacity {n c h d a l r b : ℕ}
    {F : Finset (Finset ℕ)} {I : Finset (ℕ × ℕ)}
    (hF : Admissible n F) (hd : 0 < d) (hca : c < a) (hlr : l ≤ r) (hbn : b ≤ n)
    (hh : h ≤ n) (hnear : 10*h ≤ 3*n+2)
    (hI : ∀ p ∈ I, p.1 ≤ p.2 ∧ c < p.1 ∧ Icc p.1 p.2 ∈ F ∧ n ≤ (Icc p.1 p.2).card+h)
    (hQ : (reservedAPSlots n c d F (reservedEndpoints a l r b I)).Nonempty) :
    (apCells n c F d).card + (reservedAPSlots n c d F (reservedEndpoints a l r b I)).card ≤
      (apSlots n c F d).card := by
  classical
  let D := apCells n c F d
  let P := apSlots n c F d
  let Q := reservedAPSlots n c d F (reservedEndpoints a l r b I)
  have hsize : ∀ p ∈ D, 3 ≤ p.1+p.2 := fun p hp => (mem_filter.mp hp).2.1
  have hIF : ∀ p ∈ I, Icc p.1 p.2 ∈ F := fun p hp => (hI p hp).2.2.1
  have geom {w : ℤ × ℤ} (hw : w ∈ Q) : 0 < w.1 ∧ w.1+1 < w.2 ∧
      (c+w.1.toNat*d,c+w.2.toNat*d) ∈ reservedEndpoints a l r b I :=
    reservedAPSlots_coordinates hF hd hca hlr hIF hw
  have hQP : Q ⊆ P := filter_subset _ _
  by_cases hthin : ∀ p ∈ D, p.1 ≤ 1
  · exact thin_line_reserve_capacity (fun p hp => ⟨hsize p hp,hthin p hp⟩)
      (apSlots_cover n c F d) hQP (fun w hw => ⟨(geom hw).1,(geom hw).2.1⟩)
  · push_neg at hthin
    obtain ⟨p,hp,hp₁⟩ := hthin
    obtain ⟨L,hL,hle⟩ := exists_max_image D Prod.fst ⟨p,hp⟩
    obtain ⟨M,hM,hMle⟩ := exists_max_image D Prod.snd ⟨p,hp⟩
    have hL2 : 2 ≤ L.1 := by have := hle p hp; omega
    have hQgeom {w : ℤ × ℤ} (hw : w ∈ Q) : w.2.toNat ≤ M.2 := by
      obtain ⟨s,hs,hw'⟩ := mem_biUnion.mp (hQP hw)
      have hy := (mem_Icc.mp (mem_product.mp (mem_filter.mp hw').1).2).2
      have hy' : w.2 ≤ (M.2 : ℤ) := hy.trans (by exact_mod_cast (hMle s hs))
      exact Int.toNat_le.mpr (by simpa using hy')
    have hcoords {w : ℤ × ℤ} (hw : w ∈ Q) : 1 ≤ w.1.toNat ∧
        w.2.toNat ≤ M.2 ∧ (c+w.1.toNat*d,c+w.2.toNat*d) ∈ reservedEndpoints a l r b I := by
      have h := geom hw
      exact ⟨by omega,hQgeom hw,h.2.2⟩
    obtain ⟨w,hw⟩ := hQ
    have hM2 : 2 ≤ M.2 := by
      have h := geom hw
      have := hQgeom hw
      omega
    have hIn : I.Nonempty := by
      obtain ⟨_,_,_,t,ht,_,_⟩ := mem_filter.mp (hcoords hw).2.2
      exact ⟨t,ht⟩
    have hch := positive_avoider_center_bound hF hIn hI
    obtain ⟨_,_,hLc,hLF⟩ := mem_filter.mp hL
    have hleft : c-L.1*d ∈ scaledRootedInterval c d L :=
      mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    have hground := (hF.1.1.1 _ hLF _ hleft).1
    have hLd : L.1 ≤ (h-1)/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    let QN := Q.image fun w => (w.1.toNat,w.2.toNat)
    have hQN : QN.card = Q.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have hxp := geom hx
      have hyp := geom hy
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      dsimp at h₁ h₂
      exact Prod.ext
        (by have := Int.toNat_of_nonneg hxp.1.le; have := Int.toNat_of_nonneg hyp.1.le; omega)
        (by
          have := Int.toNat_of_nonneg (show 0 ≤ x.2 by omega)
          have := Int.toNat_of_nonneg (show 0 ≤ y.2 by omega)
          omega)
    have hQNne : QN.Nonempty := ⟨_,mem_image_of_mem _ hw⟩
    have hcap := thick_line_capacity_of_actual_reserves hd hbn hh hnear hL2 hM2 hLd hQNne
      (fun p hp => ⟨(hI p hp).1,(hI p hp).2.2.2⟩)
      (fun q hq => by
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
        exact hcoords hw)
      hsize (fun p hp => ⟨hle p hp,hMle p hp⟩) ⟨L,hL,rfl⟩ ⟨M,hM,rfl⟩
      (apSlots_cover n c F d)
    rwa [hQN] at hcap

theorem global_reserved_overlap {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    (R : Finset (ℕ × ℕ)) :
    (globalAPCharges n c F ∩ R.image reservePair).card =
      ∑ d ∈ apSteps n, (reservedAPSlots n c d F R).card := by
  let T := (apSteps n).sigma fun d => reservedAPSlots n c d F R
  let f : Sigma (fun _ : ℕ => ℤ × ℤ) → Finset ℕ := fun p => affinePair c p.1 p.2
  have he : globalAPCharges n c F ∩ R.image reservePair = T.image f := by
    ext S
    constructor
    · intro hS
      obtain ⟨hP,hR⟩ := mem_inter.mp hS
      obtain ⟨⟨d,w⟩,hd,rfl⟩ := mem_image.mp hP
      obtain ⟨hd,hw⟩ := mem_sigma.mp hd
      exact mem_image.mpr ⟨⟨d,w⟩,mem_sigma.mpr ⟨hd,mem_filter.mpr ⟨hw,hR⟩⟩,rfl⟩
    · intro hS
      obtain ⟨⟨d,w⟩,hd,rfl⟩ := mem_image.mp hS
      obtain ⟨hd,hw⟩ := mem_sigma.mp hd
      obtain ⟨hw,hR⟩ := mem_filter.mp hw
      exact mem_inter.mpr ⟨mem_image.mpr ⟨⟨d,w⟩,mem_sigma.mpr ⟨hd,hw⟩,rfl⟩,hR⟩
  rw [he,card_image_of_injOn]
  · exact card_sigma _ _
  · apply (globalAPCharges_injOn hF).mono
    intro p hp
    obtain ⟨hd,hw⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hd,(mem_filter.mp hw).1⟩

#print axioms global_reserved_overlap
#print axioms reservedAPSlots_coordinates
#print axioms global_line_reserve_capacity

end Erdos272.Nonstarred
