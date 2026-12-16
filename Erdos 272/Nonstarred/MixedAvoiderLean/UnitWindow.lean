import Nonstarred.RootedPackingLean.Packing
import Nonstarred.MixedAvoiderLean.OutsidePairs

namespace Erdos272.Nonstarred

open Finset

def unitWindow (n c : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (Icc (c-rootedLeft n c F 1) (c+rootedRight n c F 1)).erase c

theorem unit_window_ground {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    unitWindow n c F ⊆ noncentralGround n c ∧
      (unitWindow n c F).card = rootedExtent n c F 1 := by
  have ⟨hlo,hhi⟩ := rooted_window_endpoint_bounds hF hc (d := 1) (by decide)
  simp only [mul_one] at hlo hhi
  constructor
  · intro x hx
    obtain ⟨hne,hgx⟩ := mem_erase.mp hx
    have ⟨h₁,h₂⟩ := mem_Icc.mp hgx
    exact mem_erase.mpr ⟨hne,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · rw [unitWindow,card_erase_of_mem (mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩),
      Nat.card_Icc,rootedExtent]
    omega

theorem unit_window_packing {n c : ℕ} {F Q : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hQ : ∀ S ∈ Q, ¬ CoveredByRootedAP F c S) :
    let I := unitWindow n c F
    let T : ℝ := I.card
    ((rootedCells n c F 1).card : ℝ)+((Q∩I.powersetCard 2).card : ℝ) ≤ T^2/4+T := by
  dsimp only
  let I := unitWindow n c F
  let M := Q∩I.powersetCard 2
  let Z := windowOffsets (rootedLeft n c F 1) (rootedRight n c F 1)
  let W := (Z ×ˢ Z).filter fun w => w.1 < w.2 ∧ affinePair c 1 w ∈ Q
  have hb := rooted_window_endpoint_bounds hF hc (d := 1) (by decide)
  have hcL : rootedLeft n c F 1 ≤ c := by simp only [mul_one] at hb; omega
  have hcLz : (rootedLeft n c F 1 : ℤ) ≤ c := by exact_mod_cast hcL
  have hz (x : ℕ) (hx : x ∈ I) : (x : ℤ)-c ∈ Z := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    have hl' : ((c-rootedLeft n c F 1 : ℕ) : ℤ) ≤ x := by exact_mod_cast hl
    have hr' : (x : ℤ) ≤ (c : ℤ)+rootedRight n c F 1 := by exact_mod_cast hr
    rw [Nat.cast_sub hcL] at hl'
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hmap (x : ℕ) : affinePoint c 1 ((x : ℤ)-c) = x := by
    unfold affinePoint
    rw [Nat.cast_one,one_mul,add_sub_cancel,Int.toNat_natCast]
  have hcov : M ⊆ W.image (affinePair c 1) := by
    intro S hS
    obtain ⟨hq,hs⟩ := mem_inter.mp hS
    obtain ⟨hI,hsize⟩ := mem_powersetCard.mp hs
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hsize
    have hordered (x y : ℕ) (hxy : x < y) (hx : x ∈ I) (hy : y ∈ I)
        (hq : ({x,y} : Finset ℕ) ∈ Q) : ({x,y} : Finset ℕ) ∈ W.image (affinePair c 1) := by
      let w : ℤ × ℤ := ((x : ℤ)-c,(y : ℤ)-c)
      have he : affinePair c 1 w = {x,y} := by simp [w,affinePair,hmap]
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_product.mpr ⟨hz x hx,hz y hy⟩,?_,he ▸ hq⟩,he⟩
      exact sub_lt_sub_right (by exact_mod_cast hxy) _
    rcases lt_or_gt_of_ne hab with h | h
    · exact hordered a b h (hI (by simp)) (hI (by simp)) hq
    · rw [pair_comm]
      exact hordered b a h (hI (by simp)) (hI (by simp)) (pair_comm a b ▸ hq)
  have hbook := rooted_window_local_packing_of_slots (n := n) (c := c) (d := 1) (F := F) W (by decide) (by
    intro w hw
    obtain ⟨hZ,hord,hq⟩ := mem_filter.mp hw
    obtain ⟨h₁,h₂⟩ := mem_product.mp hZ
    exact ⟨hord,(mem_erase.mp h₁).1,(mem_erase.mp h₂).1,
      (mem_Icc.mp (mem_erase.mp h₁).2).1,(mem_Icc.mp (mem_erase.mp h₂).2).2,hQ _ hq⟩)
  have hh := (card_le_card hcov).trans card_image_le
  have hc' : (I.card : ℝ) = (rootedLeft n c F 1 : ℝ)+rootedRight n c F 1 := by
    exact_mod_cast (unit_window_ground hF hc).2
  have hnat : (rootedCells n c F 1).card+M.card ≤
      rootedLeft n c F 1*rootedRight n c F 1+I.card := by
    rw [(unit_window_ground hF hc).2]
    omega
  have hreal : ((rootedCells n c F 1).card : ℝ)+(M.card : ℝ) ≤
      (rootedLeft n c F 1 : ℝ)*rootedRight n c F 1+I.card := by exact_mod_cast hnat
  change ((rootedCells n c F 1).card : ℝ)+(M.card : ℝ) ≤ (I.card : ℝ)^2/4+I.card
  nlinarith only [hreal,hc',sq_nonneg ((rootedLeft n c F 1 : ℝ)-rootedRight n c F 1)]

#print axioms unit_window_packing

end Erdos272.Nonstarred
