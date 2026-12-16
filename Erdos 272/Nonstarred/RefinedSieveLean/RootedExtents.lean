import Nonstarred.NearStarLean.GlobalCatalogue
import Nonstarred.RefinedTailLean.Assemble

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def rootedCells (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun p =>
    2 ≤ p.1+p.2 ∧ p.1*d ≤ c ∧ scaledRootedInterval c d p ∈ F

def rootedLeft (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : ℕ :=
  (rootedCells n c F d).sup Prod.fst

def rootedRight (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : ℕ :=
  (rootedCells n c F d).sup Prod.snd

def rootedExtent (n c : ℕ) (F : Finset (Finset ℕ)) (d : ℕ) : ℕ :=
  rootedLeft n c F d + rootedRight n c F d

theorem rooted_cell_ground_bounds {n c d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) {p : ℕ × ℕ} (hp : p ∈ rootedCells n c F d) :
    p.1*d+1 ≤ c ∧ c+p.2*d ≤ n := by
  obtain ⟨_,_,hpc,hmem⟩ := mem_filter.mp hp
  have hl : c-p.1*d ∈ scaledRootedInterval c d p := by
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
  have hr : c+p.2*d ∈ scaledRootedInterval c d p := by
    exact mem_image.mpr ⟨p.1+p.2,mem_range.mpr (by omega),by rw [Nat.add_mul]; omega⟩
  have h₁ := (hF.1.1.1 _ hmem _ hl).1
  have h₂ := (hF.1.1.1 _ hmem _ hr).2
  exact ⟨by omega,h₂⟩

theorem rooted_extent_le_div {n c d : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) (hd : 0 < d) :
    rootedExtent n c F d ≤ (n-1)/d := by
  have hL : rootedLeft n c F d ≤ (c-1)/d := by
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_div_iff_mul_le hd).mpr (by have := (rooted_cell_ground_bounds hF hp).1; omega)
  have hR : rootedRight n c F d ≤ (n-c)/d := by
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_div_iff_mul_le hd).mpr (by have := (rooted_cell_ground_bounds hF hp).2; omega)
  apply (Nat.le_div_iff_mul_le hd).mpr
  unfold rootedExtent
  rw [add_mul]
  have h₁ := (Nat.le_div_iff_mul_le hd).mp hL
  have h₂ := (Nat.le_div_iff_mul_le hd).mp hR
  obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
  omega

theorem actual_rooted_window_span {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    (∑ d ∈ apSteps n, (rootedExtent n c F d : ℝ)) ≤ (n : ℝ)*(1+Real.log n) := by
  apply rooted_window_span_bound (hK := Subset.rfl)
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have h := (Nat.le_div_iff_mul_le hd').mp (rooted_extent_le_div hF hc hd')
  apply (le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast hd')).mpr
  exact_mod_cast (h.trans (Nat.sub_le n 1))

theorem rooted_cell_count {n c d : ℕ} {F : Finset (Finset ℕ)} :
    (rootedCells n c F d).card ≤
      rootedLeft n c F d * rootedRight n c F d + rootedExtent n c F d := by
  let L := rootedLeft n c F d
  let R := rootedRight n c F d
  let box := (range (L+1) ×ˢ range (R+1)).erase (0,0)
  have hs : rootedCells n c F d ⊆ box := by
    intro p hp
    have h₁ : p.1 ≤ L := le_sup (f := Prod.fst) hp
    have h₂ : p.2 ≤ R := le_sup (f := Prod.snd) hp
    exact mem_erase.mpr ⟨(fun he => by
      subst p
      have := (mem_filter.mp hp).2.1
      omega),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩
  have hzero : (0,0) ∈ range (L+1) ×ˢ range (R+1) := by simp
  have h := card_le_card hs
  change _ ≤ ((range (L+1) ×ˢ range (R+1)).erase (0,0)).card at h
  rw [card_erase_of_mem hzero,card_product,card_range,card_range] at h
  change _ ≤ L*R+(L+R)
  simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul] at h
  omega

noncomputable def rootedAPsAtLeastThree (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (rootedMembers F c).filter fun A => 3 ≤ A.card ∧ NonemptyAP A

theorem rooted_cells_cover {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F)
    {A : Finset ℕ} (hA : A ∈ rootedAPsAtLeastThree F c) :
    ∃ d ∈ apSteps n, ∃ p ∈ rootedCells n c F d, A = scaledRootedInterval c d p := by
  classical
  obtain ⟨hr,hsize,hap⟩ := mem_filter.mp hA
  obtain ⟨hm,hc⟩ := mem_filter.mp hr
  obtain ⟨d,hd,p,hp,hpc,he⟩ := scaledRootedInterval_of_AP_card (k := 2) hap hc hsize
  have hm' {j : ℕ} (hj : j ≤ p.1+p.2) : c-p.1*d+j*d ∈ A :=
    he.symm ▸ mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  have hlo := (hF.1.1.1 A hm _ (hm' (j := 0) (by omega))).1
  have hhi := (hF.1.1.1 A hm _ (hm' (j := p.1+p.2) le_rfl)).2
  have hstep := (hF.1.1.1 A hm _ (hm' (j := 1) (by omega))).2
  have hcn := (hF.1.1.1 A hm c hc).2
  rw [Nat.add_mul] at hhi
  have hmul (x : ℕ) : x ≤ x*d := by simpa using Nat.mul_le_mul_left x hd
  have h₁ := hmul p.1
  have h₂ := hmul p.2
  refine ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,p,?_,he⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    hp,hpc,he ▸ hm⟩

theorem actual_rooted_ap_count {n c : ℕ} {F : Finset (Finset ℕ)} (hF : Admissible n F) :
    ((rootedAPsAtLeastThree F c).card : ℝ) ≤
      ∑ d ∈ apSteps n, ((rootedExtent n c F d : ℝ)^2/4+rootedExtent n c F d) := by
  let K := (apSteps n).sigma (rootedCells n c F)
  have hsub : rootedAPsAtLeastThree F c ⊆
      K.image (fun p => scaledRootedInterval c p.1 p.2) := by
    intro A hA
    obtain ⟨d,hd,p,hp,he⟩ := rooted_cells_cover hF hA
    exact mem_image.mpr ⟨⟨d,p⟩,mem_sigma.mpr ⟨hd,hp⟩,he.symm⟩
  have h := (card_le_card hsub).trans (card_image_le.trans_eq (card_sigma _ _))
  have hcast : ((rootedAPsAtLeastThree F c).card : ℝ) ≤
      ∑ d ∈ apSteps n, ((rootedCells n c F d).card : ℝ) := by exact_mod_cast h
  refine hcast.trans (sum_le_sum ?_)
  intro d hd
  have hcount := rooted_cell_count (n := n) (c := c) (d := d) (F := F)
  have ht : ((rootedCells n c F d).card : ℝ) ≤
      (rootedLeft n c F d : ℝ)*rootedRight n c F d+rootedExtent n c F d := by exact_mod_cast hcount
  simp only [rootedExtent,Nat.cast_add] at *
  nlinarith only [ht,sq_nonneg ((rootedLeft n c F d : ℝ)-rootedRight n c F d)]

#print axioms actual_rooted_window_span
#print axioms actual_rooted_ap_count

end Erdos272.Nonstarred
