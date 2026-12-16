import Nonstarred.RootedPackingLean.Windows
import Nonstarred.RootedPackingLean.DefectiveCharges
import Nonstarred.RefinedSieveLean.Deficit

namespace Erdos272.Nonstarred

open Finset
open scoped BigOperators

def usedWindowPairs (n c : ℕ) (F Q : Finset (Finset ℕ)) (d : ℕ) : Finset (ℤ × ℤ) :=
  (rootedWindowPairs n c F d).filter fun w => affinePair c d w ∈ Q

private theorem window_pair_mixed {n c d : ℕ} {F : Finset (Finset ℕ)} {w : ℤ × ℤ}
    (hd : 0 < d) (hord : w.1 < w.2) (h₁ : w.1 ≠ 0) (h₂ : w.2 ≠ 0)
    (hlo : -(rootedLeft n c F d : ℤ) ≤ w.1) (hhi : w.2 ≤ (rootedRight n c F d : ℤ))
    (hnot : ¬ CoveredByRootedAP F c (affinePair c d w)) : w.1 < 0 ∧ 0 < w.2 := by
  by_contra! h
  have hs : w.2 < 0 ∨ 0 < w.1 := by omega
  obtain ⟨A,hA,hAP,hc,hx,hy⟩ := same_side_rooted_slot_covered hd hlo hhi hord hs
  apply hnot
  refine ⟨A,hA,hAP,?_⟩
  intro i hi
  simp only [affinePair,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

private def mixedCell (w : ℤ × ℤ) : ℕ × ℕ := (w.1.natAbs,w.2.natAbs)

theorem rooted_window_local_packing_of_slots {n c d : ℕ} {F : Finset (Finset ℕ)}
    (W : Finset (ℤ × ℤ)) (hd : 0 < d)
    (hWspec : ∀ w ∈ W, w.1 < w.2 ∧ w.1 ≠ 0 ∧ w.2 ≠ 0 ∧
      -(rootedLeft n c F d : ℤ) ≤ w.1 ∧ w.2 ≤ (rootedRight n c F d : ℤ) ∧
      ¬ CoveredByRootedAP F c (affinePair c d w)) :
    (rootedCells n c F d).card+W.card ≤
      rootedLeft n c F d * rootedRight n c F d + rootedExtent n c F d := by
  let L := rootedLeft n c F d
  let R := rootedRight n c F d
  let T := rootedCells n c F d
  let box := (range (L+1) ×ˢ range (R+1)).erase (0,0)
  have hT : T ⊆ box := by
    intro p hp
    have h₁ : p.1 ≤ L := le_sup (f := Prod.fst) hp
    have h₂ : p.2 ≤ R := le_sup (f := Prod.snd) hp
    exact mem_erase.mpr ⟨(fun he => by
      subst p
      have := (mem_filter.mp hp).2.1
      omega),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩
  have hmixed {w : ℤ × ℤ} (hw : w ∈ W) : w.1 < 0 ∧ 0 < w.2 := by
    obtain ⟨hord,h₁,h₂,hlo,hhi,hnot⟩ := hWspec w hw
    exact window_pair_mixed hd hord h₁ h₂ hlo hhi hnot
  have hW : W.image mixedCell ⊆ box := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨hneg,hpos⟩ := hmixed hw
    obtain ⟨_,_,_,hlo,hhi,_⟩ := hWspec w hw
    change -(L : ℤ) ≤ w.1 at hlo
    change w.2 ≤ (R : ℤ) at hhi
    have hx : w.1.natAbs ≤ L := by omega
    have hy : w.2.natAbs ≤ R := by omega
    refine mem_erase.mpr ⟨?_,mem_product.mpr ⟨mem_range.mpr (by simpa [mixedCell] using Nat.lt_succ_of_le hx),
      mem_range.mpr (by simpa [mixedCell] using Nat.lt_succ_of_le hy)⟩⟩
    intro he
    have hx0 : w.1.natAbs = 0 := congrArg Prod.fst he
    omega
  have hinj : Set.InjOn mixedCell (↑W : Set (ℤ × ℤ)) := by
    intro w hw v hv he
    obtain ⟨hw₁,hw₂⟩ := hmixed hw
    obtain ⟨hv₁,hv₂⟩ := hmixed hv
    have hx : w.1.natAbs = v.1.natAbs := congrArg Prod.fst he
    have hy : w.2.natAbs = v.2.natAbs := congrArg Prod.snd he
    exact Prod.ext (by omega) (by omega)
  have hdis : Disjoint T (W.image mixedCell) := by
    rw [disjoint_left]
    intro p hp hi
    obtain ⟨w,hw,hcell⟩ := mem_image.mp hi
    obtain ⟨hneg,hpos⟩ := hmixed hw
    have hx : w.1.natAbs = p.1 := congrArg Prod.fst hcell
    have hy : w.2.natAbs = p.2 := congrArg Prod.snd hcell
    have hpc := (mem_filter.mp hp).2.2.1
    obtain ⟨hA,hAP⟩ := rooted_cell_realized hd hp
    apply (hWspec w hw).2.2.2.2.2
    refine ⟨_,hA,hAP,?_⟩
    intro i hi
    simp only [affinePair,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · have hz := (affinePoint_mem (d := d) (x := 0) hpc (by omega) (by omega)).1
      simpa [affinePoint] using hz
    · exact (affinePoint_mem hpc (by omega) (by omega)).1
    · exact (affinePoint_mem hpc (by omega) (by omega)).1
  have h := card_le_card (union_subset hT hW)
  rw [card_union_of_disjoint hdis,card_image_of_injOn hinj] at h
  have hzero : (0,0) ∈ range (L+1) ×ˢ range (R+1) := by simp
  change T.card+W.card ≤ ((range (L+1) ×ˢ range (R+1)).erase (0,0)).card at h
  rw [card_erase_of_mem hzero,card_product,card_range,card_range] at h
  simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul] at h
  change T.card+W.card ≤ L*R+(L+R)
  omega

theorem rooted_window_local_packing {n c d : ℕ} {F Q : Finset (Finset ℕ)}
    (hd : 0 < d) (hQ : ∀ S ∈ Q, ¬ CoveredByRootedAP F c S) :
    (rootedCells n c F d).card+(usedWindowPairs n c F Q d).card ≤
      rootedLeft n c F d * rootedRight n c F d + rootedExtent n c F d := by
  apply rooted_window_local_packing_of_slots _ hd
  intro w hw
  obtain ⟨hw,hmem⟩ := mem_filter.mp hw
  obtain ⟨hord,h₁,h₂,hlo,hhi,_⟩ := mem_rooted_window_pair hw
  exact ⟨hord,h₁,h₂,hlo,hhi,hQ _ hmem⟩

theorem rooted_window_packing {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    ((rootedMembers F c).card : ℝ) +
        ∑ d ∈ apSteps n, ((rootedWindowPairs n c F d).card : ℝ) ≤
      (n.choose 2 : ℝ)+∑ d ∈ apSteps n, ((rootedExtent n c F d : ℝ)^2/4+rootedExtent n c F d) := by
  classical
  obtain ⟨Q,hQ,hQcard,hQdef⟩ := rooted_crooked_pair_charges (c := c) hF
  let G := (noncentralGround n c).powersetCard 2
  let W := rootedWindowImage n c F
  let f := fun p : Sigma (fun _ : ℕ => ℤ × ℤ) => affinePair c p.1 p.2
  let U := (apSteps n).sigma (usedWindowPairs n c F Q)
  have hWinj := rooted_window_map_injective hF hc
  have hW : W ⊆ G := by
    intro S hS
    obtain ⟨⟨d,w⟩,hmem,rfl⟩ := mem_image.mp hS
    obtain ⟨hd,hw⟩ := mem_sigma.mp hmem
    exact (rooted_window_image_spec hF hc (mem_Icc.mp hd).1 hw).2.1
  have hWcard : W.card = ∑ d ∈ apSteps n, (rootedWindowPairs n c F d).card := by
    change ((rootedWindowCatalogue n c F).image f).card = _
    rw [card_image_of_injOn hWinj]
    exact card_sigma _ _
  have hU : U ⊆ rootedWindowCatalogue n c F := by
    intro p hp
    obtain ⟨hd,hw⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hd,(mem_filter.mp hw).1⟩
  have hInt : Q ∩ W = U.image f := by
    ext S
    constructor
    · intro h
      obtain ⟨hQ',hW'⟩ := mem_inter.mp h
      obtain ⟨⟨d,w⟩,hw,rfl⟩ := mem_image.mp hW'
      obtain ⟨hd,hw⟩ := mem_sigma.mp hw
      exact mem_image.mpr ⟨⟨d,w⟩,mem_sigma.mpr ⟨hd,mem_filter.mpr ⟨hw,hQ'⟩⟩,rfl⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(mem_filter.mp (mem_sigma.mp hp).2).2,mem_image.mpr ⟨p,hU hp,rfl⟩⟩
  have hIntCard : (Q∩W).card = ∑ d ∈ apSteps n, (usedWindowPairs n c F Q d).card := by
    have hinj : Set.InjOn f (↑U : Set (Sigma fun _ : ℕ => ℤ × ℤ)) :=
      hWinj.mono (fun _ hp => hU hp)
    rw [hInt,card_image_of_injOn hinj]
    exact card_sigma _ _
  have hG : G.card = (n-1).choose 2 := by
    dsimp [G,noncentralGround]
    rw [card_powersetCard,card_erase_of_mem hc,Nat.card_Icc]
    congr 1
  have hcQ := card_union_add_card_inter Q W
  have hG' : (Q∪W).card ≤ G.card := card_le_card (union_subset hQ hW)
  rw [hG] at hG'
  have hpascal : n-1+(n-1).choose 2 = n.choose 2 := by
    have hn : (n-1).succ = n := by have := (mem_Icc.mp hc).1.trans (mem_Icc.mp hc).2; omega
    have h := Nat.choose_succ_succ (n-1) 1
    rw [hn,Nat.choose_one_right] at h
    exact h.symm
  let C := (apSteps n).sigma (rootedCells n c F)
  have hAP : (rootedAPsAtLeastThree F c).card ≤ ∑ d ∈ apSteps n, (rootedCells n c F d).card := by
    have hcov : rootedAPsAtLeastThree F c ⊆ C.image (fun p => scaledRootedInterval c p.1 p.2) := by
      intro A hA
      obtain ⟨d,hd,p,hp,he⟩ := rooted_cells_cover hF hA
      exact mem_image.mpr ⟨⟨d,p⟩,mem_sigma.mpr ⟨hd,hp⟩,he.symm⟩
    exact (card_le_card hcov).trans (card_image_le.trans_eq (card_sigma _ _))
  have hs := rooted_members_count_split hF hc
  rw [← hQcard] at hs
  have hpackNat : (rootedMembers F c).card+W.card ≤ n.choose 2+
      ∑ d ∈ apSteps n, (rootedLeft n c F d*rootedRight n c F d+rootedExtent n c F d) := by
    have hsum := sum_le_sum (s := apSteps n) (fun d hd => rooted_window_local_packing
      (n := n) (c := c) (F := F) (Q := Q) (mem_Icc.mp hd).1 hQdef)
    rw [sum_add_distrib,← hIntCard] at hsum
    omega
  rw [hWcard] at hpackNat
  have hpack : ((rootedMembers F c).card : ℝ)+∑ d ∈ apSteps n, ((rootedWindowPairs n c F d).card : ℝ) ≤
      (n.choose 2 : ℝ)+∑ d ∈ apSteps n, ((rootedLeft n c F d : ℝ)*rootedRight n c F d+rootedExtent n c F d) := by
    exact_mod_cast hpackNat
  refine hpack.trans (add_le_add_left (sum_le_sum ?_) _)
  intro d hd
  simp only [rootedExtent,Nat.cast_add]
  nlinarith only [sq_nonneg ((rootedLeft n c F d : ℝ)-rootedRight n c F d)]

theorem actual_rooted_window_loss {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : c ∈ Icc 1 n) :
    ((rootedMembers F c).card : ℝ)+(53/1000 : ℝ)*
      (∑ d ∈ apSteps n, (rootedExtent n c F d : ℝ)^2) ≤
      (n.choose 2 : ℝ)+(354/100 : ℝ)*n*(1+Real.log n)+n :=
  actual_rooted_window_loss_from_packing hF hc (rooted_window_packing hF hc)

theorem refined_deficit_from_avoider_and_exception_budgets {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1220000 ≤ n) (hF : Admissible n F) (hc : c ∈ Icc 1 n)
    (hsize : n.choose 2+2 ≤ F.card)
    (havoid : ((F.filter fun B => c ∉ B).card : ℝ) ≤
      (n : ℝ)*tailAvoiderRatio n (Real.log n))
    (hE : ∀ B ∈ F, c ∉ B → ∃ E : Finset (Finset ℕ),
      (E.card : ℝ) ≤ (n : ℝ)*tailExceptions (Real.log n) ∧
      ∀ A ∈ rootedMembers (crookedMembers F) c, A ∉ E → hittingDefect A B c) :
    ∀ B ∈ F, c ∉ B → B.card < n ∧
      ((n-1-B.card).choose 2 : ℝ) ≤ (4464/100000 : ℝ)*(n : ℝ)^2 :=
  refined_deficit_from_packing_and_exceptions hn hF hc hsize havoid (rooted_window_packing hF hc) hE

#print axioms refined_deficit_from_avoider_and_exception_budgets
#print axioms rooted_window_packing
#print axioms actual_rooted_window_loss

end Erdos272.Nonstarred
