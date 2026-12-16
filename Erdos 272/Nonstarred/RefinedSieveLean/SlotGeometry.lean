import Nonstarred.RefinedSieveLean.RootedExtents

namespace Erdos272.Nonstarred

open Finset

theorem rooted_cell_realized {n c d : ℕ} {F : Finset (Finset ℕ)} {p : ℕ × ℕ}
    (hd : 0 < d) (hp : p ∈ rootedCells n c F d) :
    scaledRootedInterval c d p ∈ F ∧ NonemptyAP (scaledRootedInterval c d p) := by
  refine ⟨(mem_filter.mp hp).2.2.2,
    c-p.1*d,d,p.1+p.2+1,hd,by omega,?_⟩
  intro x
  simp only [scaledRootedInterval,mem_image,mem_range]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem same_side_rooted_slot_covered {n c d : ℕ} {F : Finset (Finset ℕ)}
    {u v : ℤ} (hd : 0 < d)
    (hu : -(rootedLeft n c F d : ℤ) ≤ u) (hv : v ≤ (rootedRight n c F d : ℤ))
    (huv : u < v) (hs : v < 0 ∨ 0 < u) :
    ∃ A ∈ F, NonemptyAP A ∧ c ∈ A ∧ affinePoint c d u ∈ A ∧ affinePoint c d v ∈ A := by
  let P := rootedCells n c F d
  have hP : P.Nonempty := by
    by_contra! he
    have hzero : P = ∅ := not_nonempty_iff_eq_empty.mp he
    have hL : rootedLeft n c F d = 0 := by change P.sup _ = _; simp [hzero]
    have hR : rootedRight n c F d = 0 := by change P.sup _ = _; simp [hzero]
    rw [hL,Nat.cast_zero,neg_zero] at hu
    rw [hR,Nat.cast_zero] at hv
    omega
  have hrealize {p : ℕ × ℕ} (hp : p ∈ P)
      (hlo : -(p.1 : ℤ) ≤ u) (hhi : v ≤ (p.2 : ℤ)) :
      ∃ A ∈ F, NonemptyAP A ∧ c ∈ A ∧ affinePoint c d u ∈ A ∧ affinePoint c d v ∈ A := by
    obtain ⟨hmem,hap⟩ := rooted_cell_realized hd hp
    have hpc := (mem_filter.mp hp).2.2.1
    have h₀ : affinePoint c d (0 : ℤ) = c := by simp [affinePoint]
    refine ⟨_,hmem,hap,h₀ ▸ (affinePoint_mem hpc (by omega) (by omega)).1,
      (affinePoint_mem hpc hlo (huv.le.trans hhi)).1,
      (affinePoint_mem hpc (hlo.trans huv.le) hhi).1⟩
  rcases hs with hneg | hpos
  · obtain ⟨p,hp,he⟩ := exists_mem_eq_sup P hP Prod.fst
    change rootedLeft n c F d = p.1 at he
    rw [he] at hu
    exact hrealize hp hu (by omega)
  · obtain ⟨p,hp,he⟩ := exists_mem_eq_sup P hP Prod.snd
    change rootedRight n c F d = p.2 at he
    rw [he] at hv
    exact hrealize hp (by omega) hv

theorem same_side_rooted_slot_not_defective {n c d : ℕ} {F : Finset (Finset ℕ)}
    {u v : ℤ} {B : Finset ℕ} (hF : Admissible n F) (hB : B ∈ F)
    (hd : 0 < d) (hu : -(rootedLeft n c F d : ℤ) ≤ u)
    (hv : v ≤ (rootedRight n c F d : ℤ)) (huv : u < v) :
    (v < 0 → ¬ DefectiveTriple B (affinePoint c d u) (affinePoint c d v) c) ∧
    (0 < u → ¬ DefectiveTriple B c (affinePoint c d u) (affinePoint c d v)) := by
  have hprivate {x y z : ℕ} (hcover : ∃ A ∈ F, NonemptyAP A ∧ x ∈ A ∧ y ∈ A ∧ z ∈ A) :
      ¬ DefectiveTriple B x y z := by
    obtain ⟨A,hAF,hAP,hx,hy,hz⟩ := hcover
    intro hdef
    have hne : B ≠ A := fun he => hdef.2.2.2.2.2
      (tripleHull_subset_of_AP (he.symm ▸ hAP) hdef.2.2.1 hdef.2.2.2.1 hdef.2.2.2.2.1)
    exact defectiveTriple_private hF.1.1 hB hAF hne hdef ⟨hx,hy,hz⟩
  constructor
  · intro h
    obtain ⟨A,hA,hAP,hc,hx,hy⟩ := same_side_rooted_slot_covered hd hu hv huv (Or.inl h)
    exact hprivate ⟨A,hA,hAP,hx,hy,hc⟩
  · intro h
    exact hprivate (same_side_rooted_slot_covered hd hu hv huv (Or.inr h))

#print axioms same_side_rooted_slot_not_defective

end Erdos272.Nonstarred
