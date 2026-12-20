import Nonstarred.Cutoff820.AllOrders.FiniteSites
import Nonstarred.Cutoff820.AllOrders.FiniteCharges

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- The quadratic part of the finite pitch comparison, using the
board-wide label multiplicity and an arbitrary bound on clique size. -/
theorem finite_pitch {n k d u z v : ℕ} {F C : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : Admissible n F) (hc : C ⊆ F) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hl : ∀ A ∈ C, k ≤ (P A).card)
    (hr : ∀ A ∈ C, ∀ x, x ∈ P A ↔ ∃ i < (P A).card, x = a A+i*d)
    (hU : ∀ A ∈ C, P A ⊆ U)
    (hv : ∀ A ∈ C, ((A \ P A) ∩ U).card ≤ v)
    (hz : ∀ y, (C.filter fun A => block y d (cliqueWidth d u) ⊆ P A).card ≤ z) :
    let t := cliqueWidth d u
    let w := siteLimit n k d t * z
    let g := labelLimit n k d t
    let D := offBudget u v w z t g
    C.card < w ∨ C.card^2+C.card+w^2 ≤ (2*w+D)*C.card+w := by
  intro t w g D
  have ht' : 2 ≤ t := Nat.le_add_right _ _
  have tk : t ≤ k := ht
  have first (A) (ha : A ∈ C) : a A ∈ P A :=
    (hr A ha _).mpr ⟨0,by have := hl A ha; omega,by simp⟩
  have win (A) (ha : A ∈ C) (i b : ℕ) (hi : i+b ≤ (P A).card) :
      block (a A+i*d) d b ⊆ P A := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hj
    exact (hr A ha _).mpr ⟨i+j,by omega,by rw [Nat.add_mul,add_assoc]⟩
  have start (A) (ha : A ∈ C) : block (a A) d k ⊆ P A := by
    simpa using win A ha 0 k (by simpa using hl A ha)
  have label (x) : (C.filter fun A => x ∈ A \ P A).card ≤ g := by
    exact finite_label hF ((filter_subset _ _).trans hc) hd ht P a
      (fun A h => hk A (mem_filter.mp h).1) (fun A h => start A (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have site (x) : (C.filter fun A => x ∈ P A).card ≤ w := by
    let G := C.filter fun A => x ∈ P A
    have sub : G ⊆ C := filter_subset _ _
    have cut (A) (ha : A ∈ G) : ∃ y, block y d k ⊆ P A ∧ x ∈ block y d k := by
      obtain ⟨i,hi,he⟩ := (hr A (sub ha) _).mp (mem_filter.mp ha).2
      let j := min i ((P A).card-k)
      have := hl A (sub ha)
      have h : j+k ≤ (P A).card := by unfold j; omega
      refine ⟨_,win A (sub ha) j k h,mem_image.mpr ⟨i-j,mem_range.mpr (by unfold j; omega),?_⟩⟩
      rw [add_assoc,← Nat.add_mul,Nat.add_sub_of_le (show j ≤ i from min_le_left _ _),he]
    choose! b hb hm using cut
    apply finite_site hd ht' tk P b hb _ hm
    · intro y
      exact (card_le_card (filter_subset_filter _ sub)).trans (hz y)
    · intro A ha
      exact (hk A (sub ha)).sub.trans fun x hx => mem_Icc.mpr (hF.1.1.1 A (hc (sub ha)) x hx)
  let Q := fun A => (P A).filter fun y => block y d t ⊆ P A
  have loss (A) (ha : A ∈ C) : (P A \ Q A).card ≤ t-1 := by
    have h := hl A ha
    have sub : Q A ⊆ P A := filter_subset _ _
    have lower : (P A).card-t+1 ≤ (Q A).card := by
      rw [← card_range ((P A).card-t+1)]
      apply card_le_card_of_injOn (fun i => a A+i*d)
      · intro i hi
        have := mem_range.mp hi
        exact mem_filter.mpr ⟨(hr A ha _).mpr ⟨i,by omega,rfl⟩,win A ha i t (by omega)⟩
      · intro i _ j _ e
        exact Nat.mul_right_cancel hd (Nat.add_left_cancel e)
    rw [card_sdiff sub]
    omega
  have short (x) : (C.filter fun A => x ∈ Q A).card ≤ z := by
    apply le_trans _ (hz x)
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp (mem_filter.mp ha).2).2⟩
  have hD := finite_off P Q U
    (fun _ ha _ hb => admissible_members_meet hF (hc ha) (hc hb))
    (fun A ha => ⟨_,first A ha⟩) (fun A ha => (hk A ha).loss) hv hU loss site short label
  rcases lt_or_ge C.card w with h|h
  · exact Or.inl h
  refine Or.inr (finite_quadratic P a first ?_ site h hD)
  intro A ha B hb he hm
  obtain ⟨y,hy⟩ := hm
  obtain ⟨hy,hb'⟩ := mem_inter.mp hy
  have hmod := ((hk A ha).line y hy _ (first A ha)).residue
  obtain ⟨i,_,e⟩ := (hr A ha y).mp hy
  exact ((hk B hb).line y hb' _ (first B hb)).fill _ (by omega) (by omega) hmod

#print axioms finite_pitch
end Erdos272.Nonstarred.Cutoff820.AllOrders
