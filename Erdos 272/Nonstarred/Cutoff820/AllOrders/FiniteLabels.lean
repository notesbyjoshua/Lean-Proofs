import Nonstarred.Cutoff820.AllOrders.FiniteClique
import Nonstarred.Cutoff820.AllOrders.ScaledPitch

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

/-- Maximum multiplicity of one label at a fixed pitch, using either
all block starts or a separate start count on each residue line. -/
def labelLimit (n k d t : ℕ) :=
  let b := min d (n-(k-1)*d)
  let c := (PitchPack.capacity n d-t+1)/(k-t+1)
  min (b*c) ((n-(t-1)*d)/(k-t+1))

theorem finite_label {n k d u x : ℕ} {F C : Finset (Finset ℕ)}
    (hF : Admissible n F) (hc : C ⊆ F) (hd : 0 < d) (ht : cliqueWidth d u ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hk : ∀ A ∈ C, CoreAt A (P A) d u)
    (hw : ∀ A ∈ C, block (a A) d k ⊆ P A)
    (hx : ∀ A ∈ C, x ∈ A \ P A) :
    C.card ≤ labelLimit n k d (cliqueWidth d u) := by
  let t := cliqueWidth d u
  let m := k-t+1
  let N := n-(t-1)*d
  let b := min d (n-(k-1)*d)
  have ht' : 2 ≤ t := Nat.le_add_right _ _
  have htk : t ≤ k := ht
  have hm : 0 < m := by unfold m; omega
  have term (A) (ha : A ∈ C) (i) (hi : i < k) : 1 ≤ a A+i*d ∧ a A+i*d ≤ n :=
    hF.1.1.1 A (hc ha) _ ((hk A ha).sub (hw A ha (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)))
  have first (A) (ha : A ∈ C) : 1 ≤ a A ∧ a A ≤ n-(k-1)*d := by
    have h := term A ha 0 (by omega)
    have := term A ha (k-1) (by omega)
    simp only [zero_mul,add_zero] at h
    omega
  have win (A) (ha : A ∈ C) (i) (hi : i ∈ range m) :
      block (a A+i*d) d t ⊆ P A := by
    have hi' := mem_range.mp hi
    unfold m at hi'
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hj
    exact hw A ha (mem_image.mpr ⟨i+j,mem_range.mpr (by omega),by rw [Nat.add_mul,add_assoc]⟩)
  have starts (A) (ha : A ∈ C) (i) (hi : i ∈ range m) : a A+i*d ∈ Icc 1 N := by
    have hi' := mem_range.mp hi
    unfold m at hi'
    have h := term A ha (i+(t-1)) (by omega)
    rw [Nat.add_mul] at h
    have := first A ha
    unfold N
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have pack (G) (hg : G ⊆ C) (U : Finset ℕ)
      (hu : ∀ A ∈ G, ∀ i ∈ range m, a A+i*d ∈ U) : G.card*m ≤ U.card := by
    have eq : (G.sigma fun _ => range m).card = G.card*m := by simp [card_sigma]
    rw [← eq]
    apply card_le_card_of_injOn (fun p : Σ _ : Finset ℕ, ℕ => a p.1+p.2*d)
    · rintro ⟨A,i⟩ h
      exact hu A (mem_sigma.mp h).1 i (mem_sigma.mp h).2
    · rintro ⟨A,i⟩ hi ⟨B,j⟩ hj e
      change a A+i*d = a B+j*d at e
      obtain ⟨ha,hi⟩ := mem_sigma.mp hi
      obtain ⟨hb,hj⟩ := mem_sigma.mp hj
      have ca := hg ha
      have cb := hg hb
      by_cases he : A = B
      · subst B
        have := Nat.mul_right_cancel hd (Nat.add_left_cancel e)
        subst j
        rfl
      have w := win A ca i hi
      rw [e] at w
      have h := (hk A ca).width_excludes (hk B cb).sub
        (hF.1.1.2 A (hc ca) B (hc cb) he) w (win B cb j hj)
      exact (disjoint_left.mp h (hx A ca) (mem_sdiff.mp (hx B cb)).1).elim
  refine le_min ?_ ((Nat.le_div_iff_mul_le hm).mpr ?_)
  · let G := fun r => C.filter fun A => (a A-1)%d = r
    have cover : C ⊆ (range b).biUnion G := by
      intro A ha
      have h := first A ha
      have := Nat.mod_le (a A-1) d
      have := Nat.mod_lt (a A-1) hd
      exact mem_biUnion.mpr ⟨(a A-1)%d,mem_range.mpr (by unfold b; omega),mem_filter.mpr ⟨ha,rfl⟩⟩
    have bound (r) (_ : r ∈ range b) :
        (G r).card ≤ (PitchPack.capacity n d-t+1)/m := by
      let U := (Icc 1 N).filter fun z => (z-1)%d = r
      have h := pack (G r) (filter_subset _ _) U (by
        intro A ha i hi
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨starts A ha i hi,?_⟩
        rw [show a A+i*d-1=a A-1+i*d by have := first A ha; omega]
        simpa using he)
      apply (Nat.le_div_iff_mul_le hm).mpr
      rcases (G r).eq_empty_or_nonempty with e|⟨A,ha⟩
      · simp [e]
      have hu := PitchPack.residue_bound (d := d) (U := U) (n := N) (filter_subset _ _) (by
        intro y hy z hz
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        obtain ⟨hz,ez⟩ := mem_filter.mp hz
        have e : y-1 ≡ z-1 [MOD d] := ey.trans ez.symm
        have := (mem_Icc.mp hy).1
        have := (mem_Icc.mp hz).1
        simpa only [Nat.sub_add_cancel (show 1 ≤ y by omega),Nat.sub_add_cancel
          (show 1 ≤ z by omega)] using e.add_right 1)
      have nn := mem_Icc.mp (starts A (mem_filter.mp ha).1 0 (mem_range.mpr hm))
      have he : (N-1)/d+(t-1) ≤ (n-1)/d := by
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.add_mul]
        have := Nat.div_mul_le_self (N-1) d
        unfold N at *
        omega
      unfold PitchPack.capacity at hu ⊢
      omega
    have hh := (card_le_card cover).trans (PitchPack.union_budget bound)
    rw [card_range] at hh
    exact hh
  · have := pack C (Subset.refl _) _ starts
    simpa [Nat.card_Icc] using this

#print axioms finite_label
end Erdos272.Nonstarred.Cutoff820.AllOrders
