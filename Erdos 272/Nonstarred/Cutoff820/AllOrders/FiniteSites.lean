import Nonstarred.Cutoff820.AllOrders.FiniteLabels

namespace Erdos272.Nonstarred.Cutoff820.AllOrders
open Finset
open scoped Classical

def siteLimit (n k d t : ℕ) :=
  min ((PitchPack.capacity n d - t + 1)/(k-t+1)) (2+(t-2)/(k-t+1))

/-- Stab the start intervals of all k-term subblocks through a given site.
The common residue class supplies an integral coordinate system. -/
theorem finite_site {n k d t x z : ℕ} {C : Finset (Finset ℕ)}
    (hd : 0 < d) (ht : 2 ≤ t) (hk : t ≤ k)
    (P : Finset ℕ → Finset ℕ) (a : Finset ℕ → ℕ)
    (hw : ∀ A ∈ C, block (a A) d k ⊆ P A)
    (hb : ∀ A ∈ C, P A ⊆ Icc 1 n)
    (hx : ∀ A ∈ C, x ∈ block (a A) d k)
    (hz : ∀ y, (C.filter fun A => block y d t ⊆ P A).card ≤ z) :
    C.card ≤ siteLimit n k d t * z := by
  rcases C.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨B,hb',hm⟩ := exists_min_image C a hne
  let L := k-t+1
  have hL : 0 < L := by unfold L; omega
  let i := fun A => (a A-a B)/d
  have pos : 1 ≤ a B := (mem_Icc.mp (hb B hb' (hw B hb'
    (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)))).1
  have rep (A) (ha : A ∈ C) : a A = a B+i A*d ∧ i A ≤ k-1 ∧
      i A+(k-1) ≤ (n-1)/d := by
    obtain ⟨u,_,eu⟩ := mem_image.mp (hx A ha)
    obtain ⟨v,hv,ev⟩ := mem_image.mp (hx B hb')
    have hv' := mem_range.mp hv
    have he : a B ≡ a A [MOD d] := by
      have e (a j : ℕ) : a ≡ a+j*d [MOD d] := by simp [Nat.ModEq]
      exact (e _ v).trans ((show a A ≡ a B+v*d [MOD d] by rw [ev,← eu]; exact e _ _).symm)
    have eq : i A*d = a A-a B :=
      Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (hm A ha)).mp he)
    have := hm A ha
    have last := (mem_Icc.mp (hb A ha (hw A ha
      (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩)))).2
    refine ⟨by omega,?_,?_⟩
    · apply Nat.le_of_mul_le_mul_right _ hd
      have := Nat.mul_le_mul_right d (show v ≤ k-1 by omega)
      omega
    · apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.add_mul]
      omega
  let y := fun j => a B+(j*L+(L-1))*d
  let G := fun j => C.filter fun A => block (y j) d t ⊆ P A
  have cover : C ⊆ (range (siteLimit n k d t)).biUnion G := by
    intro A ha
    obtain ⟨e,hi,hn⟩ := rep A ha
    let j := i A/L
    have h₁ : j*L ≤ i A := Nat.div_mul_le_self _ _
    have h₂ : i A < (j+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at h₂
    have h₃ : j < siteLimit n k d t := by
      have hel : L+t=k+1 := by unfold L; omega
      apply lt_min
      · apply (Nat.le_div_iff_mul_le hL).mpr
        rw [Nat.succ_mul]
        unfold PitchPack.capacity
        omega
      · change j < 2+(t-2)/L
        by_cases hh : j < 2
        · exact hh.trans_le (Nat.le_add_right _ _)
        have hc : j-1 ≤ (t-2)/L := by
          apply (Nat.le_div_iff_mul_le hL).mpr
          rw [Nat.sub_mul,one_mul]
          omega
        omega
    refine mem_biUnion.mpr ⟨j,mem_range.mpr h₃,mem_filter.mpr ⟨ha,?_⟩⟩
    intro w h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    have := mem_range.mp hl
    let q := j*L+(L-1)-i A
    have hq : i A+q = j*L+(L-1) := by unfold q; omega
    have hel : L+t=k+1 := by unfold L; omega
    apply hw A ha
    refine mem_image.mpr ⟨q+l,mem_range.mpr (by omega),?_⟩
    change a A+(q+l)*d = a B+(j*L+(L-1))*d+l*d
    rw [e,← hq]
    ring
  have h := (card_le_card cover).trans (PitchPack.union_budget (fun j _ => hz (y j)))
  rw [card_range] at h
  exact h

#print axioms finite_site
end Erdos272.Nonstarred.Cutoff820.AllOrders
