import Nonstarred.OneSidedAllocationLean.CoreOverlap

namespace Erdos272.Nonstarred

open Finset

private def segmentStart (x d h : ℕ) (right : Bool) : ℕ :=
  if right then x else x-(h+1)*d

private theorem core_has_long_segment {a d k h x : ℕ}
    (hk : 2*h+3 ≤ k) (hx : ∃ i < k, x = a+i*d) :
    ∃ right : Bool, ∃ j : ℕ,
      j+h+1 < k ∧ segmentStart x d h right = a+j*d := by
  obtain ⟨i,hi,he⟩ := hx
  by_cases hright : i+h+1 < k
  · exact ⟨true,i,hright,by simpa [segmentStart] using he⟩
  · have hi' : h+1 ≤ i := by omega
    have hj : (i-(h+1))+(h+1) = i := by omega
    refine ⟨false,i-(h+1),by omega,?_⟩
    have hh := congrArg (fun j => j*d) hj
    change (i-(h+1)+(h+1))*d = i*d at hh
    rw [Nat.add_mul] at hh
    simp only [segmentStart,Bool.false_eq_true,if_false]
    omega

theorem selected_core_inside_depth {n d h x : ℕ} {F S : Finset (Finset ℕ)}
    (hF : Admissible n F) (hS : S ⊆ F) (hd : 0 < d)
    (P : Finset ℕ → Finset ℕ) (a k : Finset ℕ → ℕ)
    (hcore : ∀ A ∈ S, LongestAPCore A (P A))
    (hrep : ∀ A ∈ S, ∀ x, x ∈ P A ↔ ∃ i < k A, x = a A+i*d)
    (hclose : ∀ A ∈ S, (A \ P A).card ≤ h)
    (houtside : ∀ A ∈ S, (A \ P A).Nonempty)
    (hlen : ∀ A ∈ S, 2*h+3 ≤ k A)
    (hx : ∀ A ∈ S, x ∈ P A) : S.card ≤ 2*n := by
  classical
  have hex (A : Finset ℕ) : ∃ p : ℕ × Bool, A ∈ S → p.1 ∈ A \ P A ∧
      ∃ j, j+h+1 < k A ∧ segmentStart x d h p.2 = a A+j*d := by
    by_cases hA : A ∈ S
    · obtain ⟨z,hz⟩ := houtside A hA
      obtain ⟨right,j,hj,he⟩ := core_has_long_segment (hlen A hA) ((hrep A hA x).mp (hx A hA))
      exact ⟨(z,right),fun _ => ⟨hz,j,hj,he⟩⟩
    · exact ⟨(0,false),fun h => (hA h).elim⟩
  choose p hp using hex
  have hslot (A : Finset ℕ) (hA : A ∈ S) : p A ∈ Icc 1 n ×ˢ (univ : Finset Bool) :=
    mem_product.mpr ⟨mem_Icc.mpr (hF.1.1.1 A (hS hA) _ (mem_sdiff.mp (hp A hA).1).1),mem_univ _⟩
  have hprivate : Set.InjOn p (↑S : Set (Finset ℕ)) := by
    intro A hA C hC he
    change p A = p C at he
    by_contra hne
    obtain ⟨hzA,j,hj,hst⟩ := hp A hA
    obtain ⟨hzC,l,hl,hst'⟩ := hp C hC
    have hstart : a A+j*d = a C+l*d :=
      hst.symm.trans ((congrArg (fun q : ℕ × Bool => segmentStart x d h q.2) he).trans hst')
    have hshared {offset : ℕ} (ho : offset ≤ h+1) : a A+(j+offset)*d ∈ A ∩ C := by
      have ha : a A+(j+offset)*d ∈ P A := (hrep A hA _).mpr ⟨j+offset,by omega,rfl⟩
      have hc : a C+(l+offset)*d ∈ P C := (hrep C hC _).mpr ⟨l+offset,by omega,rfl⟩
      have hsame : a A+(j+offset)*d = a C+(l+offset)*d := by
        simp only [Nat.add_mul]
        omega
      exact mem_inter.mpr ⟨(hcore A hA).1 ha,(hcore C hC).1 (hsame.symm ▸ hc)⟩
    have hz : (p A).1 ∈ A ∩ C := mem_inter.mpr
      ⟨(mem_sdiff.mp hzA).1,(congrArg Prod.fst he).symm ▸ (mem_sdiff.mp hzC).1⟩
    have hAP := hF.1.1.2 A (hS hA) C (hS hC) hne
    have hfirst : a A+j*d ∈ A ∩ C := by simpa only [Nat.add_zero] using hshared (offset := 0) (by omega)
    have hlast : a A+(j+h+1)*d ∈ A ∩ C := by simpa only [Nat.add_assoc] using hshared (offset := h+1) le_rfl
    exact longest_core_shared_segment_obstruction hd (hcore A hA) (hrep A hA)
      (hclose A hA) hj hAP inter_subset_left hz (mem_sdiff.mp hzA).2
      hfirst (hshared (offset := 1) (by omega)) hlast
  have h := card_le_card_of_injOn p hslot hprivate
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_bool,mul_comm] at h
  exact h

#print axioms selected_core_inside_depth

end Erdos272.Nonstarred
